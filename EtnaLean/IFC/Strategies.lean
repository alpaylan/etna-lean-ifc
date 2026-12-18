import Plausible
import EtnaLean.Test
import EtnaLean.IFC.Props
import EtnaLean.IFC.Shrinking
/-!
# ETNA IFC: generator strategies and the property test

- `bespoke`: a port of `etna-rocq-ifc/Strategies/BespokeGenerator.v`'s `gen_variation_SState`
  (QuickChick's IFC "smart" generator): a state with two frames of size 2, ten registers, a stack
  of at most one frame and two copies of one instruction chosen by the register contents
  (`ainstrSSNI`), and a variation of it at a random observer label (`gen_vary_SState`) that keeps
  the observable parts.
- `typeBased`: derived `Arbitrary` instances for every type (the Rocq file derives them with
  QuickChick, `Strategies/TypeBasedGenerator.v`), and the memory generator of `Src/Memory.v`
  (`genSizedMap`: `size` keys and `size` values, zipped and added in order).

The generators call the memory operations (`alloc`, `get_memframe`, `upd_memframe`, `get_blocks`)
and the lattice, but not the rule table, the only mutated code, so the inputs do not depend on the
active mutant.

QuickChick's combinators are ported as written: `elems_ d xs` (uniform over `xs`, `d` when `xs` is
empty), `freq_` (Plausible's `Gen.frequency`, which skips zero weights as QuickChick's does),
`vectorOf`, `sequenceGen`, `foldGen` and `choose` over `Z` (inclusive). QuickChick's `arbitrary`
at `Z` is `choose (-size, size)`, as Plausible's at `Int`; QuickChick's `quickCheck` cycles the
size through `0 .. 7`, while the runner here uses one size (`--size`, default 10).
-/

namespace IFC.Strategies
open Plausible IFC Label Instr Value Atom Ptr_atom Pointer StackFrame Stack SState Variation Etna

/-! ## QuickChick's combinators -/

def chooseZ (lo hi : Int) : Gen Int :=
  if h : lo ≤ hi then do
    let x ← Gen.choose Int lo hi h
    pure x.val
  else pure lo

def chooseN (lo hi : Nat) : Gen Nat :=
  if h : lo ≤ hi then do
    let x ← Gen.choose Nat lo hi h
    pure x.val
  else pure lo

/-- QuickChick's `elems_`. -/
def elems_ {α : Type} (d : α) (l : List α) : Gen α :=
  match l with
  | [] => pure d
  | _ => do
    let n ← chooseN 0 (l.length - 1)
    pure (l.getD n d)

/-- QuickChick's `freq_`. -/
def freq_ {α : Type} (d : Gen α) (gs : List (Nat × Gen α)) : Gen α := Gen.frequency d gs

def vectorOf {α : Type} : Nat → Gen α → Gen (List α)
  | 0, _ => pure []
  | n + 1, g => do
    let x ← g
    let xs ← vectorOf n g
    pure (x :: xs)

def sequenceGen {α : Type} : List (Gen α) → Gen (List α)
  | [] => pure []
  | g :: gs => do
    let x ← g
    let xs ← sequenceGen gs
    pure (x :: xs)

def foldGen {α β : Type} (f : α → β → Gen α) : List β → α → Gen α
  | [], a => pure a
  | x :: xs, a => do
    let a' ← f a x
    foldGen f xs a'

def arbitraryZ : Gen Int := Arbitrary.arbitrary

/-! ## The bespoke generator (`BespokeGenerator.v`) -/

namespace C
def min_no_frames : Nat := 2
def max_no_frames : Nat := 2
def min_frame_size : Int := 2
def max_frame_size : Int := 2
def code_len : Nat := 2
def no_registers : Nat := 10
end C

/-- Helpers to generate a `Z` within range `(0, x)`. -/
def gen_from_length (len : Int) : Gen Int := chooseZ 0 (len - 1)

def gen_from_nat_length (len : Nat) : Gen Int := chooseZ 0 ((len : Int) - 1)

structure Info where
  /-- Default block. -/
  def_block : mframe
  /-- Length of the instruction list. -/
  code_len : Int
  /-- The existing frames and their lengths. -/
  data_len : List (mframe × Int)
  /-- The number of registers. -/
  no_regs : Nat

def gen_BinOpT : Gen BinOpT :=
  elems_ .BAdd [.BAdd, .BMult, .BJoin, .BFlowsTo, .BEq]

def gen_label : Gen Label := elems_ bot all_labels

def gen_label_between_lax (l1 l2 : Label) : Gen Label :=
  elems_ l2 ((allThingsBelow l2).filter fun l => isLow l1 l)

def gen_high_label (obs : Label) : Gen Label :=
  elems_ H ((allThingsBelow H).filter fun l => !isLow l obs)

def gen_pointer (inf : Info) : Gen Pointer := do
  let mfl ← elems_ (inf.def_block, 0) inf.data_len
  let (mf, len) := mfl
  let addr ← gen_from_length len
  pure (Ptr mf addr)

def gen_int (inf : Info) : Gen Int :=
  freq_ (pure 0)
    [(10, arbitraryZ),
     (1, pure 0),
     (10, gen_from_length inf.code_len)]

def gen_value (inf : Info) : Gen Value :=
  freq_ (Vint <$> arbitraryZ)
    [(1, Vint <$> gen_int inf),
     (1, Vptr <$> gen_pointer inf),
     (1, Vlab <$> gen_label)]

def gen_atom (inf : Info) : Gen Atom := do
  let v ← gen_value inf
  let l ← gen_label
  pure (Atm v l)

def gen_PC (inf : Info) : Gen Ptr_atom := do
  let pcLab ← gen_label
  let pcPtr ← gen_from_length inf.code_len
  pure (PAtm pcPtr pcLab)

def gen_registers (inf : Info) : Gen regSet := vectorOf inf.no_regs (gen_atom inf)

def smart_gen_stack_loc (inf : Info) : Gen StackFrame := do
  let regs ← gen_registers inf
  let pc ← gen_PC inf
  let target ← gen_from_nat_length inf.no_regs
  let retLab ← gen_label
  pure (SF pc regs target retLab)

/-- The stack: empty, or one frame (SSNI needs only one). -/
def smart_gen_stack (inf : Info) : Gen Stack :=
  freq_ (pure (ST []))
    [(1, pure (ST [])),
     (9, do
       let sl ← smart_gen_stack_loc inf
       pure (ST [sl]))]

/-! ### Instructions -/

/-- Group the registers by content: data pointers, code pointers (integers that are valid
addresses), integers and labels (each list in reverse order). -/
def groupRegisters (st : SState) :
    regSet → (dptr cptr num lab : List regId) → Int → List regId × List regId × List regId × List regId
  | [], dptr, cptr, num, lab, _ => (dptr, cptr, num, lab)
  | Atm (Vint i) _ :: rs', dptr, cptr, num, lab, n =>
    let cptr' := if 0 ≤ i && i < ((st_imem st).length : Int) then n :: cptr else cptr
    groupRegisters st rs' dptr cptr' (n :: num) lab (n + 1)
  | Atm (Vptr _) _ :: rs', dptr, cptr, num, lab, n =>
    groupRegisters st rs' (n :: dptr) cptr num lab (n + 1)
  | Atm (Vlab _) _ :: rs', dptr, cptr, num, lab, n =>
    groupRegisters st rs' dptr cptr num (n :: lab) (n + 1)

def onNonEmpty {A : Type} (l : List A) (n : Nat) : Nat :=
  match l with
  | [] => 0
  | _ => n

def ainstrSSNI (st : SState) : Gen Instr :=
  let ⟨_, _, stk, regs, _⟩ := st
  let (dptr, cptr, num, lab) := groupRegisters st regs [] [] [] [] 0
  let genRegPtr := gen_from_length regs.length
  freq_ (pure Nop)
    [ -- Nop
      (1, pure Nop),
      -- Halt
      (0, pure Halt),
      -- PcLab
      (10, PcLab <$> genRegPtr),
      -- Lab
      (10, do let r1 ← genRegPtr; let r2 ← genRegPtr; pure (Lab r1 r2)),
      -- MLab
      (onNonEmpty dptr 10, do let r1 ← elems_ 0 dptr; let r2 ← genRegPtr; pure (MLab r1 r2)),
      -- PutLab
      (10, do let l ← gen_label; let r ← genRegPtr; pure (PutLab l r)),
      -- BCall
      (10 * onNonEmpty cptr 1 * onNonEmpty lab 1,
       do let r1 ← elems_ 0 cptr; let r2 ← elems_ 0 lab; let r3 ← genRegPtr
          pure (BCall r1 r2 r3)),
      -- BRet
      (if !(unStack stk).isEmpty then 50 else 0, pure BRet),
      -- Alloc
      (200 * onNonEmpty num 1 * onNonEmpty lab 1,
       do let r1 ← elems_ 0 num; let r2 ← elems_ 0 lab; let r3 ← genRegPtr
          pure (Alloc r1 r2 r3)),
      -- Load
      (onNonEmpty dptr 10, do let r1 ← elems_ 0 dptr; let r2 ← genRegPtr; pure (Load r1 r2)),
      -- Store
      (onNonEmpty dptr 100, do let r1 ← elems_ 0 dptr; let r2 ← genRegPtr; pure (Store r1 r2)),
      -- Write
      (onNonEmpty dptr 100, do let r1 ← elems_ 0 dptr; let r2 ← genRegPtr; pure (Write r1 r2)),
      -- Jump
      (onNonEmpty cptr 10, Jump <$> elems_ 0 cptr),
      -- BNZ
      (onNonEmpty num 10, do let n ← chooseZ (0 - 1) 2; let r ← elems_ 0 num; pure (BNZ n r)),
      -- PSetOff
      (10 * onNonEmpty dptr 1 * onNonEmpty num 1,
       do let r1 ← elems_ 0 dptr; let r2 ← elems_ 0 num; let r3 ← genRegPtr
          pure (PSetOff r1 r2 r3)),
      -- Put
      (10, do let n ← arbitraryZ; let r ← genRegPtr; pure (Put n r)),
      -- BinOp
      (onNonEmpty num 10,
       do let o ← gen_BinOpT; let r1 ← elems_ 0 num; let r2 ← elems_ 0 num; let r3 ← genRegPtr
          pure (BinOp o r1 r2 r3)),
      -- MSize
      (onNonEmpty dptr 10, do let r1 ← elems_ 0 dptr; let r2 ← genRegPtr; pure (MSize r1 r2)),
      -- PGetOff
      (onNonEmpty dptr 10, do let r1 ← elems_ 0 dptr; let r2 ← genRegPtr; pure (PGetOff r1 r2)),
      -- Mov
      (10, do let r1 ← genRegPtr; let r2 ← genRegPtr; pure (Mov r1 r2))]

/-- Fill the instruction memory with copies of one generated instruction. -/
def instantiate_instructions (st : SState) : Gen SState := do
  let ⟨im, m, s, r, pc⟩ := st
  let instr ← ainstrSSNI st
  let im' := List.replicate im.length instr
  pure (St im' m s r pc)

/-! ### Variations -/

/-- Vary an atom whose label is not observable (its value, keeping the constructor 9 times in
10). -/
def gen_vary_atom (obs : Label) (inf : Info) (a : Atom) : Gen Atom :=
  let ⟨v, l⟩ := a
  if flows l obs then pure a
  else
    freq_ (pure a)
      [(1, do let v ← gen_value inf; pure (Atm v l)),
       (9, match v with
         | Vint _ => do let i ← gen_int inf; pure (Atm (Vint i) l)
         | Vptr _ => do let p ← gen_pointer inf; pure (Atm (Vptr p) l)
         | Vlab _ => do let l' ← gen_label; pure (Atm (Vlab l') l))]

/-- Vary a PC that is not observable (it stays not observable). -/
def gen_vary_pc (obs : Label) (inf : Info) (pc : Ptr_atom) : Gen Ptr_atom :=
  let ⟨_, lpc⟩ := pc
  if isLow lpc obs then pure pc
  else do
    let pcPtr ← gen_from_length inf.code_len
    let pcLab ← gen_high_label obs
    pure (PAtm pcPtr pcLab)

/-- Vary a frame: new contents (of the same length or one longer) if its label is not
observable, otherwise each atom. -/
def gen_var_frame (obs : Label) (inf : Info) (f : frame) : Gen frame :=
  let ⟨lab, data⟩ := f
  let gen_length := chooseN data.length (data.length + 1)
  let gen_data : Gen (List Atom) := do
    let len ← gen_length
    vectorOf len (gen_atom inf)
  if isHigh lab obs then do
    let data' ← gen_data
    pure (.Fr lab data')
  else do
    let data' ← sequenceGen (data.map (gen_vary_atom obs inf))
    pure (.Fr lab data')

/-- Vary the frame `mf` of `m`. -/
def handle_single_mframe (obs : Label) (inf : Info) (m : memory) (mf : mframe) : Gen memory :=
  match Memory.get_memframe m mf with
  | some f => do
    let f' ← gen_var_frame obs inf f
    match Memory.upd_memframe m mf f' with
    | some m' => pure m'
    | none => pure m
  | none => pure m

def gen_vary_memory (obs : Label) (inf : Info) (m : memory) : Gen memory :=
  let all_mframes := Memory.get_blocks all_labels m
  foldGen (handle_single_mframe obs inf) all_mframes m

/-- Vary a stack frame: its saved registers if its return address is observable, otherwise
everything. -/
def gen_vary_stack_loc (obs : Label) (inf : Info) (s : StackFrame) : Gen StackFrame :=
  let ⟨pc, rs, r, lab⟩ := s
  if isLow (pc_lab pc) obs then do
    let rs' ← sequenceGen (rs.map (gen_vary_atom obs inf))
    pure (SF pc rs' r lab)
  else do
    let rs' ← vectorOf inf.no_regs (gen_atom inf)
    let pc' ← gen_vary_pc obs inf pc
    let lab' ← gen_label
    let r' ← gen_from_nat_length inf.no_regs
    pure (SF pc' rs' r' lab')

def gen_vary_low_stack (obs : Label) (inf : Info) (s : List StackFrame) : Gen (List StackFrame) :=
  sequenceGen (s.map (gen_vary_stack_loc obs inf))

def gen_vary_stack (obs : Label) (inf : Info) (s : Stack) : Gen Stack :=
  ST <$> gen_vary_low_stack obs inf (unStack s)

def gen_vary_SState (obs : Label) (inf : Info) (st : SState) : Gen SState :=
  let ⟨im, μ, s, r, pc⟩ := st
  if isLow (pc_lab pc) obs then do
    -- the PC is observable
    let r' ← sequenceGen (r.map (gen_vary_atom obs inf))
    let μ' ← gen_vary_memory obs inf μ
    let s' ← gen_vary_stack obs inf s
    pure (St im μ' s' r' pc)
  else do
    -- the PC is not observable
    let pc' ← gen_vary_pc obs inf pc
    let μ' ← gen_vary_memory obs inf μ
    let s' ← gen_vary_stack obs inf s
    let r' ← vectorOf inf.no_regs (gen_atom inf)
    pure (St im μ' s' r' pc')

/-! ### The initial state and the variation -/

def gen_init_mem_helper : Nat → memory × List (mframe × Int) → Gen (memory × List (mframe × Int))
  | 0, ml => pure ml
  | n' + 1, ml => do
    let (m, l) := ml
    let frame_size ← chooseZ C.min_frame_size C.max_frame_size
    let lab ← gen_label
    match alloc frame_size lab bot (Atm (Vint 0) bot) m with
    | some (mf, m') => gen_init_mem_helper n' (m', (mf, frame_size) :: l)
    | none => gen_init_mem_helper n' ml

def gen_init_mem : Gen (memory × List (mframe × Int)) := do
  let no_frames ← chooseN C.min_no_frames C.max_no_frames
  gen_init_mem_helper no_frames (Memory.empty Atom, [])

def failed_SState : SState := St [] (Memory.empty Atom) (ST []) [] (PAtm 0 bot)

def populate_frame (inf : Info) (m : memory) (mf : mframe) : Gen memory :=
  match Memory.get_memframe m mf with
  | some (.Fr lab data) => do
    let data' ← vectorOf data.length (gen_atom inf)
    match Memory.upd_memframe m mf (.Fr lab data') with
    | some m' => pure m'
    | _ => pure m
  | _ => pure m

def populate_memory (inf : Info) (m : memory) : Gen memory :=
  let all_frames := inf.data_len.map (·.1)
  foldGen (populate_frame inf) all_frames m

/-- Rocq: stamps are trivially well formed (all `bot`). -/
def instantiate_stamps (st : SState) : SState := st

def gen_variation_SState : Gen (Variation SState) := do
  let (init_mem, dfs) ← gen_init_mem
  let imem := List.replicate C.code_len Nop
  match dfs with
  | (dflt, _) :: _ =>
    let inf : Info := ⟨dflt, C.code_len, dfs, C.no_registers⟩
    let pc ← gen_PC inf
    let regs ← gen_registers inf
    let stk ← smart_gen_stack inf
    let m ← populate_memory inf init_mem
    let st := St imem m stk regs pc
    let st ← instantiate_instructions st
    let st := instantiate_stamps st
    let obs ← gen_label_between_lax bot top
    let st' ← gen_vary_SState obs inf st
    pure (Var obs st st')
  | _ => pure (Var bot failed_SState failed_SState)

/-! ## The type-based generator (`TypeBasedGenerator.v`) -/

deriving instance Arbitrary for Label
deriving instance Arbitrary for BinOpT
deriving instance Arbitrary for Instr
deriving instance Arbitrary for memframe

/-- `Src/Memory.v`'s `genSizedMap`: `size` keys and `size` values, zipped, added in order. -/
instance {elt : Type} [Arbitrary elt] : Arbitrary (Map elt) where
  arbitrary := do
    let s ← Gen.getSize
    let keys ← vectorOf s (Arbitrary.arbitrary : Gen Label)
    let vals ← vectorOf s (Arbitrary.arbitrary : Gen elt)
    pure (Map.from_list (keys.zip vals))

deriving instance Arbitrary for Pointer
deriving instance Arbitrary for Value
deriving instance Arbitrary for Atom
deriving instance Arbitrary for Ptr_atom
deriving instance Arbitrary for StackFrame
deriving instance Arbitrary for Stack
deriving instance Arbitrary for SState
deriving instance Arbitrary for Variation

/-! ## Strategies and the property test -/

def bespoke : Strategy (Variation SState) := ⟨"bespoke", gen_variation_SState⟩
def typeBased : Strategy (Variation SState) := ⟨"typeBased", Arbitrary.arbitrary⟩

def strategies : List (Strategy (Variation SState)) := [bespoke, typeBased]

def tests (s : Strategy (Variation SState)) (p : Props) : List (String × Test) :=
  [("SSNI_smart", forAll s.gen fun v => check (p.SSNI_smart v))]

end IFC.Strategies
