/-
Copyright (c) 2026 Harrison Goldstein & Ernest Ng. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Harrison Goldstein & Ernest Ng
-/
import Basalt.Combinators
import Basalt.Sized
import EtnaLean.IFC.Strategies
/-!
# ETNA IFC: a sized Basalt generator of variations

Written with Basalt's combinators (https://github.com/hgoldstein95/basalt at commit `ffca97e`,
`ffca97ec79534b2f75b50058cfb8655a24416920`; MIT license, Copyright (c) 2026 Harrison Goldstein &
Ernest Ng, notice above) in the style of its STLC example (`BasaltExamples/STLC/GenType.lean`,
`GenTerm.lean`: one generator per type, `oneOf!` / `frequency!` / `elements` / `vectorOf`, sized
by `Sized.sized`), as etna-lean-stlc's and etna-lean-systemf's Basalt generators are. Basalt has no
IFC example, so the algorithm is the workload's `bespoke` generator's (`etna-rocq-ifc`'s
`Strategies/BespokeGenerator.v`, `IFC.Strategies` in the root package), with its fixed shape made
to depend on the size: a well-formed state, then a variation of it that keeps what the observer
can see, so the two states are indistinguishable at the observer label.

At size `n`:
- memory: `1 .. n` frames (uniformly), each of `1 .. n` atoms, allocated at stamp `bot` (so every
  state is well formed: every stamp flows to every label), with labels drawn uniformly;
- `1 .. 5n` registers, a stack of no frame (1 in 10) or one (SSNI needs at most one), an
  instruction memory of `1 .. n` copies of one instruction chosen by the register contents
  (`genInstr`, `bespoke`'s `ainstrSSNI` weights), and a PC into it;
- integers: uniformly in `[-5n, 5n]` (weight 10), `0` (weight 1), or a code address (weight 10);
  values: an integer, a pointer into a frame, or a label, uniformly; labels uniformly;
- the observer label uniformly, and the second state `genVaryState`: `bespoke`'s
  `gen_vary_SState` (a non-observable atom gets a new value, 9 times in 10 of the same kind; a
  non-observable frame new contents of its length or one more; a stack frame with a non-observable
  return address, and the registers and PC of a state with a non-observable PC, are drawn anew).

At size 2 the maxima are `bespoke`'s constants (2 frames of 2 atoms, 10 registers, 2 instructions,
integers in `[-10, 10]` as Plausible's `Int` at its default size 10).

The generator calls the root package's machine data types and memory operations (`alloc`,
`Memory.get_memframe`, `Memory.upd_memframe`, `Memory.get_blocks`) and `bespoke`'s
`groupRegisters`, but not the rule table (`Impl.lean`, the only mutated code), so the inputs do not
depend on the active mutant.
-/

namespace BasaltIFC
open IFC Label Instr Value Atom Ptr_atom Pointer StackFrame Stack SState Variation
open IFC.Strategies (Info groupRegisters onNonEmpty)

/-- An element of `xs`, uniformly, or `d` if `xs` is empty (QuickChick's `elems_`). -/
def elemsOr [Gen G] (d : α) : List α → G α
  | [] => pure d
  | x :: xs => elements (x :: xs)

def genLabel [Gen G] : G Label := elements [L, M1, M2, H]

/-- A label the observer `obs` cannot see (`H` if there is none). -/
def genHighLabel [Gen G] (obs : Label) : G Label :=
  elemsOr H ([L, M1, M2, H].filter fun l => !isLow l obs)

/-- An index into a list of length `len`: uniformly in `[0, len - 1]`, `0` if `len ≤ 0`. -/
def genIndex [Gen G] (len : Int) : G Int :=
  if h : 0 ≤ len - 1 then chooseInt 0 (len - 1) h else pure 0

def genBinOpT [Gen G] : G BinOpT := elements [.BAdd, .BMult, .BJoin, .BFlowsTo, .BEq]

/-- An integer at size `n`: uniformly in `[-5n, 5n]`, `0`, or a code address. -/
def genInt [Gen G] (n : Nat) (inf : Info) : G Int :=
  frequency! [
    (10, fun _ => chooseInt (-(5 * n : Int)) (5 * n) (by omega)),
    (1, fun _ => pure 0),
    (10, fun _ => genIndex inf.code_len)]

def genPointer [Gen G] (inf : Info) : G Pointer := do
  let (mf, len) ← elemsOr (inf.def_block, 0) inf.data_len
  let addr ← genIndex len
  return Ptr mf addr

def genValue [Gen G] (n : Nat) (inf : Info) : G Value :=
  oneOf! [
    fun _ => Vint <$> genInt n inf,
    fun _ => Vptr <$> genPointer inf,
    fun _ => Vlab <$> genLabel]

def genAtom [Gen G] (n : Nat) (inf : Info) : G Atom := do
  let v ← genValue n inf
  let l ← genLabel
  return Atm v l

def genPC [Gen G] (inf : Info) : G Ptr_atom := do
  let l ← genLabel
  let a ← genIndex inf.code_len
  return PAtm a l

def genRegisters [Gen G] (n : Nat) (inf : Info) : G regSet := vectorOf inf.no_regs (genAtom n inf)

def genStackFrame [Gen G] (n : Nat) (inf : Info) : G StackFrame := do
  let regs ← genRegisters n inf
  let pc ← genPC inf
  let target ← genIndex inf.no_regs
  let retLab ← genLabel
  return SF pc regs target retLab

/-- No stack frame (1 in 10) or one. -/
def genStack [Gen G] (n : Nat) (inf : Info) : G Stack :=
  frequency! [
    (1, fun _ => pure (ST [])),
    (9, fun _ => do
      let sf ← genStackFrame n inf
      return ST [sf])]

/-! ## The instruction -/

/-- An instruction for the state `st`, by its register contents, with `bespoke`'s `ainstrSSNI`
weights (an instruction that needs a data pointer, a code pointer, an integer or a label register
only when `st` has one, `BRet` only with a stack frame, never `Halt`). -/
def genInstr [Gen G] (n : Nat) (st : SState) : G Instr :=
  let ⟨_, _, stk, regs, _⟩ := st
  let (dptr, cptr, num, lab) := groupRegisters st regs [] [] [] [] 0
  let genReg := genIndex regs.length
  frequency! [
    (1, fun _ => pure Nop),
    (10, fun _ => PcLab <$> genReg),
    (10, fun _ => do let r1 ← genReg; let r2 ← genReg; return Lab r1 r2),
    (onNonEmpty dptr 10, fun _ => do let r1 ← elemsOr 0 dptr; let r2 ← genReg; return MLab r1 r2),
    (10, fun _ => do let l ← genLabel; let r ← genReg; return PutLab l r),
    (10 * onNonEmpty cptr 1 * onNonEmpty lab 1, fun _ => do
      let r1 ← elemsOr 0 cptr; let r2 ← elemsOr 0 lab; let r3 ← genReg
      return BCall r1 r2 r3),
    (if !(unStack stk).isEmpty then 50 else 0, fun _ => pure BRet),
    (200 * onNonEmpty num 1 * onNonEmpty lab 1, fun _ => do
      let r1 ← elemsOr 0 num; let r2 ← elemsOr 0 lab; let r3 ← genReg
      return Alloc r1 r2 r3),
    (onNonEmpty dptr 10, fun _ => do let r1 ← elemsOr 0 dptr; let r2 ← genReg; return Load r1 r2),
    (onNonEmpty dptr 100, fun _ => do let r1 ← elemsOr 0 dptr; let r2 ← genReg; return Store r1 r2),
    (onNonEmpty dptr 100, fun _ => do let r1 ← elemsOr 0 dptr; let r2 ← genReg; return Write r1 r2),
    (onNonEmpty cptr 10, fun _ => Jump <$> elemsOr 0 cptr),
    (onNonEmpty num 10, fun _ => do
      let k ← chooseInt (-1) 2
      let r ← elemsOr 0 num
      return BNZ k r),
    (10 * onNonEmpty dptr 1 * onNonEmpty num 1, fun _ => do
      let r1 ← elemsOr 0 dptr; let r2 ← elemsOr 0 num; let r3 ← genReg
      return PSetOff r1 r2 r3),
    (10, fun _ => do
      let k ← chooseInt (-(5 * n : Int)) (5 * n) (by omega)
      let r ← genReg
      return Put k r),
    (onNonEmpty num 10, fun _ => do
      let o ← genBinOpT; let r1 ← elemsOr 0 num; let r2 ← elemsOr 0 num; let r3 ← genReg
      return BinOp o r1 r2 r3),
    (onNonEmpty dptr 10, fun _ => do let r1 ← elemsOr 0 dptr; let r2 ← genReg; return MSize r1 r2),
    (onNonEmpty dptr 10, fun _ => do let r1 ← elemsOr 0 dptr; let r2 ← genReg; return PGetOff r1 r2),
    (10, fun _ => do let r1 ← genReg; let r2 ← genReg; return Mov r1 r2)]
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)

/-! ## The variation -/

/-- An atom the observer `obs` cannot see gets a new value (9 times in 10 of the same kind). -/
def genVaryAtom [Gen G] (n : Nat) (obs : Label) (inf : Info) (a : Atom) : G Atom :=
  let ⟨v, l⟩ := a
  if isLow l obs then pure a
  else
    frequency! [
      (1, fun _ => do let v' ← genValue n inf; return Atm v' l),
      (9, fun _ => match v with
        | Vint _ => do let i ← genInt n inf; return Atm (Vint i) l
        | Vptr _ => do let p ← genPointer inf; return Atm (Vptr p) l
        | Vlab _ => do let l' ← genLabel; return Atm (Vlab l') l)]

/-- A PC the observer cannot see is drawn anew (and stays not observable). -/
def genVaryPC [Gen G] (obs : Label) (inf : Info) (pc : Ptr_atom) : G Ptr_atom :=
  let ⟨_, l⟩ := pc
  if isLow l obs then pure pc
  else do
    let a ← genIndex inf.code_len
    let l' ← genHighLabel obs
    return PAtm a l'

/-- A frame the observer cannot see gets new contents, of its length or one more; otherwise each
of its atoms is varied. -/
def genVaryFrame [Gen G] (n : Nat) (obs : Label) (inf : Info) (f : frame) : G frame :=
  let ⟨l, data⟩ := f
  if isHigh l obs then do
    let len ← chooseNat data.length (data.length + 1)
    let data' ← vectorOf len (genAtom n inf)
    return .Fr l data'
  else do
    let data' ← data.mapM (genVaryAtom n obs inf)
    return .Fr l data'

def genVaryMemory [Gen G] (n : Nat) (obs : Label) (inf : Info) (m : memory) : G memory :=
  (Memory.get_blocks all_labels m).foldlM (init := m) fun m b =>
    match Memory.get_memframe m b with
    | some f => do
      let f' ← genVaryFrame n obs inf f
      return (Memory.upd_memframe m b f').getD m
    | none => pure m

/-- A stack frame: its saved registers are varied if its return address is observable; otherwise
it is drawn anew (its return address not observable). -/
def genVaryStackFrame [Gen G] (n : Nat) (obs : Label) (inf : Info) (sf : StackFrame) :
    G StackFrame :=
  let ⟨pc, rs, r, l⟩ := sf
  if isLow (pc_lab pc) obs then do
    let rs' ← rs.mapM (genVaryAtom n obs inf)
    return SF pc rs' r l
  else do
    let rs' ← genRegisters n inf
    let pc' ← genVaryPC obs inf pc
    let l' ← genLabel
    let r' ← genIndex inf.no_regs
    return SF pc' rs' r' l'

/-- The second state of the variation: what the observer `obs` can see of `st` is kept. -/
def genVaryState [Gen G] (n : Nat) (obs : Label) (inf : Info) (st : SState) : G SState :=
  let ⟨im, m, ⟨sfs⟩, r, pc⟩ := st
  if isLow (pc_lab pc) obs then do
    let r' ← r.mapM (genVaryAtom n obs inf)
    let m' ← genVaryMemory n obs inf m
    let sfs' ← sfs.mapM (genVaryStackFrame n obs inf)
    return St im m' (ST sfs') r' pc
  else do
    let pc' ← genVaryPC obs inf pc
    let m' ← genVaryMemory n obs inf m
    let sfs' ← sfs.mapM (genVaryStackFrame n obs inf)
    let r' ← genRegisters n inf
    return St im m' (ST sfs') r' pc'

/-! ## The state and the variation -/

/-- `k` frames of `1 .. n` atoms, at stamp `bot`, with their lengths (newest first). -/
def genFrames [Gen G] (n : Nat) : Nat → memory × List (mframe × Int) → G (memory × List (mframe × Int))
  | 0, ml => pure ml
  | k + 1, (m, fs) => do
    let len ← chooseNat 1 (max 1 n) (Nat.le_max_left _ _)
    let l ← genLabel
    match alloc len l bot (Atm (Vint 0) bot) m with
    | some (mf, m') => genFrames n k (m', (mf, (len : Int)) :: fs)
    | none => genFrames n k (m, fs)

/-- Fill each frame with generated atoms. -/
def genFrameContents [Gen G] (n : Nat) (inf : Info) (m : memory) : G memory :=
  inf.data_len.foldlM (init := m) fun m (b, _) =>
    match Memory.get_memframe m b with
    | some (.Fr l data) => do
      let data' ← vectorOf data.length (genAtom n inf)
      return (Memory.upd_memframe m b (.Fr l data')).getD m
    | none => pure m

/-- A variation at size `n` (the module docstring). -/
def genVariation [Gen G] (n : Nat) : G (Variation SState) := do
  let frameCount ← chooseNat 1 (max 1 n) (Nat.le_max_left _ _)
  let (m0, dfs) ← genFrames n frameCount (Memory.empty Atom, [])
  let codeLen ← chooseNat 1 (max 1 n) (Nat.le_max_left _ _)
  let regCount ← chooseNat 1 (max 1 (5 * n)) (Nat.le_max_left _ _)
  match dfs with
  | (dflt, _) :: _ =>
    let inf : Info := ⟨dflt, codeLen, dfs, regCount⟩
    let pc ← genPC inf
    let regs ← genRegisters n inf
    let stk ← genStack n inf
    let m ← genFrameContents n inf m0
    let st0 := St (List.replicate codeLen Nop) m stk regs pc
    let i ← genInstr n st0
    let st := St (List.replicate codeLen i) m stk regs pc
    let obs ← genLabel
    let st' ← genVaryState n obs inf st
    return Var obs st st'
  | [] => pure (Var bot IFC.Strategies.failed_SState IFC.Strategies.failed_SState)

/-- `genVariation` at Basalt's ambient size. -/
def genVariationSized [Gen G] [Sized G] : G (Variation SState) :=
  Sized.sized genVariation

end BasaltIFC
