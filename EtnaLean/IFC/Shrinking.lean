import Plausible
import EtnaLean.IFC.SSNI
/-!
# ETNA IFC: shrinking variations

Two variation shrinkers:

- `shrinkVSState`, Rocq's (a port of `etna-rocq-ifc/Src/Shrinking.v`): it shrinks the register
  contents of the two states pairwise (`shrinkVRegs`; observable atoms to equal smaller atoms,
  others independently, and their labels), and the stack shrinker (`shrinkSStateStack`) is
  Rocq's, which returns nothing. Coq's `Z` shrinker is QuickChick's `shrinkZAux`. The Rocq
  runners use `forAll`, not `forAllShrink`, so there it is unused. `rocqShrinkable` is it as a
  `Shrinkable` instance (not registered).
- `shrinkVariation`, this workload's (the registered `Shrinkable` instance, so `--shrink` uses
  it): it also shrinks the instruction memory, the memory frames, the stack frames, the PC and
  the observer label (see its section below).
-/

namespace IFC
open Label Value Atom Pointer Ptr_atom StackFrame Stack SState Variation Instr

def shrinkLabel (l : Label) : List Label :=
  match l with
  | L => []
  | M1 | M2 => [L]
  | H => [L, M1, M2]

/-- QuickChick's `shrinkZAux` (`Z.div2` rounds down, as `Int` division by `2`). -/
def shrinkZ (x : Int) : List Int :=
  if x = 0 then []
  else if 0 < x then ((x - 1) :: (x / 2) :: shrinkZ (x / 2)).reverse
  else ((x + 1) :: (x / 2 + 1) :: shrinkZ (x / 2 + 1)).reverse
termination_by x.natAbs
decreasing_by all_goals omega

def shrinkPointer (p : Pointer) : List Pointer :=
  let ⟨mf, i⟩ := p
  (shrinkZ i).map (Ptr mf)

def shrinkValue (v : Value) : List Value :=
  match v with
  | Vint i => (shrinkZ i).map Vint
  | Vptr p => Vint 0 :: (shrinkPointer p).map Vptr
  | Vlab l => Vint 0 :: (shrinkLabel l).map Vlab

/-- Rocq's `shrVVal`: shrink an observable value to equal smaller values on both sides. -/
def shrinkV_value (vv : Variation Value) : List (Variation Value) :=
  match vv with
  | Var lab (Vint i) (Vint _) => (shrinkZ i).map fun i => Var lab (Vint i) (Vint i)
  | Var lab (Vptr p) (Vptr _) => (shrinkPointer p).map fun p => Var lab (Vptr p) (Vptr p)
  | Var lab (Vlab l) (Vlab _) => (shrinkLabel l).map fun l => Var lab (Vlab l) (Vlab l)
  | _ => []

def shrinkVLabeled {A B : Type} (c : B → Label → A) (b b' : B) (l lab : Label) :
    List (Variation A) :=
  (shrinkLabel l).flatMap fun ls =>
    if flows ls lab then [Var lab (c b ls) (c b ls), Var lab (c b' ls) (c b' ls)]
    else [Var lab (c b ls) (c b' ls)]

/-- Rocq's `shrVAtom`. -/
def shrinkV_atom (va : Variation Atom) : List (Variation Atom) :=
  match va with
  | Var lab (Atm v l) (Atm v' l') =>
  if flows l lab then
    (shrinkV_value (Var lab v v')).map fun x =>
      let ⟨_, v1, v2⟩ := x
      Var lab (Atm v1 l) (Atm v2 l')
  else
    let a1s := (shrinkValue v).map fun v1 => Atm v1 l
    let a2s := (shrinkValue v').map fun v2 => Atm v2 l
    a1s.map (fun a => Var lab a (Atm v' l')) ++
    a2s.map (fun a' => Var lab (Atm v l) a') ++
    (a1s.map fun a => a2s.map fun a' => Var lab a a').flatten ++
    shrinkVLabeled Atm v v' l lab

/-- Rocq's `shrVStack`: no stack shrinking. -/
def shrinkV_stack (_vs : Variation Stack) : List (Variation Stack) := []

def liftStackSState (st1 st2 : SState) : List (Variation Stack) → List (Variation SState)
  | [] => []
  | Var lab s1' s2' :: t =>
    let ⟨im1, m1, _, regs1, pc1⟩ := st1
    let ⟨im2, m2, _, regs2, pc2⟩ := st2
    Var lab (St im1 m1 s1' regs1 pc1) (St im2 m2 s2' regs2 pc2) :: liftStackSState st1 st2 t

def shrinkSStateStack (v : Variation SState) : List (Variation SState) :=
  let ⟨lab, st1, st2⟩ := v
  liftStackSState st1 st2 (shrinkV_stack (Var lab (st_stack st1) (st_stack st2)))

def shrinkSState (x : Variation SState) : List (Variation SState) :=
  shrinkSStateStack x

def shrinkVRegContents (l : Label) : (prev prev' rest rest' : regSet) → List (Variation regSet)
  | prev, prev', h1 :: t1, h2 :: t2 =>
    let shrunk := shrinkV_atom (Var l h1 h2)
    (shrunk.map fun v' =>
      let ⟨_, h1', h2'⟩ := v'
      Var l (prev.reverseAux (h1' :: t1)) (prev'.reverseAux (h2' :: t2))) ++
    shrinkVRegContents l (h1 :: prev) (h2 :: prev') t1 t2
  | _, _, _, _ => []

def liftRegsSState (st1 st2 : SState) : List (Variation regSet) → List (Variation SState)
  | [] => []
  | Var lab regs1' regs2' :: t =>
    let ⟨im1, m1, s1, _, pc1⟩ := st1
    let ⟨im2, m2, s2, _, pc2⟩ := st2
    Var lab (St im1 m1 s1 regs1' pc1) (St im2 m2 s2 regs2' pc2) :: liftRegsSState st1 st2 t

def shrinkVRegs (v : Variation SState) : List (Variation SState) :=
  let ⟨l, st, st'⟩ := v
  liftRegsSState st st' (shrinkVRegContents l [] [] (st_regs st) (st_regs st'))

def shrinkVSState (x : Variation SState) : List (Variation SState) :=
  shrinkSState x ++ shrinkVRegs x

/-- Rocq's variation shrinker as a `Shrinkable` instance (`local instance` to use it). -/
@[instance_reducible] def rocqShrinkable : Plausible.Shrinkable (Variation SState) := ⟨shrinkVSState⟩

/-! ## The workload's variation shrinker

`shrinkVariation` shrinks the two states of a variation together, so that the candidates mostly
stay indistinguishable and well formed (the others are discards of `propSSNI_smart`, which the
greedy shrinker skips). In order (the greedy shrinker takes the first candidate that still fails):

1. drops: a stack frame, a memory frame (with the pointers to the later frames of its stamp
   renumbered), a register (from the registers and the saved registers of every stack frame, with
   the instructions' register operands and the stack frames' result registers renumbered), an
   instruction (with the PCs and return addresses after it renumbered), an atom of a memory frame,
   a saved register of a stack frame. Each from both states; for the lists that differ between
   the two states, also from one state only.
2. the observer label;
3. values, at aligned positions of the two states (the PC; each instruction, the same in both
   states; each memory frame's label and atoms; each stack frame and its parts; each register):
   equal parts to the same smaller part in both states, different parts first made equal (either
   way), then a shared label smaller on both sides, then each side on its own.

Every candidate is smaller in (number of list elements, number of different aligned parts, size
of the values and labels), lexicographically, so the greedy shrinker cannot cycle.
-/

/-- Shrinks of two aligned parts: the same smaller part on both sides if they are equal,
otherwise first either one on both sides, then each side on its own. -/
def shrinkPair {A : Type} [BEq A] (s : A → List A) (x y : A) : List (A × A) :=
  if x == y then (s x).map fun x' => (x', x')
  else [(x, x), (y, y)] ++ (s x).map (·, y) ++ (s y).map (x, ·)

def shrinkAtom (a : Atom) : List Atom :=
  let ⟨v, l⟩ := a
  (shrinkValue v).map (Atm · l) ++ (shrinkLabel l).map (Atm v ·)

/-- `shrinkPair` for atoms, with a shared label of different atoms shrunk on both sides (an
observer compares the labels of aligned atoms). -/
def shrinkAtomPair (a1 a2 : Atom) : List (Atom × Atom) :=
  if a1 == a2 then (shrinkAtom a1).map fun a => (a, a)
  else
    let ⟨v1, l1⟩ := a1
    let ⟨v2, l2⟩ := a2
    let shared := if l1 == l2 then (shrinkLabel l1).map fun l => (Atm v1 l, Atm v2 l) else []
    [(a1, a1), (a2, a2)] ++ shared ++ (shrinkAtom a1).map (·, a2) ++ (shrinkAtom a2).map (a1, ·)

/-- Shrink one element of a list. -/
def shrinkOne {A : Type} (s : A → List A) : List A → List (List A)
  | [] => []
  | x :: xs => (s x).map (· :: xs) ++ (shrinkOne s xs).map (x :: ·)

/-- Shrink one aligned pair of elements of two lists (up to the shorter one's length). -/
def shrinkPointwise {A : Type} (s : A → A → List (A × A)) :
    List A → List A → List (List A × List A)
  | x :: xs, y :: ys =>
    (s x y).map (fun p => (p.1 :: xs, p.2 :: ys)) ++
    (shrinkPointwise s xs ys).map fun p => (x :: p.1, y :: p.2)
  | _, _ => []

/-- Drop the element at an index from both lists (where present), and, if the lists differ, from
one of them. -/
def dropAligned {A : Type} [BEq A] (xs ys : List A) : List (List A × List A) :=
  let both := (List.range (max xs.length ys.length)).map fun i => (xs.eraseIdx i, ys.eraseIdx i)
  if xs == ys then both
  else
    both ++ (List.range xs.length).map (fun i => (xs.eraseIdx i, ys)) ++
      (List.range ys.length).map fun i => (xs, ys.eraseIdx i)

/-! ### Parts of a state -/

def shrinkPtrAtom (pc : Ptr_atom) : List Ptr_atom :=
  let ⟨i, l⟩ := pc
  (shrinkZ i).map (PAtm · l) ++ (shrinkLabel l).map (PAtm i ·)

def shrinkBinOpT (o : BinOpT) : List BinOpT :=
  match o with
  | .BAdd => []
  | _ => [.BAdd]

/-- An instruction's register operands, in order. -/
def instrRegs (i : Instr) : List regId :=
  match i with
  | Put _ r | PcLab r | PutLab _ r | Jump r | BNZ _ r => [r]
  | Mov a b | Load a b | Store a b | Write a b | Lab a b | PGetOff a b | MSize a b | MLab a b => [a, b]
  | BinOp _ a b c | BCall a b c | Alloc a b c | PSetOff a b c => [a, b, c]
  | Nop | Halt | BRet => []

/-- Replace an instruction's register operands (`instrRegs`). -/
def setInstrRegs (i : Instr) (rs : List regId) : Instr :=
  match i, rs with
  | Put n _, [r] => Put n r
  | PcLab _, [r] => PcLab r
  | PutLab l _, [r] => PutLab l r
  | Jump _, [r] => Jump r
  | BNZ n _, [r] => BNZ n r
  | Mov _ _, [a, b] => Mov a b
  | Load _ _, [a, b] => Load a b
  | Store _ _, [a, b] => Store a b
  | Write _ _, [a, b] => Write a b
  | Lab _ _, [a, b] => Lab a b
  | PGetOff _ _, [a, b] => PGetOff a b
  | MSize _ _, [a, b] => MSize a b
  | MLab _ _, [a, b] => MLab a b
  | BinOp o _ _ _, [a, b, c] => BinOp o a b c
  | BCall _ _ _, [a, b, c] => BCall a b c
  | Alloc _ _ _, [a, b, c] => Alloc a b c
  | PSetOff _ _ _, [a, b, c] => PSetOff a b c
  | i, _ => i

/-- An instruction's constants, then its register operands. -/
def shrinkInstr (i : Instr) : List Instr :=
  let consts := match i with
    | Put n r => (shrinkZ n).map (Put · r)
    | BNZ n r => (shrinkZ n).map (BNZ · r)
    | PutLab l r => (shrinkLabel l).map (PutLab · r)
    | BinOp o a b c => (shrinkBinOpT o).map (BinOp · a b c)
    | _ => []
  consts ++ (shrinkOne shrinkZ (instrRegs i)).map (setInstrRegs i)

def mapAtoms (f : Atom → Atom) (st : SState) : SState :=
  let ⟨im, m, ⟨sfs⟩, r, pc⟩ := st
  St im (Memory.map (fun ⟨l, d⟩ => .Fr l (d.map f)) m)
    (ST (sfs.map fun ⟨p, rs, x, b⟩ => SF p (rs.map f) x b)) (r.map f) pc

/-- Drop the frame `b` (its stamp's later frames move down by one, and so do the pointers to
them). -/
def dropFrame (b : mframe) (st : SState) : SState :=
  let (i, s) := b
  let renumber (a : Atom) : Atom :=
    match a with
    | Atm (Vptr (Ptr (j, s') off)) l =>
      if s' == s && j > i then Atm (Vptr (Ptr (j - 1, s') off)) l else a
    | _ => a
  let ⟨im, m, stk, r, pc⟩ := mapAtoms renumber st
  let frames := m.this.filterMap fun (k, frs) =>
    if k == s then
      let frs' := frs.eraseIdx i.toNat
      if frs'.isEmpty then none else some (k, frs')
    else some (k, frs)
  St im ⟨frames⟩ stk r pc

/-- Drop register `k` from the registers and from every stack frame's saved registers, and
renumber the register operands and result registers above it. -/
def dropRegister (k : Nat) (st : SState) : SState :=
  let ren (x : regId) : regId := if x > k then x - 1 else x
  let ⟨im, m, ⟨sfs⟩, r, pc⟩ := st
  St (im.map fun i => setInstrRegs i ((instrRegs i).map ren)) m
    (ST (sfs.map fun ⟨p, rs, x, b⟩ => SF p (rs.eraseIdx k) (ren x) b)) (r.eraseIdx k) pc

/-- Drop instruction `k`, and move the PC and the return addresses after it down by one. -/
def dropInstr (k : Nat) (st : SState) : SState :=
  let ren (p : Ptr_atom) : Ptr_atom :=
    let ⟨a, l⟩ := p
    if a > k then PAtm (a - 1) l else p
  let ⟨im, m, ⟨sfs⟩, r, pc⟩ := st
  St (im.eraseIdx k) m (ST (sfs.map fun ⟨p, rs, x, b⟩ => SF (ren p) rs x b)) r (ren pc)

def withMem (st : SState) (m : memory) : SState :=
  let ⟨im, _, stk, r, pc⟩ := st
  St im m stk r pc

def withStack (st : SState) (sfs : List StackFrame) : SState :=
  let ⟨im, m, _, r, pc⟩ := st
  St im m (ST sfs) r pc

def withRegs (st : SState) (r : regSet) : SState :=
  let ⟨im, m, stk, _, pc⟩ := st
  St im m stk r pc

def withPC (st : SState) (pc : Ptr_atom) : SState :=
  let ⟨im, m, stk, r, _⟩ := st
  St im m stk r pc

def withImem (st : SState) (im : imem) : SState :=
  let ⟨_, m, stk, r, pc⟩ := st
  St im m stk r pc

/-- The frames of either state's memory. -/
def framesOf (st1 st2 : SState) : List mframe :=
  let b1 := Memory.get_blocks all_labels (st_mem st1)
  b1 ++ (Memory.get_blocks all_labels (st_mem st2)).filter (· ∉ b1)

/-- Replace the frame `b` of both states (where both have it) by the pairs `cands` gives. -/
def onFrame (st1 st2 : SState) (b : mframe)
    (cands : frame → frame → List (frame × frame)) : List (SState × SState) :=
  match Memory.get_memframe (st_mem st1) b, Memory.get_memframe (st_mem st2) b with
  | some f1, some f2 =>
    (cands f1 f2).filterMap fun (f1', f2') =>
      match Memory.upd_memframe (st_mem st1) b f1', Memory.upd_memframe (st_mem st2) b f2' with
      | some m1, some m2 => some (withMem st1 m1, withMem st2 m2)
      | _, _ => none
  | _, _ => []

def dropFrameAtoms (f1 f2 : frame) : List (frame × frame) :=
  let ⟨l1, d1⟩ := f1
  let ⟨l2, d2⟩ := f2
  (dropAligned d1 d2).map fun (d1', d2') => (.Fr l1 d1', .Fr l2 d2')

def shrinkFramePair (f1 f2 : frame) : List (frame × frame) :=
  let ⟨l1, d1⟩ := f1
  let ⟨l2, d2⟩ := f2
  (shrinkPair shrinkLabel l1 l2).map (fun (l1', l2') => (.Fr l1' d1, .Fr l2' d2)) ++
  (shrinkPointwise shrinkAtomPair d1 d2).map fun (d1', d2') => (.Fr l1 d1', .Fr l2 d2')

def dropSavedRegs (sf1 sf2 : StackFrame) : List (StackFrame × StackFrame) :=
  let ⟨p1, rs1, x1, b1⟩ := sf1
  let ⟨p2, rs2, x2, b2⟩ := sf2
  (dropAligned rs1 rs2).map fun (rs1', rs2') => (SF p1 rs1' x1 b1, SF p2 rs2' x2 b2)

def shrinkStackFramePair (sf1 sf2 : StackFrame) : List (StackFrame × StackFrame) :=
  let ⟨p1, rs1, x1, b1⟩ := sf1
  let ⟨p2, rs2, x2, b2⟩ := sf2
  -- made equal only towards the one with fewer saved registers (no more list elements)
  (if sf1 == sf2 then []
   else (if rs1.length ≤ rs2.length then [(sf1, sf1)] else []) ++
     (if rs2.length ≤ rs1.length then [(sf2, sf2)] else [])) ++
  (shrinkPair shrinkPtrAtom p1 p2).map (fun (p1', p2') => (SF p1' rs1 x1 b1, SF p2' rs2 x2 b2)) ++
  (shrinkPair shrinkZ x1 x2).map (fun (x1', x2') => (SF p1 rs1 x1' b1, SF p2 rs2 x2' b2)) ++
  (shrinkPair shrinkLabel b1 b2).map (fun (b1', b2') => (SF p1 rs1 x1 b1', SF p2 rs2 x2 b2')) ++
  (shrinkPointwise shrinkAtomPair rs1 rs2).map fun (rs1', rs2') =>
    (SF p1 rs1' x1 b1, SF p2 rs2' x2 b2)

/-! ### The two states together -/

/-- Step 1: the drops. -/
def dropStatePair (st1 st2 : SState) : List (SState × SState) :=
  let sfs1 := unStack (st_stack st1)
  let sfs2 := unStack (st_stack st2)
  let regCount := max (st_regs st1).length (st_regs st2).length
  let im := st_imem st1
  (dropAligned sfs1 sfs2).map (fun (s1, s2) => (withStack st1 s1, withStack st2 s2)) ++
  (framesOf st1 st2).map (fun b => (dropFrame b st1, dropFrame b st2)) ++
  (List.range regCount).map (fun k => (dropRegister k st1, dropRegister k st2)) ++
  (if im == st_imem st2 then (List.range im.length).map fun k => (dropInstr k st1, dropInstr k st2)
   else []) ++
  (framesOf st1 st2).flatMap (fun b => onFrame st1 st2 b dropFrameAtoms) ++
  (shrinkPointwise dropSavedRegs sfs1 sfs2).map fun (s1, s2) => (withStack st1 s1, withStack st2 s2)

/-- Step 3: the values. -/
def shrinkStatePairValues (st1 st2 : SState) : List (SState × SState) :=
  let im := st_imem st1
  (shrinkPair shrinkPtrAtom (st_pc st1) (st_pc st2)).map
    (fun (p1, p2) => (withPC st1 p1, withPC st2 p2)) ++
  (if im == st_imem st2 then (shrinkOne shrinkInstr im).map fun im' => (withImem st1 im', withImem st2 im')
   else []) ++
  (framesOf st1 st2).flatMap (fun b => onFrame st1 st2 b shrinkFramePair) ++
  (shrinkPointwise shrinkStackFramePair (unStack (st_stack st1)) (unStack (st_stack st2))).map
    (fun (s1, s2) => (withStack st1 s1, withStack st2 s2)) ++
  (shrinkPointwise shrinkAtomPair (st_regs st1) (st_regs st2)).map
    fun (r1, r2) => (withRegs st1 r1, withRegs st2 r2)

/-- The workload's variation shrinker (the module docstring and the section above). -/
def shrinkVariation (v : Variation SState) : List (Variation SState) :=
  let ⟨obs, st1, st2⟩ := v
  (dropStatePair st1 st2).map (fun (a, b) => Var obs a b) ++
  (shrinkLabel obs).map (Var · st1 st2) ++
  (shrinkStatePairValues st1 st2).map fun (a, b) => Var obs a b

instance : Plausible.Shrinkable (Variation SState) := ⟨shrinkVariation⟩

end IFC
