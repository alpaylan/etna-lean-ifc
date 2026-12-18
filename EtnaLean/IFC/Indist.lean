import EtnaLean.IFC.Machine
/-!
# ETNA IFC: indistinguishability

Port of `etna-rocq-ifc/Src/Indist.v`: when an observer at label `lab` cannot tell two values,
atoms, frames, memories, stacks or machine states apart. Rocq's `Indist` type class instances are
plain functions here (`indist_option`, `indist_list`, ..., `indist`), one per instance.
-/

namespace IFC
open Value Atom Ptr_atom StackFrame Stack SState

def indist_option {A : Type} (ind : Label → A → A → Bool) (obs : Label) :
    Option A → Option A → Bool
  | none, none => true
  | some x1, some x2 => ind obs x1 x2
  | _, _ => false

def indist_list {A : Type} (ind : Label → A → A → Bool) (lab : Label) (l1 l2 : List A) : Bool :=
  l1.length == l2.length && (l1.zip l2).all fun p => ind lab p.1 p.2

/-- Values: syntactic equality (the per-stamp allocator makes pointers comparable). -/
def indist_value (_lab : Label) (v1 v2 : Value) : Bool := v1 == v2

/-- Atoms: equal labels, and equal values unless the label is not observable. -/
def indist_atom (lab : Label) (a1 a2 : Atom) : Bool :=
  let ⟨v1, l1⟩ := a1
  let ⟨v2, l2⟩ := a2
  l1 == l2 && (isHigh l1 lab || indist_value lab v1 v2)

def indist_frame (lab : Label) (f1 f2 : frame) : Bool :=
  let .Fr l1 vs1 := f1
  let .Fr l2 vs2 := f2
  l1 == l2 && (isHigh l1 lab || indist_list indist_atom lab vs1 vs2)

def blocks_stamped_below (lab : Label) (m : memory) : List mframe :=
  Memory.get_blocks (allThingsBelow lab) m

def indistMemAsym (lab : Label) (m1 m2 : memory) : Bool :=
  (blocks_stamped_below lab m1).all fun b =>
    indist_option indist_frame lab (Memory.get_memframe m1 b) (Memory.get_memframe m2 b)

def indist_mem (lab : Label) (m1 m2 : memory) : Bool :=
  indistMemAsym lab m1 m2 && indistMemAsym lab m2 m1

/-- Stack frames: if either return address is observable, equal return addresses, indistinguishable
saved registers, and equal result registers and result labels. -/
def indist_stackFrame (lab : Label) (sf1 sf2 : StackFrame) : Bool :=
  match sf1, sf2 with
  | SF p1 regs1 r1 l1, SF p2 regs2 r2 l2 =>
    -- Coq's `==>` (`implb`)
    !(isLow (pc_lab p1) lab || isLow (pc_lab p2) lab) ||
      (p1 == p2 && indist_list indist_atom lab regs1 regs2 && r1 == r2 && l1 == l2)

def indist_stack (lab : Label) (s1 s2 : Stack) : Bool :=
  indist_list indist_stackFrame lab (unStack s1) (unStack s2)

def indist_imem (_lab : Label) (imem1 imem2 : imem) : Bool := imem1 == imem2

/-- Drop the stack frames above the first one whose return address is observable. -/
def cropTop (lab : Label) (stk : List StackFrame) : List StackFrame :=
  let lowsf (sf : StackFrame) : Bool :=
    match sf with
    | SF (PAtm _ lab') _ _ _ => flows lab' lab
  stk.drop (stk.findIdx lowsf)

def indist (lab : Label) (st1 st2 : SState) : Bool :=
  indist_imem lab (st_imem st1) (st_imem st2) &&
  indist_mem lab (st_mem st1) (st_mem st2) &&
  if isLow (pc_lab (st_pc st1)) lab || isLow (pc_lab (st_pc st2)) lab then
    st_pc st1 == st_pc st2 &&
    indist_stack lab (st_stack st1) (st_stack st2) &&
    indist_list indist_atom lab (st_regs st1) (st_regs st2)
  else
    indist_list indist_stackFrame lab (cropTop lab (unStack (st_stack st1)))
      (cropTop lab (unStack (st_stack st2)))

end IFC
