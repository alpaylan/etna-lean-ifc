import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpWrite_7
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpWrite_7: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpWrite_7/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpWrite_7.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpWrite_7
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpWrite_7
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/
open IFC Etna

/-- The input-side view of a `Write r1 r2` at the PC of a state: `r1` holds the pointer `ptr`
(labelled `ptrLab`), `r2` holds the atom `src`, the cell at `ptr` currently holds `dst`, and the
frame of `ptr` is labelled `frameLab`. -/
structure WriteSite where
  ptr : Pointer
  ptrLab : Label
  src : Atom
  dst : Atom
  frameLab : Label

/-- The value of an atom. -/
def atomValue : Atom → Value
  | .Atm v _ => v

/-- The block (frame) a pointer points into. -/
def ptrBlock : Pointer → mframe
  | .Ptr fp _ => fp

/-- `some` site when the instruction at the PC of `st` is `Write r1 r2`, `r1` holds a pointer whose
cell exists in the memory of `st`, and `r2` holds an atom. -/
def writeSite (st : SState) : Option WriteSite :=
  match SState_instr_lookup st with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some a =>
      match load (st_mem st) p, mlab (st_mem st) p with
      | some old, some lf => some ⟨p, lp, a, old, lf⟩
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The Write's side condition holds: the source label flows to the frame label joined with the
label of the target cell's current atom. -/
def writeEnabled (w : WriteSite) : Bool :=
  flows (atom_lab w.src) (join w.frameLab (atom_lab w.dst))

/-- The target cell is observable at `obs` (its block's stamp, its frame's label and its current
atom's label all flow to `obs`) and its current value differs from the source register's value. -/
def targetsObservableCellWithNewValue (obs : Label) (w : WriteSite) : Bool :=
  flows (Memory.stamp (ptrBlock w.ptr)) obs && flows w.frameLab obs &&
    flows (atom_lab w.dst) obs && atomValue w.src != atomValue w.dst

/-- b(x): an enabled `Write` that changes an observable memory cell either
- under a PC that is not observable at `obs` (an implicit flow), or
- under an observable PC, through a pointer register that points to different cells in the two
  states (so the pointer's label is not observable), where either state's target cell is
  observable and gets a new value (both states' writes enabled). -/
def member : Input → Bool
  | .Var obs st1 st2 =>
    match writeSite st1 with
    | none => false
    | some w1 =>
      if !is_low_SState st1 obs then
        writeEnabled w1 && targetsObservableCellWithNewValue obs w1
      else
        match writeSite st2 with
        | none => false
        | some w2 =>
          writeEnabled w1 && writeEnabled w2 && w1.ptr != w2.ptr &&
            (targetsObservableCellWithNewValue obs w1 || targetsObservableCellWithNewValue obs w2)


end IFC.Claims.OpWrite_7
