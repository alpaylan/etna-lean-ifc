import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpWrite_6
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpWrite_6: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpWrite_6/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpWrite_6.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpWrite_6
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpWrite_6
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

/-- The operands of the `Write r1 r2` instruction at a state's PC, read from the state: the
pointer `ptr` held in `r1`, the value `newVal` held in `r2`, the atom currently stored at `ptr`
(value `oldVal`, label `oldLab`) and the label `frameLab` of `ptr`'s frame. -/
structure WriteOperands where
  ptr : Pointer
  newVal : Value
  oldVal : Value
  oldLab : Label
  frameLab : Label

/-- The operands of the state's instruction, when it is `Write r1 r2` with a pointer in `r1`
that points into an existing cell, and it is enabled: the label of `r2` flows to the label of
the atom stored at the pointer (`Write`'s side condition). `none` otherwise. -/
def enabledWrite (st : SState) : Option WriteOperands :=
  match SState_instr_lookup st with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) _), some (.Atm v lv) =>
      match load (st_mem st) p, mlab (st_mem st) p with
      | some (.Atm w lw), some lf =>
        if flows lv lw then some ⟨p, v, w, lw, lf⟩ else none
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The stamp of the block a pointer points into. -/
def ptrStamp : Pointer → Label
  | .Ptr fp _ => Memory.stamp fp

/-- The target cell is visible at `lab` (its block's stamp, its frame's label and its atom's
label all flow to `lab`) and the value to be written differs from the value stored there. -/
def overwritesVisibleCell (lab : Label) (o : WriteOperands) : Bool :=
  flows (ptrStamp o.ptr) lab && flows o.frameLab lab && flows o.oldLab lab && o.newVal != o.oldVal

/-- b(x): `st1` executes an enabled `Write`, and either
- its PC is visible at `lab`, `st2`'s `Write` is enabled too, the two states write through
  different pointers (possible only when the pointer register's label is secret), and one of
  the two writes overwrites a visible cell with a different value; or
- its PC is secret at `lab` and the write overwrites a visible cell with a different value. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match enabledWrite st1 with
    | none => false
    | some o1 =>
      if flows (pc_lab (st_pc st1)) lab then
        match enabledWrite st2 with
        | some o2 => o1.ptr != o2.ptr &&
            (overwritesVisibleCell lab o1 || overwritesVisibleCell lab o2)
        | none => false
      else overwritesVisibleCell lab o1


end IFC.Claims.OpWrite_6
