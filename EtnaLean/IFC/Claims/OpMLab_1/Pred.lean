import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpMLab_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpMLab_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpMLab_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpMLab_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpMLab_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpMLab_1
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

/-- The state's current instruction is `MLab r1 r2`; returns `(r1, r2)`. -/
def mlabOperands (st : SState) : Option (regId × regId) :=
  match SState_instr_lookup st with
  | some (.MLab r1 r2) => some (r1, r2)
  | _ => none

/-- Register `r` of the state holds a pointer whose label is not observable at `obs`; returns
the pointer. -/
def highPointerIn (obs : Label) (st : SState) (r : regId) : Option Pointer :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vptr p) k) => if isHigh k obs then some p else none
  | _ => none

/-- Register `r` exists in the state (it is in range). -/
def regExists (st : SState) (r : regId) : Bool :=
  (registerContent (st_regs st) r).isSome

/-- The two pointers point to existing frames whose labels differ. -/
def frameLabelsDiffer (st1 st2 : SState) (p1 p2 : Pointer) : Bool :=
  match mlab (st_mem st1) p1, mlab (st_mem st2) p2 with
  | some c1, some c2 => c1 != c2
  | _, _ => false

/-- b(x): both states are at the same observable PC on an `MLab r1 r2` whose target register
`r2` exists, and `r1` holds, in each state, a pointer labelled above the observer that points to
an existing frame, the two frames having different labels. -/
def member : Input → Bool
  | .Var obs st1 st2 =>
    is_low_SState st1 obs &&
    match mlabOperands st1, mlabOperands st2 with
    | some (r1, r2), some (r1', r2') =>
      r1 == r1' && r2 == r2' && regExists st1 r2 && regExists st2 r2 &&
      match highPointerIn obs st1 r1, highPointerIn obs st2 r1 with
      | some p1, some p2 => frameLabelsDiffer st1 st2 p1 p2
      | _, _ => false
    | _, _ => false


end IFC.Claims.OpMLab_1
