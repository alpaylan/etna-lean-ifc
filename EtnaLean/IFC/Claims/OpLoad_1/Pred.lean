import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpLoad_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpLoad_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpLoad_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpLoad_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpLoad_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpLoad_1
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

/-- The instruction at `st`'s PC is `Load r1 r2`: its operand registers `(r1, r2)`. -/
def loadOperands (st : SState) : Option (regId × regId) :=
  match SState_instr_lookup st with
  | some (.Load r1 r2) => some (r1, r2)
  | _ => none

/-- Register `r1` of `st` holds a pointer whose label is observable at `lab`, into a frame whose
label is observable at `lab`, and the pointed-to cell exists: the value stored in that cell. -/
def observableCellValue (lab : Label) (st : SState) (r1 : regId) : Option Value :=
  match registerContent (st_regs st) r1 with
  | some (.Atm (.Vptr p) k) =>
    match mlab (st_mem st) p, load (st_mem st) p with
    | some c, some (.Atm v _) => if isLow k lab && isLow c lab then some v else none
    | _, _ => none
  | _ => none

/-- Register `r` exists in `st`. -/
def hasRegister (st : SState) (r : regId) : Bool := (registerContent (st_regs st) r).isSome

/-- b(x): `st1`'s PC is observable and its instruction is `Load r1 r2` with an existing target
register `r2`; in both states `r1` is an observable pointer into an observable frame, and the
cells it points to hold different values in the two states (values that indistinguishability lets
differ only where the observer cannot see them, e.g. a cell whose own label is not observable). -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match loadOperands st1 with
    | some (r1, r2) =>
      is_low_SState st1 lab && hasRegister st1 r2 &&
        match observableCellValue lab st1 r1, observableCellValue lab st2 r1 with
        | some v1, some v2 => v1 != v2
        | _, _ => false
    | none => false


end IFC.Claims.OpLoad_1
