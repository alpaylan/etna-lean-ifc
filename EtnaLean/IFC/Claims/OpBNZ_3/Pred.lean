import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBNZ_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBNZ_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBNZ_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBNZ_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBNZ_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBNZ_3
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

/-- The integer held by register `r` of `st` together with its label, if that register holds
an integer. -/
def intReg (st : SState) (r : regId) : Option (Int × Label) :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vint m) k) => some (m, k)
  | _ => none

/-- The two states' copies of register `r` both hold integers, with a label that is not
observable at `lab`, and exactly one of the two integers is zero (the states disagree on the
branch condition of `BNZ`). -/
def secretBranchDiffers (lab : Label) (st1 st2 : SState) (r : regId) : Bool :=
  match intReg st1 r, intReg st2 r with
  | some (m1, k), some (m2, _) => isHigh k lab && ((m1 == 0) != (m2 == 0))
  | _, _ => false

/-- b(x): `st1` has an observable PC at a `BNZ n r` with a non-trivial offset (`n ≠ 1`), and
the tested register `r` is a secret integer that is zero in one state and non-zero in the
other. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    is_low_SState st1 lab &&
    match SState_instr_lookup st1 with
    | some (.BNZ n r) => n != 1 && secretBranchDiffers lab st1 st2 r
    | _ => false


end IFC.Claims.OpBNZ_3
