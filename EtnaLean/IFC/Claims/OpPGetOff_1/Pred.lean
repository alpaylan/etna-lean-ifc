import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpPGetOff_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpPGetOff_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpPGetOff_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpPGetOff_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpPGetOff_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpPGetOff_1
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

/-- The pointer offset held in register `r` of `st`, if that register holds a pointer. -/
def ptrOffsetAt (st : SState) (r : regId) : Option Int :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vptr (.Ptr _ off)) _) => some off
  | _ => none

/-- Register `r` exists in `st` (it is a valid, non-negative index into the registers). -/
def regInRange (st : SState) (r : regId) : Bool :=
  0 ≤ r && r < (st_regs st).length

/-- The instruction at `st`'s PC is `PGetOff r1 r2`, `st`'s PC is observable at `lab`, the
target register `r2` exists, and register `r1` holds pointers in both states whose offsets
differ (so, by indistinguishability, `r1`'s label is not observable at `lab`). -/
def lowPGetOffSecretOffset (lab : Label) (st1 st2 : SState) : Bool :=
  match SState_instr_lookup st1 with
  | some (.PGetOff r1 r2) =>
    is_low_SState st1 lab && regInRange st1 r2 &&
      match ptrOffsetAt st1 r1, ptrOffsetAt st2 r1 with
      | some o1, some o2 => o1 != o2
      | _, _ => false
  | _ => false

/-- b(x): an observable-PC `PGetOff` whose source register holds pointers with different
(hence secret) offsets in the two states. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 => lowPGetOffSecretOffset lab st1 st2


end IFC.Claims.OpPGetOff_1
