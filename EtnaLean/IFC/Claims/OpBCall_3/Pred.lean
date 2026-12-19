import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBCall_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBCall_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBCall_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBCall_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBCall_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBCall_3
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

/-- Register `r` of `st` holds an integer (any label). -/
def regIsInt (st : SState) (r : regId) : Bool :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vint _) _) => true
  | _ => false

/-- The label value held in register `r` of `st`, if that register holds a label. -/
def regLabValue (st : SState) (r : regId) : Option Label :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vlab b) _) => some b
  | _ => none

/-- The two states hold different label values in register `r` (both registers hold labels). -/
def labValuesDiffer (st1 st2 : SState) (r : regId) : Bool :=
  match regLabValue st1 r, regLabValue st2 r with
  | some b1, some b2 => b1 != b2
  | _, _ => false

/-- b(x): `st1`'s PC is observable at the observer label and points at `BCall r1 r2 r3`, `r1`
holds an integer in both states, and `r2` holds a label value in both states, the two label
values being different (so `r2`'s own label is secret). -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    is_low_SState st1 lab &&
      match SState_instr_lookup st1 with
      | some (.BCall r1 r2 _) =>
        regIsInt st1 r1 && regIsInt st2 r1 && labValuesDiffer st1 st2 r2
      | _ => false


end IFC.Claims.OpBCall_3
