import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBCall_6
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBCall_6: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBCall_6/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBCall_6.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBCall_6
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBCall_6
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

/-- The integer held by register `r` of `st`, with its label, when that register holds a `Vint`. -/
def regInt (st : SState) (r : regId) : Option (Int × Label) :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vint n) l) => some (n, l)
  | _ => none

/-- Register `r` of `st` holds a label value (`Vlab`). -/
def regIsLab (st : SState) (r : regId) : Bool :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vlab _) _) => true
  | _ => false

/-- In both states, the current instruction is `BCall r1 r2 _`, register `r2` holds a label value
and register `r1` holds an integer (call target) whose label is not observable at `lab`, and the
two call targets differ. -/
def highCallTargetsDiffer (lab : Label) (st1 st2 : SState) : Bool :=
  match SState_instr_lookup st1, SState_instr_lookup st2 with
  | some (.BCall r1 r2 _), some (.BCall r1' r2' _) =>
    r1 == r1' && r2 == r2' && regIsLab st1 r2 && regIsLab st2 r2 &&
    match regInt st1 r1, regInt st2 r1 with
    | some (a1, l1), some (a2, _) => isHigh l1 lab && a1 != a2
    | _, _ => false
  | _, _ => false

/-- b(x): the PC of `st1` is observable at the observer label, and both states execute a `BCall`
whose call-target register is secret (not observable) and holds different addresses in the two
states. -/
def member : Input → Bool
  | .Var lab st1 st2 => is_low_SState st1 lab && highCallTargetsDiffer lab st1 st2


end IFC.Claims.OpBCall_6
