import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBCall_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBCall_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBCall_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBCall_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBCall_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBCall_1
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

/-- The register `r` of `rs` holds an integer (of any label). -/
def holdsInt (rs : regSet) (r : regId) : Bool :=
  match registerContent rs r with
  | some (.Atm (.Vint _) _) => true
  | _ => false

/-- The label value held by register `r` of `rs`, if it holds a label. -/
def heldLabel (rs : regSet) (r : regId) : Option Label :=
  match registerContent rs r with
  | some (.Atm (.Vlab b) _) => some b
  | _ => none

/-- The instruction at `st`'s PC is `BCall r1 r2 r3` whose address register `r1` holds an
integer and whose label register `r2` holds a label (the call's operands are well typed). -/
def bcallReady (st : SState) : Option (regId × regId) :=
  match SState_instr_lookup st with
  | some (.BCall r1 r2 _) =>
    if holdsInt (st_regs st) r1 && (heldLabel (st_regs st) r2).isSome then some (r1, r2)
    else none
  | _ => none

/-- `st2` also has well-typed operands in `r1`, `r2`, and the label values held in `r2` by the
two states differ. -/
def calleeLabelsDiffer (st1 st2 : SState) (r1 r2 : regId) : Bool :=
  holdsInt (st_regs st2) r1 &&
    match heldLabel (st_regs st1) r2, heldLabel (st_regs st2) r2 with
    | some b1, some b2 => b1 != b2
    | _, _ => false

/-- b(x): `st1` is at a well-typed `BCall r1 r2 _`, and either its PC is not observable at
`lab`, or it is observable, `st2`'s operands are well typed too, and the two states hold
different label values in `r2`. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match bcallReady st1 with
    | some (r1, r2) => !is_low_SState st1 lab || calleeLabelsDiffer st1 st2 r1 r2
    | none => false


end IFC.Claims.OpBCall_1
