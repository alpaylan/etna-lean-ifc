import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBCall_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBCall_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBCall_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBCall_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBCall_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBCall_2
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/
open IFC Etna Value Atom

/-- `st`'s current instruction is `BCall r1 r2 r3` with register `r1` holding an integer (the
call target) and register `r2` holding a label value; then `some K`, the label of the atom in
`r2`. Otherwise `none`. -/
def bcallArgLabel (st : SState) : Option Label :=
  match SState_instr_lookup st with
  | some (.BCall r1 r2 _) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vint _) _), some (Atm (Vlab _) K) => some K
    | _, _ => none
  | _ => none

/-- `st1`'s PC is not observable at `lab`, and it is about to execute a `BCall` whose label
argument (register `r2`) carries a label `K` that is observable at `lab`. -/
def highPcCallWithLowArgLabel (lab : Label) (st1 : SState) : Bool :=
  !is_low_SState st1 lab &&
    match bcallArgLabel st1 with
    | some K => isLow K lab
    | none => false

/-- b(x): a high-PC `BCall` in `st1` whose label argument is observable to the observer. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 _ => highPcCallWithLowArgLabel lab st1


end IFC.Claims.OpBCall_2
