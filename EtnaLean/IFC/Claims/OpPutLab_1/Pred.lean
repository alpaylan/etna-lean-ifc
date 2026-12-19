import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpPutLab_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpPutLab_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpPutLab_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpPutLab_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpPutLab_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpPutLab_1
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

/-- The target register of the state's current instruction, if that instruction is a `PutLab`
whose target register exists in the state's register file. -/
def putLabTarget (st : SState) : Option regId :=
  match SState_instr_lookup st with
  | some (.PutLab _ r) => if (registerContent (st_regs st) r).isSome then some r else none
  | _ => none

/-- The register files `rs1`, `rs2` (whose first register has index `i`) are told apart by the
observer `lab` somewhere other than register `r`: they have different lengths, or some register
of index `≠ r` holds atoms that are not `indist_atom` at `lab`. -/
def regsDifferOutside (lab : Label) (r : regId) : Int → regSet → regSet → Bool
  | _, [], [] => false
  | i, a1 :: rs1, a2 :: rs2 =>
    (i != r && !indist_atom lab a1 a2) || regsDifferOutside lab r (i + 1) rs1 rs2
  | _, _, _ => true

/-- The observer `lab` tells the two states apart in something other than register `r`, in the
parts it only sees when the PC is observable: the PC addresses differ, the stacks are not
`indist_stack`, or the registers differ outside `r`. -/
def visibleDifferenceOutside (lab : Label) (r : regId) (st1 st2 : SState) : Bool :=
  (st_pc st1).1 != (st_pc st2).1 ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  regsDifferOutside lab r 0 (st_regs st1) (st_regs st2)

/-- b(x): the first state's PC is not observable at `lab`, both states are at a `PutLab` whose
target register exists, and the observer can tell the states apart in their PC addresses, their
stacks, or their registers other than the first state's `PutLab` target. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match putLabTarget st1, putLabTarget st2 with
    | some r, some _ =>
      !is_low_SState st1 lab && visibleDifferenceOutside lab r st1 st2
    | _, _ => false


end IFC.Claims.OpPutLab_1
