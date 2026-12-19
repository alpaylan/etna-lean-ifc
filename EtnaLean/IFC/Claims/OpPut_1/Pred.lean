import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpPut_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpPut_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpPut_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpPut_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpPut_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpPut_1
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

/-- The instruction at the state's PC is `Put x r` whose destination register `r` exists in the
state's register file. -/
def putWithValidDest (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.Put _ r) => (registerContent (st_regs st) r).isSome
  | _ => false

/-- The destination register of the `Put` at the state's PC (`none` if it is not a `Put`). -/
def putDest (st : SState) : Option Int :=
  match SState_instr_lookup st with
  | some (.Put _ r) => some r
  | _ => none

/-- The two register files have different lengths, or some register whose index `i` is not
`r` holds atoms the observer at `lab` can tell apart. `i` is the index of the head. -/
def regsDifferOutside (lab : Label) (r : Int) : Int → regSet → regSet → Bool
  | _, [], [] => false
  | i, a1 :: rs1, a2 :: rs2 =>
    (i != r && !indist_atom lab a1 a2) || regsDifferOutside lab r (i + 1) rs1 rs2
  | _, _, _ => true

/-- The observer can tell the two high-PC states apart in a way the `Put` step does not erase:
different PC addresses, distinguishable stacks, or distinguishable registers other than the
`Put`'s destination. -/
def visibleDifference (lab : Label) (st1 st2 : SState) : Bool :=
  (st_pc st1).1 != (st_pc st2).1 ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  match putDest st1 with
  | some r => regsDifferOutside lab r 0 (st_regs st1) (st_regs st2)
  | none => false

/-- b(x): both states are about to execute a `Put` (with an existing destination register) at a
PC the observer cannot see, and the observer can already tell them apart (`visibleDifference`).
-/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    !is_low_SState st1 lab && putWithValidDest st1 && putWithValidDest st2 &&
      visibleDifference lab st1 st2


end IFC.Claims.OpPut_1
