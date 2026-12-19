import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBRet_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBRet_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBRet_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBRet_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBRet_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBRet_2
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

open Value Atom Ptr_atom StackFrame Stack SState Variation

/-- The instruction at the state's PC is `BRet`. -/
def atBRet (st : SState) : Bool :=
  SState_instr_lookup st == some Instr.BRet

/-- The top frame of the state's stack, if any. -/
def topFrame (st : SState) : Option StackFrame :=
  (unStack (st_stack st)).head?

/-- The register `r` of `rs` holds a value whose label flows to `B`; returns that value. -/
def returnedValue (rs : regSet) (r : regId) (B : Label) : Option Value :=
  match registerContent rs r with
  | some (Atm v R) => if flows R B then some v else none
  | none => none

/-- `r` is a valid index of the saved registers `rs`. -/
def savedSlotExists (rs : regSet) (r : regId) : Bool :=
  (registerContent rs r).isSome

/-- b(x): both states execute `BRet` from a PC that the observer cannot see, out of the same
top stack frame whose return address and result label `B` the observer can see; in both states
the result register holds a value whose label flows to `B` (and the register exists among the
saved registers), and the two values differ. -/
def member (x : Input) : Bool :=
  match x with
  | Var lab st1 st2 =>
    isHigh (pc_lab (st_pc st1)) lab && atBRet st1 && atBRet st2 &&
    match topFrame st1, topFrame st2 with
    | some (SF p1 regs1 r1 B1), some (SF p2 regs2 r2 B2) =>
      isLow (pc_lab p1) lab && p1 == p2 && r1 == r2 && B1 == B2 && isLow B1 lab &&
      savedSlotExists regs1 r1 && savedSlotExists regs2 r1 &&
      match returnedValue (st_regs st1) r1 B1, returnedValue (st_regs st2) r1 B1 with
      | some v1, some v2 => v1 != v2
      | _, _ => false
    | _, _ => false


end IFC.Claims.OpBRet_2
