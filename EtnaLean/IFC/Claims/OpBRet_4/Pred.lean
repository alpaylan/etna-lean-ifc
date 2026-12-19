import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBRet_4
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBRet_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBRet_4/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBRet_4.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBRet_4
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBRet_4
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

/-- The top frame of a state's call stack, if the stack is not empty. -/
def topFrame (st : SState) : Option StackFrame :=
  match st_stack st with
  | .ST (sf :: _) => some sf
  | .ST [] => none

/-- Both states are about to execute `BRet`, and the first one's PC is not observable at `lab`. -/
def highPCReturn (lab : Label) (st1 st2 : SState) : Bool :=
  SState_instr_lookup st1 == some .BRet && SState_instr_lookup st2 == some .BRet &&
    isHigh (pc_lab (st_pc st1)) lab

/-- The two top frames have the same return address, result register and result label; the
return address's label and the result label are observable at `lab`; and the result register
exists among the frame's saved registers in both frames. -/
def sameObservableFrame (lab : Label) (sf1 sf2 : StackFrame) : Bool :=
  match sf1, sf2 with
  | .SF (.PAtm j1 lr1) regs1 r1 b1, .SF (.PAtm j2 lr2) regs2 r2 b2 =>
    j1 == j2 && lr1 == lr2 && r1 == r2 && b1 == b2 &&
      isLow lr1 lab && isLow b1 lab &&
      (registerContent regs1 r1).isSome && (registerContent regs2 r1).isSome

/-- The current registers named by the frame's result register hold different values in the two
states, and each one's label flows to the frame's result label joined with its return-PC label. -/
def returnedValuesDiffer (sf : StackFrame) (st1 st2 : SState) : Bool :=
  match sf with
  | .SF (.PAtm _ lr) _ r b =>
    match registerContent (st_regs st1) r, registerContent (st_regs st2) r with
    | some (.Atm v1 l1), some (.Atm v2 l2) =>
      v1 != v2 && flows l1 (join b lr) && flows l2 (join b lr)
    | _, _ => false

/-- b(x): a `BRet` taken from an unobservable PC into an observable caller frame whose result
label is observable, where the returned register holds different values in the two states. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match topFrame st1, topFrame st2 with
    | some sf1, some sf2 =>
      highPCReturn lab st1 st2 && sameObservableFrame lab sf1 sf2 &&
        returnedValuesDiffer sf1 st1 st2
    | _, _ => false


end IFC.Claims.OpBRet_4
