import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBCall_5
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBCall_5: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBCall_5/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBCall_5.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBCall_5
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBCall_5
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/

/-- The state's current instruction is `BCall ra rl _`, register `ra` holds an integer
(the call target) whose label is observable at `obs`, and register `rl` holds a label value.
Returns the target and its label. -/
def lowTargetBCall (obs : Label) (st : SState) : Option (Int × Label) :=
  match SState_instr_lookup st with
  | some (.BCall ra rl _) =>
    match registerContent (st_regs st) ra, registerContent (st_regs st) rl with
    | some (.Atm (.Vint addr) la), some (.Atm (.Vlab _) _) =>
      if isLow la obs then some (addr, la) else none
    | _, _ => none
  | _ => none

/-- The two states differ in something an observer could see once their PCs become
observable: the call targets (address or label), the registers, or the whole stacks. -/
def visibleDifference (obs : Label) (st1 st2 : SState) (t1 t2 : Int × Label) : Bool :=
  t1 != t2 ||
  !indist_list indist_atom obs (st_regs st1) (st_regs st2) ||
  !indist_stack obs (st_stack st1) (st_stack st2)

/-- b(x): the first state's PC is not observable, both states are at a `BCall` whose target
register has an observable label (so the call lowers the PC to that label, ignoring the PC
label), and the states differ in their targets, registers, or stacks. -/
def member (x : Input) : Bool :=
  match x with
  | .Var obs st1 st2 =>
    !is_low_SState st1 obs &&
    match lowTargetBCall obs st1, lowTargetBCall obs st2 with
    | some t1, some t2 => visibleDifference obs st1 st2 t1 t2
    | _, _ => false


end IFC.Claims.OpBCall_5
