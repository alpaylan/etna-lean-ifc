import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBCall_4
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBCall_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBCall_4/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBCall_4.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBCall_4
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBCall_4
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

/-- The call target of the state's next instruction, when that instruction is a `BCall r1 r2 r3`
whose operands are well typed: `r1` holds an integer `a` (returned as `some a`) and `r2` holds a
label. `none` otherwise (not a `BCall`, or a `BCall` on ill-typed operands). -/
def bcallTarget (st : SState) : Option Int :=
  match SState_instr_lookup st with
  | some (.BCall r1 r2 _) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vint a) _), some (.Atm (.Vlab _) _) => some a
    | _, _ => none
  | _ => none

/-- The observer at `lab` can tell the two states' registers or their stacks apart (the full
stacks, not only the parts above the first observable return address). -/
def regsOrStackDistinguishable (lab : Label) (st1 st2 : SState) : Bool :=
  !indist_list indist_atom lab (st_regs st1) (st_regs st2) ||
  !indist_stack lab (st_stack st1) (st_stack st2)

/-- b(x): both states are about to execute a well-typed `BCall`, and the two states differ, in a
way the observer can see, in the call target (the integer in `r1`), the registers, or the stack. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match bcallTarget st1, bcallTarget st2 with
    | some a1, some a2 => a1 != a2 || regsOrStackDistinguishable lab st1 st2
    | _, _ => false


end IFC.Claims.OpBCall_4
