import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpJump_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpJump_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpJump_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpJump_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpJump_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpJump_1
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

/-- The integer jump target of the state: its current instruction is `Jump r` and register `r`
holds an integer (`some a`); `none` otherwise. -/
def jumpTarget (st : SState) : Option Int :=
  match SState_instr_lookup st with
  | some (.Jump r) =>
    match registerContent (st_regs st) r with
    | some (.Atm (.Vint a) _) => some a
    | _ => none
  | _ => none

/-- The parts of the two states that the observer sees only when the PC is observable (the
registers and the full stack) are distinguishable at `lab`. -/
def pcGuardedPartsDiffer (lab : Label) (st1 st2 : SState) : Bool :=
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  !indist_list indist_atom lab (st_regs st1) (st_regs st2)

/-- b(x): both states are at a `Jump` through an integer register, and either the two jump
targets differ, or the registers or stacks of the two states are distinguishable at `lab`. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match jumpTarget st1, jumpTarget st2 with
    | some a1, some a2 => a1 != a2 || pcGuardedPartsDiffer lab st1 st2
    | _, _ => false


end IFC.Claims.OpJump_1
