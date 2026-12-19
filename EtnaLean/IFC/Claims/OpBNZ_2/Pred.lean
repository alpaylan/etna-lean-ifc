import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBNZ_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBNZ_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBNZ_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBNZ_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBNZ_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBNZ_2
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

/-- The label of the integer condition register of the state's current instruction, when that
instruction is `BNZ n r` and register `r` holds an integer; `none` otherwise. -/
def bnzCondLabel (st : SState) : Option Label :=
  match SState_instr_lookup st with
  | some (.BNZ _ r) =>
    match registerContent (st_regs st) r with
    | some (.Atm (.Vint _) k) => some k
    | _ => none
  | _ => none

/-- Both states are at a `BNZ` whose integer condition register is labelled observably at
`lab` (labels `k1`, `k2`). -/
def lowBnzConds (lab : Label) (st1 st2 : SState) : Option (Label × Label) :=
  match bnzCondLabel st1, bnzCondLabel st2 with
  | some k1, some k2 => if isLow k1 lab && isLow k2 lab then some (k1, k2) else none
  | _, _ => none

/-- Something the observer at `lab` cannot see while the PC is high, but could see with a low
PC, differs between the states: the registers, the stack, or the two condition labels. -/
def hiddenPartsDiffer (lab : Label) (st1 st2 : SState) (k1 k2 : Label) : Bool :=
  !indist_list indist_atom lab (st_regs st1) (st_regs st2) ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  k1 != k2

/-- b: the first state's PC is not observable, both states branch (`BNZ`) on an observable
integer register, and their registers, stacks or condition labels differ observably. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    !is_low_SState st1 lab &&
    match lowBnzConds lab st1 st2 with
    | some (k1, k2) => hiddenPartsDiffer lab st1 st2 k1 k2
    | none => false


end IFC.Claims.OpBNZ_2
