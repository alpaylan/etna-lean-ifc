import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBNZ_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBNZ_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBNZ_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBNZ_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBNZ_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBNZ_1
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

/-- The state's current instruction is `BNZ n r` and register `r` holds an integer `m` with
label `K`: `some (n, m, K)`, else `none` (the step is not a conditional branch on an integer). -/
def bnzOnInt (st : SState) : Option (Int × Int × Label) :=
  match SState_instr_lookup st with
  | some (.BNZ n r) =>
    match registerContent (st_regs st) r with
    | some (.Atm (.Vint m) k) => some (n, m, k)
    | _ => none
  | _ => none

/-- Two branch conditions disagree on whether they are zero (so they select different
branches). -/
def zeroTestsDiffer (m1 m2 : Int) : Bool := (m1 == 0) != (m2 == 0)

/-- The two states differ, at the observer label, in what a low PC would expose: their registers
or their full (uncropped) stacks are distinguishable. -/
def regsOrStackDistinguishable (lab : Label) (st1 st2 : SState) : Bool :=
  !indist_list indist_atom lab (st_regs st1) (st_regs st2) ||
  !indist_stack lab (st_stack st1) (st_stack st2)

/-- b(x): both states are at a `BNZ` on an integer register, and either
- the PC is observable, the condition's label is not, the two conditions select different
  branches, and the branches are different addresses (offset `n ≠ 1`); or
- the PC is not observable, and the two states' registers or stacks are distinguishable at the
  observer label (they would become visible once the PC is observable). -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match bnzOnInt st1, bnzOnInt st2 with
    | some (n, m1, k), some (_, m2, _) =>
      if is_low_SState st1 lab then
        isHigh k lab && n != 1 && zeroTestsDiffer m1 m2
      else
        regsOrStackDistinguishable lab st1 st2
    | _, _ => false


end IFC.Claims.OpBNZ_1
