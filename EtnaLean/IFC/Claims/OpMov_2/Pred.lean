import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpMov_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpMov_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpMov_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpMov_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpMov_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpMov_2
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

/-- The instruction at the state's PC is `Mov r1 r2` and both registers exist (the move is not
stuck on a missing register). -/
def movAt (st : SState) (r1 r2 : regId) : Bool :=
  SState_instr_lookup st == some (.Mov r1 r2) &&
    (registerContent (st_regs st) r1).isSome && (registerContent (st_regs st) r2).isSome

/-- Register `k` exists in both register sets and the observer at `lab` can tell the two
atoms apart. -/
def regDiffersAt (lab : Label) (rs1 rs2 : regSet) (k : Int) : Bool :=
  match registerContent rs1 k, registerContent rs2 k with
  | some a1, some a2 => !indist_atom lab a1 a2
  | _, _ => false

/-- The register sets have different lengths, or the observer can tell them apart at the source
register `r1` or at some register other than the destination `r2`. -/
def regsDifferKeptByMov (lab : Label) (rs1 rs2 : regSet) (r1 r2 : regId) : Bool :=
  rs1.length != rs2.length || regDiffersAt lab rs1 rs2 r1 ||
    (List.range rs1.length).any fun k => (k : Int) != r2 && regDiffersAt lab rs1 rs2 k

/-- What a high-PC state may hide but a low-PC state must not: the PC addresses differ, the
whole stacks are distinguishable, or the registers kept by `Mov r1 r2` are distinguishable. -/
def hiddenPartsDiffer (lab : Label) (st1 st2 : SState) (r1 r2 : regId) : Bool :=
  (st_pc st1).1 != (st_pc st2).1 ||
    !indist_stack lab (st_stack st1) (st_stack st2) ||
    regsDifferKeptByMov lab (st_regs st1) (st_regs st2) r1 r2

/-- b(x): both states execute the same `Mov r1 r2` from a PC the observer cannot see, and the two
states differ in a part that is hidden only while the PC is high (PC address, stack, or a
register the move does not overwrite). -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match SState_instr_lookup st1 with
    | some (.Mov r1 r2) =>
      !is_low_SState st1 lab && movAt st1 r1 r2 && movAt st2 r1 r2 &&
        hiddenPartsDiffer lab st1 st2 r1 r2
    | _ => false


end IFC.Claims.OpMov_2
