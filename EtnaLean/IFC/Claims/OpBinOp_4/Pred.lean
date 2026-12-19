import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBinOp_4
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBinOp_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBinOp_4/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBinOp_4.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBinOp_4
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBinOp_4
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/

/-- The instruction index of a PC. -/
def pcIndex : Ptr_atom → Int
  | .PAtm i _ => i

/-- The operand values have the type operator `o` is defined on: integers for `BAdd`/`BMult`,
labels for `BJoin`/`BFlowsTo`, anything for `BEq`. -/
def operandsFit : BinOpT → Value → Value → Bool
  | .BAdd, .Vint _, .Vint _ => true
  | .BMult, .Vint _, .Vint _ => true
  | .BJoin, .Vlab _, .Vlab _ => true
  | .BFlowsTo, .Vlab _, .Vlab _ => true
  | .BEq, _, _ => true
  | _, _, _ => false

/-- In the register set `regs`, the operand registers `r1`, `r2` exist and fit `o`, and the
destination `r3` is an index of `regs`. -/
def binOpEnabled (o : BinOpT) (r1 r2 r3 : regId) (regs : regSet) : Bool :=
  match registerContent regs r1, registerContent regs r2 with
  | some (.Atm v1 _), some (.Atm v2 _) =>
    operandsFit o v1 v2 && decide (0 ≤ r3) && decide (r3 < (regs.length : Int))
  | _, _ => false

/-- The register lists (indexed from `n`) have different lengths, or some register at an index
other than `skip` is distinguishable at `lab`. -/
def regsDifferOutside (lab : Label) (skip : Int) : Nat → regSet → regSet → Bool
  | _, [], [] => false
  | n, a1 :: rs1, a2 :: rs2 =>
    (decide ((n : Int) ≠ skip) && !indist_atom lab a1 a2) ||
      regsDifferOutside lab skip (n + 1) rs1 rs2
  | _, _, _ => true

/-- The states differ observably (at `lab`) in a part that a `BinOp` writing `r3` keeps: the PC
index, the stack compared in full, or a register other than `r3`. -/
def differOutsideDest (lab : Label) (r3 : regId) (st1 st2 : SState) : Bool :=
  pcIndex (st_pc st1) != pcIndex (st_pc st2) ||
    !indist_stack lab (st_stack st1) (st_stack st2) ||
    regsDifferOutside lab r3 0 (st_regs st1) (st_regs st2)

/-- b(x): both states are at the same `BinOp o r1 r2 r3`, enabled in both (operands fit `o`,
destination in range), from a PC that `lab` cannot observe, and the states differ observably
outside the destination register (PC index, full stack, other registers). -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match SState_instr_lookup st1 with
    | some (.BinOp o r1 r2 r3) =>
      SState_instr_lookup st2 == some (.BinOp o r1 r2 r3) &&
        !is_low_SState st1 lab &&
        binOpEnabled o r1 r2 r3 (st_regs st1) &&
        binOpEnabled o r1 r2 r3 (st_regs st2) &&
        differOutsideDest lab r3 st1 st2
    | _ => false


end IFC.Claims.OpBinOp_4
