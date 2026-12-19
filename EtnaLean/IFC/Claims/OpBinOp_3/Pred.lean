import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBinOp_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBinOp_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBinOp_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBinOp_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBinOp_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBinOp_3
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

/-- The operator `o` tells the first operands `a1` (first state) and `a2` (second state) apart
when both are combined with the same second operand `b`: both applications are defined and
their results differ. Stated per operator over the operand values (the lattice for labels). -/
def operatorSeparatesFirstOperand (o : BinOpT) (a1 a2 b : Value) : Bool :=
  match o, a1, a2, b with
  | .BAdd, .Vint x1, .Vint x2, .Vint _ => x1 != x2
  | .BMult, .Vint x1, .Vint x2, .Vint y => y != 0 && x1 != x2
  | .BFlowsTo, .Vlab l1, .Vlab l2, .Vlab m => flows l1 m != flows l2 m
  | .BJoin, .Vlab l1, .Vlab l2, .Vlab m => join l1 m != join l2 m
  | .BEq, v1, v2, w => (v1 == w) != (v2 == w)
  | _, _, _, _ => false

/-- The register index `r` names an existing register of `regs` (non-negative and in range). -/
def registerExists (regs : List Atom) (r : Int) : Bool :=
  0 ≤ r && r < regs.length

/-- The first state's PC is observable at `lab`, its current instruction is `BinOp o r1 r2 r3`
with an existing destination `r3`, the first operand `r1` is secret at `lab` and the second
operand `r2` public at `lab` (in both states, which agree on labels), and the operator separates
the two states' first operands (combined with the shared public second operand). -/
def secretFirstOperandLeaks (lab : Label) (st1 st2 : SState) : Bool :=
  isLow (pc_lab (st_pc st1)) lab &&
  match SState_instr_lookup st1 with
  | some (.BinOp o r1 r2 r3) =>
    match registerContent (st_regs st1) r1, registerContent (st_regs st1) r2,
          registerContent (st_regs st2) r1, registerContent (st_regs st2) r2 with
    | some (.Atm a1 l1), some (.Atm b1 l2), some (.Atm a2 _), some (.Atm _ _) =>
      isHigh l1 lab && isLow l2 lab && registerExists (st_regs st1) r3 &&
        operatorSeparatesFirstOperand o a1 a2 b1
    | _, _, _, _ => false
  | _ => false

/-- b(x): a binary operation at an observable PC whose secret first operand, combined with a
public second operand, yields different results in the two states. -/
def member : Input → Bool
  | .Var lab st1 st2 => secretFirstOperandLeaks lab st1 st2


end IFC.Claims.OpBinOp_3
