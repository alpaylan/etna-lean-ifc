import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBinOp_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBinOp_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBinOp_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBinOp_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBinOp_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBinOp_2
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

/-- The two labels `x`, `y` lie on different sides of `l` for a join with `l`: `l` is `L` and
they differ, or `l` is `M1`/`M2` and exactly one of them flows to `l` (`l = H` absorbs all). -/
def joinSeparates (l x y : Label) : Bool :=
  match l with
  | .L => x != y
  | .M1 | .M2 => flows x l != flows y l
  | .H => false

/-- The second operands `a` (first state) and `b` (second state) are of the type the operator `o`
needs with the first operand `v1`, and they differ in a way `o` does not absorb: `BAdd` on
integers with `a ≠ b`; `BMult` on integers with `v1 ≠ 0` and `a ≠ b`; `BEq` with exactly one of
`a`, `b` equal to `v1`; `BFlowsTo` on labels with exactly one of `a`, `b` above `v1`; `BJoin` on
labels separated by `v1` (`joinSeparates`). -/
def operandsDiffer : BinOpT → Value → Value → Value → Bool
  | .BAdd, .Vint _, .Vint x, .Vint y => x != y
  | .BMult, .Vint z, .Vint x, .Vint y => z != 0 && x != y
  | .BEq, v1, a, b => (v1 == a) != (v1 == b)
  | .BFlowsTo, .Vlab l, .Vlab x, .Vlab y => flows l x != flows l y
  | .BJoin, .Vlab l, .Vlab x, .Vlab y => joinSeparates l x y
  | _, _, _, _ => false

/-- The first state's PC is observable at `lab` and its instruction is `BinOp o r1 r2 r3` with
`r3` an existing register, `r1` holding an observable atom and `r2` an unobservable one, whose
values in the two states differ in a way `o` does not absorb (`operandsDiffer`). -/
def lowPcBinOpHighSecondOperand (lab : Label) (st1 st2 : SState) : Bool :=
  isLow (pc_lab (st_pc st1)) lab &&
  match SState_instr_lookup st1 with
  | some (.BinOp o r1 r2 r3) =>
    (registerContent (st_regs st1) r3).isSome &&
    match registerContent (st_regs st1) r1, registerContent (st_regs st1) r2,
        registerContent (st_regs st2) r2 with
    | some (.Atm v1 l1), some (.Atm a l2), some (.Atm b _) =>
      isLow l1 lab && isHigh l2 lab && operandsDiffer o v1 a b
    | _, _, _ => false
  | _ => false

/-- b(x): a `BinOp` at an observable PC whose first operand is observable and whose second,
unobservable, operand differs between the states so that the results differ. -/
def member : Input → Bool
  | .Var lab st1 st2 => lowPcBinOpHighSecondOperand lab st1 st2


end IFC.Claims.OpBinOp_2
