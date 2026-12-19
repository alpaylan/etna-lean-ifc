import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBinOp_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBinOp_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBinOp_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBinOp_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBinOp_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBinOp_1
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

/-- The value held in register `r` of `st`, if the register exists. -/
def regValue (st : SState) (r : regId) : Option Value :=
  match registerContent (st_regs st) r with
  | some (.Atm v _) => some v
  | none => none

/-- Register `r` of `st` exists and its label is not observable at `lab`. -/
def regHidden (lab : Label) (st : SState) (r : regId) : Bool :=
  match registerContent (st_regs st) r with
  | some a => isHigh (atom_lab a) lab
  | none => false

/-- Register `r` of `st` exists (so it can be written). -/
def regExists (st : SState) (r : regId) : Bool :=
  (registerContent (st_regs st) r).isSome

/-- Integer operands `a, b` (first state) and `a', b'` (second state), where `same` says the two
operand registers are the same one: exactly one operand varies between the states, and the
addition is injective in it (a single register used twice varies, or one operand varies while the
other stays equal). -/
def addSeparates (same : Bool) (a a' b b' : Int) : Bool :=
  if same then a != a'
  else (a != a' && b == b') || (a == a' && b != b')

/-- As `addSeparates`, for multiplication: one register used twice whose values differ in
absolute value, or one operand varies while the other stays equal and nonzero. -/
def multSeparates (same : Bool) (a a' b b' : Int) : Bool :=
  if same then a.natAbs != a'.natAbs
  else (a != a' && b == b' && b != 0) || (a == a' && b != b' && a != 0)

/-- Operand values `v, w` (first state) and `v', w'` (second state) of an equality test, in two
different registers: one operand stays equal and the other varies, and the varying operand equals
the fixed one in exactly one of the two states. -/
def eqSeparates (same : Bool) (v v' w w' : Value) : Bool :=
  !same &&
    ((w == w' && v != v' && (v == w || v' == w)) ||
     (v == v' && w != w' && (w == v || w' == v)))

/-- Label operands `l, m` (first state) and `l', m'` (second state) of a join, in two different
registers: one operand is the label `L` in both states (so the join is the other operand) and the
other operand varies. -/
def joinSeparates (same : Bool) (l l' m m' : Label) : Bool :=
  !same &&
    ((m == .L && m' == .L && l != l') || (l == .L && l' == .L && m != m'))

/-- The operands of `BinOp o r1 r2 _` in the two states have the types `o` needs, and they vary
between the states in a way that the operation cannot hide (`addSeparates`, `multSeparates`,
`joinSeparates`, `eqSeparates`). -/
def operandsSeparate (o : BinOpT) (same : Bool) :
    Option Value → Option Value → Option Value → Option Value → Bool :=
  fun v v' w w' =>
    match o, v, v', w, w' with
    | .BAdd, some (.Vint a), some (.Vint a'), some (.Vint b), some (.Vint b') =>
      addSeparates same a a' b b'
    | .BMult, some (.Vint a), some (.Vint a'), some (.Vint b), some (.Vint b') =>
      multSeparates same a a' b b'
    | .BJoin, some (.Vlab l), some (.Vlab l'), some (.Vlab m), some (.Vlab m') =>
      joinSeparates same l l' m m'
    | .BEq, some v, some v', some w, some w' => eqSeparates same v v' w w'
    | _, _, _, _, _ => false

/-- b(x): the first state's PC is observable at `lab` and points to `BinOp o r1 r2 r3` with an
existing target register `r3`; an operand register whose label is not observable at `lab` holds
different values in the two states, and the operation (given the other operand) is injective on
that difference (`operandsSeparate`). The result, labelled `L` by the table whatever the operand
labels, then differs observably between the two steps. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match SState_instr_lookup st1 with
    | some (.BinOp o r1 r2 r3) =>
      is_low_SState st1 lab && regExists st1 r3 &&
        (regHidden lab st1 r1 || regHidden lab st1 r2) &&
        operandsSeparate o (r1 == r2) (regValue st1 r1) (regValue st2 r1)
          (regValue st1 r2) (regValue st2 r2)
    | _ => false


end IFC.Claims.OpBinOp_1
