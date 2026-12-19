import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpAlloc_4
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpAlloc_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpAlloc_4/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpAlloc_4.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpAlloc_4
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpAlloc_4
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

open Instr Value Atom Ptr_atom

/-- The operand labels `(K, K')` of `Alloc r1 r2 r3` in `st`, when its operands fit: `r1` holds a
non-negative integer (label `K`), `r2` a label value (label `K'`), and `r3` is an existing
register. `none` otherwise. -/
def allocOperandLabels (st : SState) (r1 r2 r3 : regId) : Option (Label × Label) :=
  match registerContent (st_regs st) r1, registerContent (st_regs st) r2,
      registerContent (st_regs st) r3 with
  | some (Atm (Vint i) k), some (Atm (Vlab _) k'), some _ => if 0 ≤ i then some (k, k') else none
  | _, _, _ => none

/-- The PC label of `st` does not flow to the join of the operand labels `k` and `k'`. -/
def pcAboveOperands (st : SState) (k k' : Label) : Bool :=
  !flows (pc_lab (st_pc st)) (join k k')

/-- Two register files differ observably at `lab` outside register `r3` (index `n` is the
position of the head): different lengths, or some register other than `r3` whose atoms are not
`indist_atom` at `lab`. -/
def regsDifferOutside (lab : Label) (r3 : regId) : Int → regSet → regSet → Bool
  | _, [], [] => false
  | n, a1 :: rs1, a2 :: rs2 =>
    (n != r3 && !indist_atom lab a1 a2) || regsDifferOutside lab r3 (n + 1) rs1 rs2
  | _, _, _ => true

/-- The PC of `st1` is not observable at `lab`, and the two states differ in what an observable
PC would expose: the PC index, the whole stack (not just above its first observable frame), or a
register other than `r3`. -/
def highPcHidesDifference (lab : Label) (st1 st2 : SState) (r3 : regId) : Bool :=
  let ⟨j1, l1⟩ := st_pc st1
  let ⟨j2, _⟩ := st_pc st2
  isHigh l1 lab &&
    (j1 != j2 || !indist_stack lab (st_stack st1) (st_stack st2) ||
      regsDifferOutside lab r3 0 (st_regs st1) (st_regs st2))

/-- b(x): both states are at the same `Alloc r1 r2 r3`, its operands fit in both, and either
some state's PC label is not below the join of its operand labels, or the PC is not observable
and the states differ in the PC index, the stack, or a register other than `r3`. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match SState_instr_lookup st1, SState_instr_lookup st2 with
    | some (Alloc r1 r2 r3), some i2 =>
      i2 == Alloc r1 r2 r3 &&
        match allocOperandLabels st1 r1 r2 r3, allocOperandLabels st2 r1 r2 r3 with
        | some (k1, k1'), some (k2, k2') =>
          pcAboveOperands st1 k1 k1' || pcAboveOperands st2 k2 k2' ||
            highPcHidesDifference lab st1 st2 r3
        | _, _ => false
    | _, _ => false


end IFC.Claims.OpAlloc_4
