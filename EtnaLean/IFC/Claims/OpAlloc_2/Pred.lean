import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpAlloc_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpAlloc_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpAlloc_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpAlloc_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpAlloc_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpAlloc_2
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

/-- The instruction at the PC of `st` is `Alloc r1 r2 r3` with fitting operands: `r1` holds a
non-negative integer (the size), `r2` holds a label (the new frame's label), and `r3` names an
existing register. Gives the labels `(K, K')` of the atoms in `r1` and `r2`. -/
def allocOperandLabels (st : SState) : Option (Label × Label) :=
  match SState_instr_lookup st with
  | some (.Alloc r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2,
        registerContent (st_regs st) r3 with
    | some (.Atm (.Vint i) k), some (.Atm (.Vlab _) k'), some _ =>
      if 0 ≤ i then some (k, k') else none
    | _, _, _ => none
  | _ => none

/-- The label `k'` of the label operand does not flow to the join of the size operand's label
`k` and the PC label `lpc`. -/
def labelOperandAboveSizeAndPc (k k' lpc : Label) : Bool :=
  !flows k' (join k lpc)

/-- b(x): `st1` is at an `Alloc` with fitting operands whose label operand's label `K'` does
not flow to `K ⊔ LPC` (`K` the size operand's label, `LPC` the PC label); and, when `st1`'s PC
is observable, `st2` is at an `Alloc` with fitting operands too. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match allocOperandLabels st1 with
    | some (k, k') =>
      labelOperandAboveSizeAndPc k k' (pc_lab (st_pc st1)) &&
        (!is_low_SState st1 lab || (allocOperandLabels st2).isSome)
    | none => false


end IFC.Claims.OpAlloc_2
