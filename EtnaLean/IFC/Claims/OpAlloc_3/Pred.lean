import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpAlloc_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpAlloc_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpAlloc_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpAlloc_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpAlloc_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpAlloc_3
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

/-- The labels `(K, K')` of the size register `r1` and the label register `r2` when the current
instruction of `st` is `Alloc r1 r2 r3` with well-typed operands: `r1` holds a non-negative
integer, `r2` holds a label, and `r3` is an existing register. -/
def allocOperandLabels (st : SState) : Option (Label × Label) :=
  match SState_instr_lookup st with
  | some (.Alloc r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2,
        registerContent (st_regs st) r3 with
    | some (.Atm (.Vint i) k), some (.Atm (.Vlab _) k'), some _ =>
      if 0 ≤ i then some (k, k') else none
    | _, _, _ => none
  | _ => none

/-- The size label `K` of an `Alloc` does not flow to the join of the PC label and the label `K'`
of the label register: every observer that can see the PC and `K'` cannot see `K`. -/
def sizeLabelHidden (pc k k' : Label) : Bool :=
  !flows k (join pc k')

/-- b(x): `st1` is about to run a well-typed `Alloc` whose size label is not below the PC label
joined with the label register's label; when `st1`'s PC is observable, `st2`'s `Alloc` is
well typed too. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match allocOperandLabels st1 with
    | some (k, k') =>
      let pc := pc_lab (st_pc st1)
      sizeLabelHidden pc k k' &&
        (!isLow pc lab || (allocOperandLabels st2).isSome)
    | none => false


end IFC.Claims.OpAlloc_3
