import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpLoad_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpLoad_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpLoad_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpLoad_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpLoad_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpLoad_2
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

/-- The operands of an enabled `Load r1 r2` at the state's PC: the instruction at the PC is
`Load r1 r2`, register `r1` holds a pointer `p` with label `K`, the cell `p` exists (`load`) in a
frame with label `C` (`mlab`), and `r2` is an existing register. Returns `(K, C, cell, r2)`. -/
def loadOperands (st : SState) : Option (Label × Label × Atom × Int) :=
  match SState_instr_lookup st with
  | some (.Load r1 r2) =>
    match registerContent (st_regs st) r1 with
    | some (.Atm (.Vptr p) k) =>
      match load (st_mem st) p, mlab (st_mem st) p, registerContent (st_regs st) r2 with
      | some a, some c, some _ => some (k, c, a, r2)
      | _, _, _ => none
    | _ => none
  | _ => none

/-- Some register at an index other than `r2` (counting from `i`) holds atoms that the observer
`lab` can tell apart in the two register files. -/
def regsDifferOutside (lab : Label) (r2 : Int) : Int → List Atom → List Atom → Bool
  | i, a1 :: rs1, a2 :: rs2 =>
    (i != r2 && !indist_atom lab a1 a2) || regsDifferOutside lab r2 (i + 1) rs1 rs2
  | _, _, _ => false

/-- Observable PC: the pointer label `K` or the frame label `C` is secret at `lab`, and the two
cells read are distinguishable at `lab`. -/
def secretCellRead (lab k c : Label) (a1 a2 : Atom) : Bool :=
  (!isLow k lab || !isLow c lab) && !indist_atom lab a1 a2

/-- Secret PC: the two states differ observably outside the loaded register: at different code
addresses, or in a register other than `r2`, or in the cells they read. -/
def secretStatesDiffer (lab : Label) (st1 st2 : SState) (r2 : Int) (a1 a2 : Atom) : Bool :=
  let ⟨j1, _⟩ := st_pc st1
  let ⟨j2, _⟩ := st_pc st2
  j1 != j2 || regsDifferOutside lab r2 0 (st_regs st1) (st_regs st2) || !indist_atom lab a1 a2

/-- b(x): both states execute an enabled `Load`, and either the PC is observable and a secret
pointer or secret frame yields distinguishable cells, or the PC is secret and the two states
differ observably outside the loaded register. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match loadOperands st1, loadOperands st2 with
    | some (k, c, a1, r2), some (_, _, a2, _) =>
      if is_low_SState st1 lab then secretCellRead lab k c a1 a2
      else secretStatesDiffer lab st1 st2 r2 a1 a2
    | _, _ => false


end IFC.Claims.OpLoad_2
