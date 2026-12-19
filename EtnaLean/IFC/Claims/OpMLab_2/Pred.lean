import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpMLab_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpMLab_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpMLab_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpMLab_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpMLab_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpMLab_2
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

/-- The operands of an `MLab r1 r2` are present in the state: register `r1` holds a pointer to
an existing frame, and `r2` is a register index of the state (so the machine does not get stuck
on them). -/
def mlabOperandsPresent (st : SState) (r1 r2 : regId) : Bool :=
  (match registerContent (st_regs st) r1 with
   | some (.Atm (.Vptr p) _) => (mlab (st_mem st) p).isSome
   | _ => false) &&
  (0 ≤ r2 && r2 < ((st_regs st).length : Int))

/-- Both states are about to execute the same `MLab r1 r2`, with its operands present in both. -/
def bothAtMLab (st1 st2 : SState) : Bool :=
  match SState_instr_lookup st1, SState_instr_lookup st2 with
  | some (.MLab r1 r2), some (.MLab r1' r2') =>
    r1 == r1' && r2 == r2' && mlabOperandsPresent st1 r1 r2 && mlabOperandsPresent st2 r1 r2
  | _, _ => false

/-- The register files differ observably at `lab`: different lengths, or some register other
than `skip` holds atoms that `indist_atom lab` tells apart. -/
def regsDifferOutside (lab : Label) (skip : Int) : Int → regSet → regSet → Bool
  | _, [], [] => false
  | i, a1 :: rs1, a2 :: rs2 =>
    (i != skip && !indist_atom lab a1 a2) || regsDifferOutside lab skip (i + 1) rs1 rs2
  | _, _, _ => true

/-- The parts of a state that become observable once the PC is low, other than the `MLab`'s
destination register `r2`, tell `st1` and `st2` apart at `lab`: different PC addresses,
distinguishable stacks, or a distinguishable register other than `r2`. -/
def lowViewDiffers (lab : Label) (st1 st2 : SState) : Bool :=
  match SState_instr_lookup st1 with
  | some (.MLab _ r2) =>
    let ⟨j1, _⟩ := st_pc st1
    let ⟨j2, _⟩ := st_pc st2
    j1 != j2 || !indist_stack lab (st_stack st1) (st_stack st2) ||
      regsDifferOutside lab r2 0 (st_regs st1) (st_regs st2)
  | _ => false

/-- b(x): `st1`'s PC is not observable at `lab`, both states execute the same enabled
`MLab r1 r2`, and the two states differ (at `lab`) in a part that is only hidden by the high PC:
the PC address, the stack, or a register other than `r2`. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    !isLow (pc_lab (st_pc st1)) lab && bothAtMLab st1 st2 && lowViewDiffers lab st1 st2


end IFC.Claims.OpMLab_2
