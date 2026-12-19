import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpMSize_4
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpMSize_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpMSize_4/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpMSize_4.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpMSize_4
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpMSize_4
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

/-- The address part of a PC. -/
def pcAddr (pc : Ptr_atom) : Int :=
  match pc with
  | .PAtm i _ => i

/-- The state's current instruction is `MSize r1 r2`, register `r1` holds a pointer into an
existing frame with a pointer label observable at `lab`, and register `r2` exists. Returns that
pointer label. -/
def msizeLowPtrLabel (lab : Label) (st : SState) : Option Label :=
  match SState_instr_lookup st with
  | some (.MSize r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) k), some _ =>
      match Memory.get_memframe (st_mem st) p.1 with
      | some _ => if isLow k lab then some k else none
      | none => none
    | _, _ => none
  | _ => none

/-- The state's current instruction writes register `r` when it is `MSize _ r`. -/
def msizeDest (st : SState) : Option Int :=
  match SState_instr_lookup st with
  | some (.MSize _ r2) => some r2
  | _ => none

/-- The register lists have different lengths, or differ observably at `lab` at some index
other than `skip` (counting from `i`). -/
def regsDifferExcept (lab : Label) (skip : Int) : Int → regSet → regSet → Bool
  | _, [], [] => false
  | i, a1 :: rs1, a2 :: rs2 =>
    (i != skip && !indist_atom lab a1 a2) || regsDifferExcept lab skip (i + 1) rs1 rs2
  | _, _, _ => true

/-- The two states are told apart at `lab` once both PCs are observable, by something an
`MSize` writing register `r` leaves alone: the PC addresses, the given pointer labels, the
stacks, or a register other than `r`. -/
def observablyApart (lab : Label) (r : Int) (k1 k2 : Label) (st1 st2 : SState) : Bool :=
  pcAddr (st_pc st1) != pcAddr (st_pc st2) || k1 != k2 ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  regsDifferExcept lab r 0 (st_regs st1) (st_regs st2)

/-- b(x): `st1`'s PC is not observable, both states execute an `MSize` through a pointer whose
label is observable, and the states differ observably in their PC address, those pointer
labels, the stack, or a register the `MSize` does not overwrite. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    !isLow (pc_lab (st_pc st1)) lab &&
    match msizeLowPtrLabel lab st1, msizeLowPtrLabel lab st2, msizeDest st1 with
    | some k1, some k2, some r => observablyApart lab r k1 k2 st1 st2
    | _, _, _ => false


end IFC.Claims.OpMSize_4
