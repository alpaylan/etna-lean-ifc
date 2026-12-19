import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpAlloc_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpAlloc_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpAlloc_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpAlloc_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpAlloc_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpAlloc_1
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/

open Value Atom Instr

/-- The register `r1` of `regs` holds a non-negative integer (a usable allocation size). -/
def holdsSize (regs : regSet) (r1 : regId) : Bool :=
  match registerContent regs r1 with
  | some (Atm (Vint i) _) => decide (0 ≤ i)
  | _ => false

/-- The register `r2` of `regs` holds a label value (a usable frame label). -/
def holdsLabel (regs : regSet) (r2 : regId) : Bool :=
  match registerContent regs r2 with
  | some (Atm (Vlab _) _) => true
  | _ => false

/-- `r3` is an existing register of `regs`. -/
def isRegister (regs : regSet) (r3 : regId) : Bool :=
  (registerContent regs r3).isSome

/-- The label of the atom in register `r` of `regs` (`bot` when there is none). -/
def regLabel (regs : regSet) (r : regId) : Label :=
  match registerContent regs r with
  | some a => atom_lab a
  | none => bot

/-- `st` is at an `Alloc r1 r2 r3` whose operands are usable: `r1` holds a non-negative size,
`r2` a label, and `r3` exists. -/
def allocReady (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (Alloc r1 r2 r3) =>
    holdsSize (st_regs st) r1 && holdsLabel (st_regs st) r2 && isRegister (st_regs st) r3
  | _ => false

/-- At the `Alloc r1 r2 r3` of `st`, the join of the labels of the size register `r1` and of the
label register `r2` does not flow to the PC label. -/
def allocOperandsAbovePc (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (Alloc r1 r2 _) =>
    !flows (join (regLabel (st_regs st) r1) (regLabel (st_regs st) r2)) (pc_lab (st_pc st))
  | _ => false

/-- b(x): `st1` is at a usable `Alloc` whose size or label operand is more secret than the PC,
and either `st1`'s PC is not observable or `st2`'s `Alloc` is usable too. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    allocReady st1 && allocOperandsAbovePc st1 &&
      (!is_low_SState st1 lab || allocReady st2)


end IFC.Claims.OpAlloc_1
