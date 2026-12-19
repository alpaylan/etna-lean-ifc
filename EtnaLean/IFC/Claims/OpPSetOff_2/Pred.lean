import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpPSetOff_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpPSetOff_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpPSetOff_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpPSetOff_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpPSetOff_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpPSetOff_2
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

/-- Register `r` of `rs` holds a pointer whose label is observable at `lab`. -/
def lowPointerReg (lab : Label) (rs : regSet) (r : regId) : Bool :=
  match registerContent rs r with
  | some (.Atm (.Vptr _) k) => flows k lab
  | _ => false

/-- Register `r` of `rs` holds an integer; its value. -/
def intReg (rs : regSet) (r : regId) : Option Int :=
  match registerContent rs r with
  | some (.Atm (.Vint n) _) => some n
  | _ => none

/-- Register `r` exists in `rs`. -/
def regExists (rs : regSet) (r : regId) : Bool := (registerContent rs r).isSome

/-- Both states' PCs are observable at `lab`, both execute `PSetOff r1 r2 r3`, `r1` holds a
pointer with an observable label in both, `r2` holds integers that differ between the states,
and `r3` is a register of both. -/
def psetoffSecretOffset (lab : Label) (st1 st2 : SState) : Bool :=
  match SState_instr_lookup st1, SState_instr_lookup st2 with
  | some (.PSetOff r1 r2 r3), some (.PSetOff r1' r2' r3') =>
    r1 == r1' && r2 == r2' && r3 == r3' &&
    is_low_SState st1 lab && is_low_SState st2 lab &&
    lowPointerReg lab (st_regs st1) r1 && lowPointerReg lab (st_regs st2) r1 &&
    regExists (st_regs st1) r3 && regExists (st_regs st2) r3 &&
    (match intReg (st_regs st1) r2, intReg (st_regs st2) r2 with
     | some n1, some n2 => n1 != n2
     | _, _ => false)
  | _, _ => false

/-- b(x): a `PSetOff` at an observable PC through an observable pointer, whose new offset comes
from integer registers that differ between the two states. -/
def member : Input → Bool
  | .Var lab st1 st2 => psetoffSecretOffset lab st1 st2


end IFC.Claims.OpPSetOff_2
