import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpLoad_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpLoad_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpLoad_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpLoad_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpLoad_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpLoad_3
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

/-- The register `r` exists in the register set `rs` (`0 ≤ r < length`). -/
def regInRange (rs : regSet) (r : regId) : Bool :=
  decide (0 ≤ r) && decide (r < (rs.length : Int))

/-- The source of a `Load` in state `st` through register `r1`: the pointer label `K`, the label
`C` of the frame pointed to, and the atom stored at the pointer, when `r1` holds a pointer into an
existing frame and cell. -/
def loadSource (st : SState) (r1 : regId) : Option (Label × Label × Atom) :=
  match registerContent (st_regs st) r1 with
  | some (.Atm (.Vptr p) k) =>
    match load (st_mem st) p, mlab (st_mem st) p with
    | some a, some c => some (k, c, a)
    | _, _ => none
  | _ => none

/-- An observer at `lab` can tell the two atoms apart: different labels, or an observable label
with different values. -/
def atomsObservablyDiffer (lab : Label) (a1 a2 : Atom) : Bool :=
  match a1, a2 with
  | .Atm v1 l1, .Atm v2 l2 => l1 != l2 || (isLow l1 lab && v1 != v2)

/-- b(x): both states are at an observable PC on `Load r1 r2` (with `r2` an existing register),
both loads read an existing cell, the pointer label or the frame label is not observable, and the
two loaded atoms are observably different. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match SState_instr_lookup st1 with
    | some (.Load r1 r2) =>
      is_low_SState st1 lab &&
      regInRange (st_regs st1) r2 && regInRange (st_regs st2) r2 &&
      match loadSource st1 r1, loadSource st2 r1 with
      | some (k1, c1, a1), some (_, _, a2) =>
        isHigh (join k1 c1) lab && atomsObservablyDiffer lab a1 a2
      | _, _ => false
    | _ => false


end IFC.Claims.OpLoad_3
