import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpStore_4
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpStore_4: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpStore_4/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpStore_4.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpStore_4
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpStore_4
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

/-- The instruction at `st`'s PC is `Store r1 r2`; returns the two registers. -/
def storeRegs (st : SState) : Option (regId × regId) :=
  match SState_instr_lookup st with
  | some (.Store r1 r2) => some (r1, r2)
  | _ => none

/-- Register `r` of `st` holds a pointer; returns the pointer and its label. -/
def ptrIn (st : SState) (r : regId) : Option (Pointer × Label) :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vptr p) lp) => some (p, lp)
  | _ => none

/-- The value held in register `r` of `st` (without its label). -/
def valueIn (st : SState) (r : regId) : Option Value :=
  match registerContent (st_regs st) r with
  | some (.Atm v _) => some v
  | none => none

/-- The pointer `p` targets an existing cell of `st`'s memory, in a frame whose label `lf`
flows to `lab` and whose block stamp flows to `lab` (the cell is visible to the observer);
and the store through a pointer labelled `lp` is enabled at `st`'s PC label:
`lp ⊔ pc ⊑ lf`. -/
def visibleEnabledTarget (lab : Label) (st : SState) (p : Pointer) (lp : Label) : Bool :=
  match mlab (st_mem st) p, load (st_mem st) p with
  | some lf, some _ =>
    flows (join lp (pc_lab (st_pc st))) lf && flows lf lab &&
      flows (Memory.stamp p.1) lab
  | _, _ => false

/-- b(x): `st1` is about to execute `Store r1 r2` (and so is `st2`, which shares its code and
observable PC) through a pointer (in `r1`) to a cell the observer can see, the store is enabled,
and the values to be stored (in `r2`) differ between the two states (so they are secret: their
label is not observable at `lab`). -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match storeRegs st1 with
    | some (r1, r2) =>
      match ptrIn st1 r1, valueIn st1 r2, valueIn st2 r2 with
      | some (p, lp), some v1, some v2 => visibleEnabledTarget lab st1 p lp && v1 != v2
      | _, _, _ => false
    | none => false


end IFC.Claims.OpStore_4
