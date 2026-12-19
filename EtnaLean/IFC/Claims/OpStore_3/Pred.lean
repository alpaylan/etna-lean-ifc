import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpStore_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpStore_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpStore_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpStore_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpStore_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpStore_3
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/
open IFC Etna Value Atom Pointer

/-- The register operands `(r1, r2)` when the instruction at the state's PC is `Store r1 r2`. -/
def storeRegs (st : SState) : Option (regId × regId) :=
  match SState_instr_lookup st with
  | some (.Store r1 r2) => some (r1, r2)
  | _ => none

/-- The pointer held in register `r` and the label of that register, if it holds a pointer. -/
def pointerIn (st : SState) (r : regId) : Option (Pointer × Label) :=
  match registerContent (st_regs st) r with
  | some (Atm (Vptr p) l) => some (p, l)
  | _ => none

/-- The frame that pointer `p` points into exists in `st`, its label is at least the PC label,
and `p`'s offset is inside the frame (the store through `p` is enabled and not stuck). -/
def storeTargetOk (st : SState) (p : Pointer) : Bool :=
  match mlab (st_mem st) p, load (st_mem st) p with
  | some lf, some _ => flows (pc_lab (st_pc st)) lf
  | _, _ => false

/-- The cell `p` lies in a frame of `st` that is observable at `lab` (stamp and frame label both
flow to `lab`), and the atom currently in that cell of `st` is distinguishable at `lab` from
the atom `a`. -/
def observableCellDiffers (lab : Label) (st : SState) (p : Pointer) (a : Atom) : Bool :=
  let ⟨fp, _⟩ := p
  match mlab (st_mem st) p, load (st_mem st) p with
  | some lf, some c => isLow (Memory.stamp fp) lab && isLow lf lab && !indist_atom lab a c
  | _, _ => false

/-- b(x): both states execute `Store r1 r2` at an observable PC, `r1` holds a pointer whose label
is not observable and which points to different cells in the two states (both stores enabled and
in range), and in at least one state the value atom of `r2` is distinguishable from what the
*other* state currently holds at this state's target cell, which lies in an observable frame. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match storeRegs st1 with
    | none => false
    | some (r1, r2) =>
      match pointerIn st1 r1, pointerIn st2 r1,
            registerContent (st_regs st1) r2, registerContent (st_regs st2) r2 with
      | some (p1, lp), some (p2, _), some a1, some a2 =>
        is_low_SState st1 lab && isHigh lp lab && p1 != p2 &&
        storeTargetOk st1 p1 && storeTargetOk st2 p2 &&
        (observableCellDiffers lab st2 p1 a1 || observableCellDiffers lab st1 p2 a2)
      | _, _, _, _ => false


end IFC.Claims.OpStore_3
