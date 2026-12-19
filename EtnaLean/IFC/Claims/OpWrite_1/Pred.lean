import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpWrite_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpWrite_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpWrite_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpWrite_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpWrite_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpWrite_1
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

/-- The instruction at `st`'s PC is `Write r1 r2`: its registers `(r1, r2)`. -/
def writeRegs (st : SState) : Option (regId × regId) :=
  match SState_instr_lookup st with
  | some (.Write r1 r2) => some (r1, r2)
  | _ => none

/-- Register `r` of `st` holds a pointer: that pointer. -/
def regPointer (st : SState) (r : regId) : Option Pointer :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vptr p) _) => some p
  | _ => none

/-- The value held in register `r` of `st`. -/
def regValue (st : SState) (r : regId) : Option Value :=
  match registerContent (st_regs st) r with
  | some (.Atm v _) => some v
  | none => none

/-- The memory slot at `p` in `st` is fully observable at `lab`: the frame exists, its stamp and
its label flow to `lab`, and the atom stored there has a label that flows to `lab`. Returns the
value stored there. -/
def lowSlotValue (lab : Label) (st : SState) (p : Pointer) : Option Value :=
  match p, load (st_mem st) p, mlab (st_mem st) p with
  | .Ptr fp _, some (.Atm v l), some lf =>
    if isLow (Memory.stamp fp) lab && isLow lf lab && isLow l lab then some v else none
  | _, _, _ => none

/-- The slot at `p` exists in `st`'s memory (a load and the frame label lookup succeed). -/
def slotExists (st : SState) (p : Pointer) : Bool :=
  (load (st_mem st) p).isSome && (mlab (st_mem st) p).isSome

/-- `a` is `some x` with `x ≠ y`, `y` some value. -/
def someDiffer (a b : Option Value) : Bool :=
  match a, b with
  | some x, some y => x != y
  | _, _ => false

/-- Observable PC, both runs write through the same pointer `p` into a fully observable slot, and
the registers being written hold different values in the two runs. -/
def lowPcSamePtr (lab : Label) (st1 st2 : SState) : Bool :=
  match writeRegs st1 with
  | some (r1, r2) =>
    is_low_SState st1 lab && writeRegs st2 == some (r1, r2) &&
    match regPointer st1 r1, regPointer st2 r1 with
    | some p1, some p2 =>
      p1 == p2 && (lowSlotValue lab st1 p1).isSome && (lowSlotValue lab st2 p1).isSome &&
        someDiffer (regValue st1 r2) (regValue st2 r2)
    | _, _ => false
  | none => false

/-- Observable PC, the runs write through different pointers `p1 ≠ p2` (both slots exist), and
the value run 1 writes at `p1` differs from the value run 2 holds in the fully observable slot
`p1`, or symmetrically for run 2 at `p2`. -/
def lowPcDiffPtr (lab : Label) (st1 st2 : SState) : Bool :=
  match writeRegs st1 with
  | some (r1, r2) =>
    is_low_SState st1 lab && writeRegs st2 == some (r1, r2) &&
    match regPointer st1 r1, regPointer st2 r1 with
    | some p1, some p2 =>
      p1 != p2 && slotExists st1 p1 && slotExists st2 p2 &&
      (regValue st2 r2).isSome && (regValue st1 r2).isSome &&
      (((lowSlotValue lab st1 p1).isSome &&
          someDiffer (regValue st1 r2) (lowSlotValue lab st2 p1)) ||
       ((lowSlotValue lab st2 p2).isSome &&
          someDiffer (regValue st2 r2) (lowSlotValue lab st1 p2)))
    | _, _ => false
  | none => false

/-- Unobservable PC in run 1, which writes into a fully observable slot a value different from the
one stored there. -/
def highPcLowSlot (lab : Label) (st1 : SState) : Bool :=
  match writeRegs st1 with
  | some (r1, r2) =>
    !is_low_SState st1 lab &&
    match regPointer st1 r1 with
    | some p => someDiffer (regValue st1 r2) (lowSlotValue lab st1 p)
    | none => false
  | none => false

/-- b(x): a `Write` that leaks into an observable slot (see the three cases). -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    lowPcSamePtr lab st1 st2 || lowPcDiffPtr lab st1 st2 || highPcLowSlot lab st1


end IFC.Claims.OpWrite_1
