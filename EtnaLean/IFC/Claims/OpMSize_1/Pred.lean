import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpMSize_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpMSize_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpMSize_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpMSize_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpMSize_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpMSize_1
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

/-- The instruction at `st`'s PC is `MSize r1 r2`: its two register operands. -/
def msizeOperands (st : SState) : Option (regId × regId) :=
  match SState_instr_lookup st with
  | some (.MSize r1 r2) => some (r1, r2)
  | _ => none

/-- Register `r` of `st` holds a pointer whose label is observable at `lab`: the pointer. -/
def lowPointerIn (lab : Label) (st : SState) (r : regId) : Option Pointer :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vptr p) k) => if isLow k lab then some p else none
  | _ => none

/-- Register `r` exists in `st` (its index is in range). -/
def hasRegister (st : SState) (r : regId) : Bool :=
  (registerContent (st_regs st) r).isSome

/-- The frame that `p` points to exists in both memories and has different sizes in them. -/
def frameSizesDiffer (st1 st2 : SState) (p : Pointer) : Bool :=
  match msize (st_mem st1) p, msize (st_mem st2) p with
  | some n1, some n2 => n1 != n2
  | _, _ => false

/-- b(x): `st1`'s PC is observable, its instruction is `MSize r1 r2`, `r1` holds an observable
pointer, `r2` exists, and the pointed-to frame has different sizes in the two states (possible
only when the frame's label or stamp is not observable). -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    is_low_SState st1 lab &&
    match msizeOperands st1 with
    | some (r1, r2) =>
      match lowPointerIn lab st1 r1 with
      | some p => hasRegister st1 r2 && frameSizesDiffer st1 st2 p
      | none => false
    | none => false


end IFC.Claims.OpMSize_1
