import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpPGetOff_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpPGetOff_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpPGetOff_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpPGetOff_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpPGetOff_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpPGetOff_2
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

open Instr Value Atom Pointer Ptr_atom Variation

/-- The instruction at the state's PC is `PGetOff r1 r2`; returns `(r1, r2)`. -/
def pgetoffAt (st : SState) : Option (regId × regId) :=
  match SState_instr_lookup st with
  | some (PGetOff r1 r2) => some (r1, r2)
  | _ => none

/-- Register `r` holds a pointer; returns its offset and the register's label. -/
def ptrOffsetIn (regs : regSet) (r : regId) : Option (Int × Label) :=
  match registerContent regs r with
  | some (Atm (Vptr (Ptr _ off)) k) => some (off, k)
  | _ => none

/-- Register index `r` exists in `regs`. -/
def regInRange (regs : regSet) (r : regId) : Bool :=
  (registerContent regs r).isSome

/-- The two register lists have the same length and are indistinguishable at `lab` at every
position except `skip`, counting positions from `k`. -/
def regsAgreeExcept (lab : Label) (skip : Int) (k : Int) : regSet → regSet → Bool
  | [], [] => true
  | a1 :: rs1, a2 :: rs2 =>
    (k == skip || indist_atom lab a1 a2) && regsAgreeExcept lab skip (k + 1) rs1 rs2
  | _, _ => false

/-- Two (offset, label) pairs agree at `lab`: same label, and same offset if the label is
observable. -/
def offsetsAgree (lab : Label) (p1 p2 : Int × Label) : Bool :=
  p1.2 == p2.2 && (isHigh p1.2 lab || p1.1 == p2.1)

/-- The PC index of a state. -/
def pcIndex (st : SState) : Int :=
  match st_pc st with
  | PAtm i _ => i

/-- b(x): both states are about to run `PGetOff`, the first state's PC is not observable at the
observer label, both steps can run (a pointer in `r1`, an existing `r2`), and the two states
differ in something the observer could see once the PC were observable: the PC indices, the
whole stack, the registers other than `r2`, or the label/observable offset of the pointer in
`r1`. -/
def member (x : Input) : Bool :=
  match x with
  | Var lab st1 st2 =>
    !isLow (pc_lab (st_pc st1)) lab &&
    match pgetoffAt st1, pgetoffAt st2 with
    | some (a1, b1), some (a2, b2) =>
      match ptrOffsetIn (st_regs st1) a1, ptrOffsetIn (st_regs st2) a2 with
      | some p1, some p2 =>
        regInRange (st_regs st1) b1 && regInRange (st_regs st2) b2 &&
        !(pcIndex st1 == pcIndex st2 &&
          indist_stack lab (st_stack st1) (st_stack st2) &&
          regsAgreeExcept lab b1 0 (st_regs st1) (st_regs st2) &&
          offsetsAgree lab p1 p2)
      | _, _ => false
    | _, _ => false


end IFC.Claims.OpPGetOff_2
