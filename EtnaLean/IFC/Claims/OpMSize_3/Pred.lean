import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpMSize_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpMSize_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpMSize_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpMSize_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpMSize_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpMSize_3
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

/-- The pointer held in register `r` of `st`, with the label of that register. -/
def ptrIn (st : SState) (r : regId) : Option (Pointer × Label) :=
  match registerContent (st_regs st) r with
  | some (.Atm (.Vptr p) k) => some (p, k)
  | _ => none

/-- The frames that `p1` (in `st1`) and `p2` (in `st2`) point to both exist and an observer at
`lab` can tell them apart by their label, or by their size when the label is observable. -/
def framesDistinguishable (lab : Label) (st1 st2 : SState) (p1 p2 : Pointer) : Bool :=
  match mlab (st_mem st1) p1, mlab (st_mem st2) p2,
        msize (st_mem st1) p1, msize (st_mem st2) p2 with
  | some c1, some c2, some n1, some n2 => c1 != c2 || (isLow c1 lab && n1 != n2)
  | _, _, _, _ => false

/-- Register `r` exists in `st` (it can be written). -/
def regExists (st : SState) (r : regId) : Bool :=
  (registerContent (st_regs st) r).isSome

/-- `st1` is about to execute `MSize r1 r2` at an observable PC, `r1` holds a pointer in both
states whose register label is secret at `lab`, `r2` exists, and the two pointed-to frames are
distinguishable at `lab` (label, or size when the label is observable). -/
def secretPtrMSize (lab : Label) (st1 st2 : SState) : Bool :=
  match SState_instr_lookup st1 with
  | some (.MSize r1 r2) =>
    match ptrIn st1 r1, ptrIn st2 r1 with
    | some (p1, k1), some (p2, _) =>
      is_low_SState st1 lab && isHigh k1 lab && regExists st1 r2 && regExists st2 r2 &&
        framesDistinguishable lab st1 st2 p1 p2
    | _, _ => false
  | _ => false

/-- b(x): an `MSize` at an observable PC through a secret pointer whose two possible frames
differ observably (label, or size of an observably labelled frame). -/
def member : Input → Bool
  | .Var lab st1 st2 => secretPtrMSize lab st1 st2


end IFC.Claims.OpMSize_3
