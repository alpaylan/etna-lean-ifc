import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpNop_1
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpNop_1: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpNop_1/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpNop_1.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpNop_1
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpNop_1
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

/-- `st`'s current instruction (in its own instruction memory, at its PC) is `Nop`. -/
def atNop (st : SState) : Bool := SState_instr_lookup st == some .Nop

/-- `st`'s PC label is not observable at `lab`. -/
def pcHigh (lab : Label) (st : SState) : Bool := !is_low_SState st lab

/-- The index (instruction address) of a PC. -/
def pcIndex : Ptr_atom → Int
  | .PAtm i _ => i

/-- The parts of the two states that an observer at `lab` sees only when the PC is observable
differ: the PC indices, the stacks (`indist_stack`), or the registers (`indist_list indist_atom`). -/
def lowViewDiffers (lab : Label) (st1 st2 : SState) : Bool :=
  pcIndex (st_pc st1) != pcIndex (st_pc st2) ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  !indist_list indist_atom lab (st_regs st1) (st_regs st2)

/-- b(x): both states are at a `Nop`, the first under an unobservable PC, and the states differ
in what is visible only under an observable PC (PC index, stack or registers). -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    atNop st1 && atNop st2 && pcHigh lab st1 && lowViewDiffers lab st1 st2


end IFC.Claims.OpNop_1
