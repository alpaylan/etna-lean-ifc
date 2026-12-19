import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpJump_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpJump_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpJump_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpJump_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpJump_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpJump_3
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/

/-- The integer address and its label held by the register that the state's current
instruction names, when that instruction is `Jump r` and register `r` holds an integer. -/
def jumpRegister (st : SState) : Option (Int × Label) :=
  match SState_instr_lookup st with
  | some (.Jump r) =>
    match registerContent (st_regs st) r with
    | some (.Atm (.Vint addr) l) => some (addr, l)
    | _ => none
  | _ => none

/-- Some part of the two states that the observer `lab` may not see under a hidden PC, but sees
under an observable one, differs: the jump registers' addresses or labels, the stacks, or the
register files. -/
def lowViewDiffers (lab : Label) (st1 st2 : SState) (j1 j2 : Int × Label) : Bool :=
  j1 != j2 ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  !indist_list indist_atom lab (st_regs st1) (st_regs st2)

/-- b(x): both states execute `Jump` from a PC hidden from the observer, through registers whose
labels the observer can see, and the states differ in what an observable PC would expose. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match jumpRegister st1, jumpRegister st2 with
    | some j1, some j2 =>
      !is_low_SState st1 lab && isLow j1.2 lab && isLow j2.2 lab &&
        lowViewDiffers lab st1 st2 j1 j2
    | _, _ => false


end IFC.Claims.OpJump_3
