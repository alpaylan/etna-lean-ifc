import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpPSetOff_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpPSetOff_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpPSetOff_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpPSetOff_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpPSetOff_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpPSetOff_3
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

/-- The operands of a `PSetOff r1 r2 r3` at the state's PC: the frame `fp` and label `K1` of the
pointer in `r1`, the label `K2` of the integer in `r2`, provided `r3` is an existing register.
`none` if the instruction is not a `PSetOff` or the operands do not have these shapes. -/
def psetoffOperands (st : SState) : Option (mframe × Label × Label) :=
  match SState_instr_lookup st with
  | some (.PSetOff r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2,
        registerContent (st_regs st) r3 with
    | some (.Atm (.Vptr (.Ptr fp _)) k1), some (.Atm (.Vint _) k2), some _ => some (fp, k1, k2)
    | _, _, _ => none
  | _ => none

/-- Some label `l` sees the PC (`pc ⊑ l`) and the offset's label `K2` (`K2 ⊑ l`), but not the
stamp of the frame `fp` that the pointer in `r1` designates. -/
def stampHiddenFromOffsetLevel (pc : Label) (fp : mframe) (k2 : Label) : Bool :=
  all_labels.any fun l => flows pc l && flows k2 l && !flows (Memory.stamp fp) l

/-- The two states' `r1` pointers designate different frames (so the frame is secret, `K1 ⋢ lab`)
while the offset's label `K2` is observable at `lab`. -/
def secretFrameLowOffset (lab : Label) (fp1 fp2 : mframe) (k2 : Label) : Bool :=
  fp1 != fp2 && flows k2 lab

/-- b(x): both states execute a `PSetOff r1 r2 r3` with a pointer in `r1`, an integer in `r2` and
an existing `r3`, and the new pointer, which carries only the offset's label `K2`, exposes its
frame: either (low PC) the frames differ between the states although `K2` is observable, or the
frame's stamp is above some level that sees the PC and `K2` (in `st1`, or in `st2` when the PC is
observable). -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    let pc := pc_lab (st_pc st1)
    match psetoffOperands st1, psetoffOperands st2 with
    | some (fp1, _, k2), some (fp2, _, k2') =>
      if flows pc lab then
        secretFrameLowOffset lab fp1 fp2 k2 ||
          stampHiddenFromOffsetLevel pc fp1 k2 || stampHiddenFromOffsetLevel pc fp2 k2'
      else stampHiddenFromOffsetLevel pc fp1 k2
    | some (fp1, _, k2), none => !flows pc lab && stampHiddenFromOffsetLevel pc fp1 k2
    | _, _ => false


end IFC.Claims.OpPSetOff_3
