import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpMSize_2
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpMSize_2: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpMSize_2/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpMSize_2.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpMSize_2
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpMSize_2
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

/-- The operands of `st`'s instruction when it is an `MSize r1 r2` whose operands exist: the
instruction at the PC is `MSize r1 r2`, register `r1` holds a pointer to an existing frame, and
register `r2` exists. Returns the label of `r1`, the label and size of the pointed frame, and
`r2`. -/
def msizeOperands (st : SState) : Option (Label × Label × Nat × regId) :=
  match SState_instr_lookup st with
  | some (.MSize r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) k), some _ =>
      match mlab (st_mem st) p, msize (st_mem st) p with
      | some c, some n => some (k, c, n, r2)
      | _, _ => none
    | _, _ => none
  | _ => none

/-- Two frames (label `c1`, size `n1`; label `c2`, size `n2`) differ in what an observer at
`lab` may see of them: their labels differ, or they share a label observable at `lab` and their
sizes differ. -/
def frameMetaDiffers (lab c1 : Label) (n1 : Nat) (c2 : Label) (n2 : Nat) : Bool :=
  c1 != c2 || (isLow c1 lab && n1 != n2)

/-- The register files `rs1` and `rs2` (indexed from `i`) have different lengths, or differ, at
`lab`, in some register other than `r`. -/
def regsDifferExcept (lab : Label) (r : regId) : Nat → regSet → regSet → Bool
  | _, [], [] => false
  | i, a1 :: rs1, a2 :: rs2 =>
    ((i : Int) != r && !indist_atom lab a1 a2) || regsDifferExcept lab r (i + 1) rs1 rs2
  | _, _, _ => true

/-- The two states differ, at `lab`, in what is hidden only by a secret PC: their PC indices,
their stacks (uncropped), or their registers other than `r`. -/
def hiddenByPcDiffers (lab : Label) (r : regId) (st1 st2 : SState) : Bool :=
  (match st_pc st1, st_pc st2 with
   | .PAtm j1 _, .PAtm j2 _ => j1 != j2) ||
  !indist_stack lab (st_stack st1) (st_stack st2) ||
  regsDifferExcept lab r 0 (st_regs st1) (st_regs st2)

/-- b(x): both states are at an `MSize r1 r2` whose operands exist, and either
- the PC is observable, `r1`'s pointer is secret, and the two pointed frames differ visibly
  (label, or observable size); or
- the PC is secret, and the states differ in the pointed frames' visible label/size, or in a part
  of the state that only the secret PC hides (PC index, stack, registers other than `r2`). -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    match msizeOperands st1, msizeOperands st2 with
    | some (k, c1, n1, r), some (_, c2, n2, _) =>
      if isLow (pc_lab (st_pc st1)) lab then
        isHigh k lab && frameMetaDiffers lab c1 n1 c2 n2
      else
        frameMetaDiffers lab c1 n1 c2 n2 || hiddenByPcDiffers lab r st1 st2
    | _, _ => false


end IFC.Claims.OpMSize_2
