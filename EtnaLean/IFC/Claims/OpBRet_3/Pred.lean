import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBRet_3
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBRet_3: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBRet_3/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBRet_3.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBRet_3
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBRet_3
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

/-- The instruction at the state's PC is `BRet`. -/
def atBRet (st : SState) : Bool :=
  SState_instr_lookup st == some .BRet

/-- The register list has a register numbered `r` (so it can receive the returned atom). -/
def hasRegister (rs : regSet) (r : regId) : Bool :=
  (registerContent rs r).isSome

/-- The two atoms that the two states would hand back through register `r`: both exist, both
labels flow to the return label `ret` (the return is not refused), and their values differ. -/
def returnedValuesDiffer (rs1 rs2 : regSet) (r : regId) (ret : Label) : Bool :=
  match registerContent rs1 r, registerContent rs2 r with
  | some (.Atm v1 l1), some (.Atm v2 l2) => flows l1 ret && flows l2 ret && v1 != v2
  | _, _ => false

/-- b(x): both states execute `BRet` from a PC the observer cannot see, into the same top stack
frame whose return address and result label the observer can see, with each saved register file
having the result register, and the two (unobserved) current contents of the result register
have different values whose labels flow to the return label. -/
def member (x : Input) : Bool :=
  match x with
  | .Var lab st1 st2 =>
    match unStack (st_stack st1), unStack (st_stack st2) with
    | .SF ret1 saved1 r1 B1 :: _, .SF ret2 saved2 r2 B2 :: _ =>
      atBRet st1 && atBRet st2 && isHigh (pc_lab (st_pc st1)) lab &&
        ret1 == ret2 && r1 == r2 && B1 == B2 &&
        isLow (pc_lab ret1) lab && isLow B1 lab &&
        hasRegister saved1 r1 && hasRegister saved2 r1 &&
        returnedValuesDiffer (st_regs st1) (st_regs st2) r1 (pc_lab ret1)
    | _, _ => false


end IFC.Claims.OpBRet_3
