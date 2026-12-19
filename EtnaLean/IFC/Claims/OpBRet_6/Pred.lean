import EtnaLean.Prop
import EtnaLean.IFC.SSNI
import EtnaLean.IFC.Variants.Sb_OpBRet_6
import EtnaLean.IFC.Variants.Sf
/-!
# IFC/OpBRet_6: the claim's input, validity, P, and the blind predicate b

Imported verbatim by `etna-lean/tools/import_pred_ifc.py` (ephyra-mono) from the blind packet
`blind-lean/IFC/OpBRet_6/` (`Packet/Claim.lean` and `Packet/Pred.lean`). `P` is SSNI_smart under the
mutant's table (`IFC.Sb_OpBRet_6.rules`), `Pf` under the base table (`IFC.Sf.rules`, which is
`default_table` by `rfl`). b is `member`.
-/

namespace IFC.Claims.OpBRet_6
open IFC Etna

abbrev Input := Variation SState

/-- The precondition of the property: the two states are indistinguishable at the observer
label, and both are well formed. -/
def validB : Input → Bool
  | .Var lab st1 st2 => indist lab st1 st2 && well_formed st1 && well_formed st2

/-- Only valid inputs are classified. -/
def Valid (x : Input) : Prop := validB x = true

section
open IFC.Sb_OpBRet_6
/-- The property P, on the buggy table. -/
def P (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

section
open IFC.Sf
/-- The property P, on the base table. -/
def Pf (x : Input) : Prop := Holds (propSSNI_smart rules x)
end

/-! ## The blind predicate (verbatim) -/

/-- The instruction at `st`'s PC is `BRet`. -/
def atBRet (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some .BRet => true
  | _ => false

/-- The value held in register `r` differs between the two register sets (both registers
exist). -/
def regValuesDiffer (rs1 rs2 : regSet) (r : regId) : Bool :=
  match registerContent rs1 r, registerContent rs2 r with
  | some (.Atm v1 _), some (.Atm v2 _) => v1 != v2
  | _, _ => false

/-- The top stack frame of `st1` returns to an address observable at `lab` whose label the PC
label flows to, names a result register that exists in its saved registers, and has a result
label observable at `lab`; and the current registers of `st1` and `st2` hold different values in
that result register. -/
def lowReturnOfSecretRegister (lab : Label) (st1 st2 : SState) : Bool :=
  match unStack (st_stack st1) with
  | .SF (.PAtm _ retLab) saved r1 resLab :: _ =>
    isLow retLab lab && flows (pc_lab (st_pc st1)) retLab && isLow resLab lab &&
      (registerContent saved r1).isSome && regValuesDiffer (st_regs st1) (st_regs st2) r1
  | [] => false

/-- b(x): an observable-PC `BRet` that returns to an observable frame with an observable result
label, while the register being returned holds different (hence secret) values in the two
states. -/
def member : Input → Bool
  | .Var lab st1 st2 =>
    atBRet st1 && is_low_SState st1 lab && lowReturnOfSecretRegister lab st1 st2


end IFC.Claims.OpBRet_6
