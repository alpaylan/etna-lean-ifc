import EtnaLean.IFC.Claims.OpBinOp_3.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpBinOp_3: one `BinOp` step under either table

The mutant's `BinOp` rule is `≪ TRUE , Lab2 , LabPC ≫` (the base: `JOIN Lab1 Lab2`): the result
label is the second operand's label alone. Every other opcode's rule is the same in both tables.
This file defines S (`Sb`, `Sf`) and writes a `BinOp` step of either table as `binOpStep`,
parameterised by the result label `resLab L1 L2`.
-/

namespace IFC.Claims.OpBinOp_3
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBinOp_3.rules st1, fstep IFC.Sb_OpBinOp_3.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The buggy result label: the second operand's label. -/
def bugLab (_L1 L2 : Label) : Label := L2

/-- The registers after `BinOp o r1 r2 r3` when the result label is `resLab L1 L2`, or `none`
when the step is stuck. -/
def binOpRegs (resLab : Label → Label → Label) (r : regSet) (o : BinOpT) (r1 r2 r3 : regId) :
    Option regSet :=
  match registerContent r r1, registerContent r r2 with
  | some (Atm v1 L1), some (Atm v2 L2) =>
    match eval_binop o v1 v2 with
    | some v => registerUpdate r r3 (Atm v (resLab L1 L2))
    | none => none
  | _, _ => none

/-- A `BinOp` step whose result label is `resLab L1 L2` and whose PC label stays `LPC`. -/
def binOpStep (resLab : Label → Label → Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet)
    (j : Int) (LPC : Label) (o : BinOpT) (r1 r2 r3 : regId) : Option SState :=
  (binOpRegs resLab r o r1 r2 r3).map fun r' => St im μ σ r' (PAtm (j + 1) LPC)

/-- A `BinOp` step under any table whose `BinOp` rule gives `(some (resLab L1 L2), LPC)`. -/
theorem fstep_binOp {t : table} {resLab : Label → Label → Label} {im : imem} {μ : memory}
    {σ : Stack} {r : regSet} {j : Int} {LPC : Label} {o : BinOpT} {r1 r2 r3 : regId}
    (hrt : ∀ L1 L2, run_tmr t .OpBinOp #v[L1, L2] LPC = some (some (resLab L1 L2), LPC))
    (hi : nth_error_Z im j = some (BinOp o r1 r2 r3)) :
    fstep t (St im μ σ r (PAtm j LPC)) = binOpStep resLab im μ σ r j LPC o r1 r2 r3 := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, binOpStep, binOpRegs]
  cases registerContent r r1 with
  | none => rfl
  | some a1 =>
    cases registerContent r r2 with
    | none => cases a1; rfl
    | some a2 =>
      obtain ⟨v1, L1⟩ := a1
      obtain ⟨v2, L2⟩ := a2
      simp only [hrt]
      cases eval_binop o v1 v2 with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases registerUpdate r r3 (Atm v (resLab L1 L2)) <;> rfl

theorem fstep_binOp_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {o : BinOpT} {r1 r2 r3 : regId} (hi : nth_error_Z im j = some (BinOp o r1 r2 r3)) :
    fstep IFC.Sb_OpBinOp_3.rules (St im μ σ r (PAtm j LPC)) =
      binOpStep bugLab im μ σ r j LPC o r1 r2 r3 :=
  fstep_binOp (fun _ _ => rfl) hi

theorem fstep_binOp_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {o : BinOpT} {r1 r2 r3 : regId} (hi : nth_error_Z im j = some (BinOp o r1 r2 r3)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = binOpStep join im μ σ r j LPC o r1 r2 r3 :=
  fstep_binOp (fun _ _ => rfl) hi

/-- `registerExists` is exactly "`registerUpdate` succeeds". -/
theorem registerUpdate_isSome (r : regSet) (r3 : regId) (a : Atom) :
    (registerUpdate r r3 a).isSome = registerExists r r3 := by
  unfold registerUpdate registerExists
  rw [Lib.update_list_Z_eq]
  by_cases h0 : 0 ≤ r3 <;> by_cases h1 : r3 < (r.length : Int) <;> simp [h0, h1] <;> omega

end IFC.Claims.OpBinOp_3
