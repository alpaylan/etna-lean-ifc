import EtnaLean.IFC.Claims.OpBinOp_1.Pred
import EtnaLean.IFC.Lib.Lattice
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpBinOp_1: one step under the buggy and the base table

The two tables differ only in the result label of `OpBinOp` (side condition `TRUE`, PC label
`LabPC`, in both):
- buggy (`IFC.Sb_OpBinOp_1.rules`): the result is labelled `BOT` (`L`);
- base (`IFC.Sf.rules`): it is labelled `JOIN Lab1 Lab2` (`L1 ⊔ L2`).

So a `BinOp` step is `binOpStep … resLab` under either table (`fstep_binOp_Sb`, `fstep_binOp_Sf`),
where `resLab` gives the result label from the operand labels.
-/

namespace IFC.Claims.OpBinOp_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBinOp_1.rules st1, fstep IFC.Sb_OpBinOp_1.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The buggy result label of a `BinOp`: `L`, whatever the operand labels. -/
def bugLab (_ _ : Label) : Label := bot

/-- The registers after `BinOp o r1 r2 r3`, where `resLab L1 L2` is the result label, or `none`
when the step is stuck. -/
def binOpRegs (resLab : Label → Label → Label) (r : regSet) (o : BinOpT) (r1 r2 r3 : regId) :
    Option regSet :=
  match registerContent r r1, registerContent r r2 with
  | some (Atm v1 L1), some (Atm v2 L2) =>
    match eval_binop o v1 v2 with
    | some v => registerUpdate r r3 (Atm v (resLab L1 L2))
    | none => none
  | _, _ => none

/-- A `BinOp` step under a table whose `BinOp` rule is `≪ TRUE , e , LabPC ≫`, where `e`
evaluates to `resLab L1 L2`. -/
def binOpStep (resLab : Label → Label → Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet)
    (j : Int) (LPC : Label) (o : BinOpT) (r1 r2 r3 : regId) : Option SState :=
  (binOpRegs resLab r o r1 r2 r3).map fun r' => St im μ σ r' (PAtm (j + 1) LPC)

/-- Unfold a `BinOp` step to `binOpStep`, given the rule's value on every pair of labels. -/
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
    fstep IFC.Sb_OpBinOp_1.rules (St im μ σ r (PAtm j LPC)) =
      binOpStep bugLab im μ σ r j LPC o r1 r2 r3 :=
  fstep_binOp (fun _ _ => rfl) hi

theorem fstep_binOp_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {o : BinOpT} {r1 r2 r3 : regId} (hi : nth_error_Z im j = some (BinOp o r1 r2 r3)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = binOpStep join im μ σ r j LPC o r1 r2 r3 :=
  fstep_binOp (fun _ _ => rfl) hi

/-- On any other instruction the two tables step alike. -/
theorem fstep_eq_of_not_binOp {st : SState}
    (h : ∀ o r1 r2 r3, SState_instr_lookup st ≠ some (BinOp o r1 r2 r3)) :
    fstep IFC.Sb_OpBinOp_1.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at h
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case BinOp o r1 r2 r3 => exact absurd hi (h o r1 r2 r3)
    all_goals
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

end IFC.Claims.OpBinOp_1
