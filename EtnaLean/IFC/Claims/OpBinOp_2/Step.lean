import EtnaLean.IFC.Claims.OpBinOp_2.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpBinOp_2: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpBinOp_2.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the
result label of `BinOp`: `Lab1` (buggy) against `JOIN Lab1 Lab2` (base); the new PC label is
`LabPC` in both. `fstep_binOp` unfolds a `BinOp` step under any table of that shape to
`binOpRegs`, parametrised by the result label `rl L1 L2`.
-/

namespace IFC.Claims.OpBinOp_2
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBinOp_2.rules st1, fstep IFC.Sb_OpBinOp_2.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- The buggy result label: the first operand's. -/
def buggyLabel (L1 _L2 : Label) : Label := L1

theorem run_tmr_binOp_Sb (L1 L2 LPC : Label) :
    run_tmr IFC.Sb_OpBinOp_2.rules .OpBinOp #v[L1, L2] LPC = some (some (buggyLabel L1 L2), LPC) :=
  rfl

theorem run_tmr_binOp_Sf (L1 L2 LPC : Label) :
    run_tmr IFC.Sf.rules .OpBinOp #v[L1, L2] LPC = some (some (join L1 L2), LPC) := rfl

/-- The registers after `BinOp o r1 r2 r3` with result label `rl L1 L2`, or `none` when the
step is stuck. -/
def binOpRegs (rl : Label → Label → Label) (r : regSet) (o : BinOpT) (r1 r2 r3 : regId) :
    Option regSet :=
  match registerContent r r1, registerContent r r2 with
  | some (Atm v1 L1), some (Atm v2 L2) =>
    match eval_binop o v1 v2 with
    | some v => registerUpdate r r3 (Atm v (rl L1 L2))
    | none => none
  | _, _ => none

/-- A `BinOp` step under a table whose `BinOp` rule gives result label `rl L1 L2` and keeps the
PC label. -/
theorem fstep_binOp {t : table} {rl : Label → Label → Label} {im : imem} {μ : memory}
    {σ : Stack} {r : regSet} {j : Int} {LPC : Label} {o : BinOpT} {r1 r2 r3 : regId}
    (ht : ∀ L1 L2, run_tmr t .OpBinOp #v[L1, L2] LPC = some (some (rl L1 L2), LPC))
    (hi : nth_error_Z im j = some (BinOp o r1 r2 r3)) :
    fstep t (St im μ σ r (PAtm j LPC)) =
      (binOpRegs rl r o r1 r2 r3).map fun r' => St im μ σ r' (PAtm (j + 1) LPC) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, binOpRegs]
  cases registerContent r r1 with
  | none => rfl
  | some a1 =>
    cases registerContent r r2 with
    | none => cases a1; rfl
    | some a2 =>
      obtain ⟨v1, L1⟩ := a1
      obtain ⟨v2, L2⟩ := a2
      simp only [ht]
      cases eval_binop o v1 v2 with
      | none => rfl
      | some v =>
        simp only [Option.bind_some]
        cases registerUpdate r r3 (Atm v (rl L1 L2)) <;> rfl

/-- Writing an existing register succeeds. -/
theorem registerUpdate_some {r : regSet} {d : regId} {b : Atom} (x : Atom)
    (h : registerContent r d = some b) : ∃ r', registerUpdate r d x = some r' := by
  obtain ⟨h0, hlt⟩ := IFC.Lib.nth_error_Z_some_iff.1 ⟨b, h⟩
  exact ⟨_, by unfold registerUpdate; rw [IFC.Lib.update_list_Z_eq, ite_eq_left ⟨h0, by omega⟩]⟩

/-- Writing a missing register fails. -/
theorem registerUpdate_none {r : regSet} {d : regId} (x : Atom)
    (h : registerContent r d = none) : registerUpdate r d x = none := by
  unfold registerUpdate
  rw [IFC.Lib.update_list_Z_eq, ite_eq_right]
  rintro ⟨h0, hlt⟩
  obtain ⟨b, hb⟩ := (IFC.Lib.nth_error_Z_some_iff (l := r) (n := d)).2 ⟨h0, by omega⟩
  unfold registerContent at h
  rw [h] at hb
  cases hb

/-- After writing `x` to `d`, register `d` holds `x`. -/
theorem registerContent_update {r r' : regSet} {d : regId} {x : Atom}
    (h : registerUpdate r d x = some r') : registerContent r' d = some x := by
  unfold registerContent
  rw [IFC.Lib.nth_error_Z_update h, ite_eq_left rfl]

end IFC.Claims.OpBinOp_2
