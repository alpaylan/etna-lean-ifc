import EtnaLean.IFC.Claims.OpMov_2.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpMov_2: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpMov_2.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the new
PC label of `Mov`: `L` (buggy, `BOT`) against `LPC` (base); the result label (`Lab1`, the
source atom's label) is the same. So on a state at `Mov r1 r2` with both registers present
(`movAt`, from `Pred.lean`), both tables copy the source atom into `r2` and differ only in the new
PC label (`fstep_mov_of_movAt`); on every other state they step the same
(`fstep_Sb_eq_Sf_iff`).
-/

namespace IFC.Claims.OpMov_2
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpMov_2.rules st1, fstep IFC.Sb_OpMov_2.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_mov_Sb (K LPC : Label) :
    run_tmr IFC.Sb_OpMov_2.rules .OpMov #v[K] LPC = some (some K, .L) := rfl

theorem run_tmr_mov_Sf (K LPC : Label) :
    run_tmr IFC.Sf.rules .OpMov #v[K] LPC = some (some K, LPC) := rfl

/-- A `Mov r1 r2` whose source holds `v@K`, under a table whose `Mov` rule keeps the source
label and gives the new PC label `pcl`. -/
theorem fstep_mov {t : table} {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K pcl : Label} {r1 r2 : regId} {v : Value}
    (hi : nth_error_Z im j = some (Mov r1 r2)) (hr : registerContent r r1 = some (Atm v K))
    (ht : run_tmr t .OpMov #v[K] LPC = some (some K, pcl)) :
    fstep t (St im μ σ r (PAtm j LPC)) =
      (registerUpdate r r2 (Atm v K)).map fun r' => St im μ σ r' (PAtm (j + 1) pcl) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
    Option.bind_eq_bind, Option.bind_some, hr, ht]
  cases registerUpdate r r2 (Atm v K) <;> rfl

theorem registerUpdate_some {r : regSet} {d : regId} {b : Atom} (x : Atom)
    (h : registerContent r d = some b) : ∃ r', registerUpdate r d x = some r' := by
  obtain ⟨h0, hlt⟩ := IFC.Lib.nth_error_Z_some_iff.1 ⟨b, h⟩
  exact ⟨_, by unfold registerUpdate; rw [IFC.Lib.update_list_Z_eq, ite_eq_left ⟨h0, by omega⟩]⟩

theorem registerUpdate_none {r : regSet} {d : regId} (x : Atom)
    (h : registerContent r d = none) : registerUpdate r d x = none := by
  unfold registerUpdate
  rw [IFC.Lib.update_list_Z_eq, ite_eq_right]
  rintro ⟨h0, hlt⟩
  obtain ⟨b, hb⟩ := (IFC.Lib.nth_error_Z_some_iff (l := r) (n := d)).2 ⟨h0, by omega⟩
  unfold registerContent at h
  rw [h] at hb
  cases hb

/-- At an enabled `Mov r1 r2`, both tables copy the source atom into `r2`; the buggy new PC
label is `L`, the base one `LPC`. -/
theorem fstep_mov_of_movAt {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} (h : movAt (St im μ σ r (PAtm j LPC)) r1 r2 = true) :
    ∃ a r', nth_error_Z im j = some (Mov r1 r2) ∧ registerContent r r1 = some a ∧
      update_list_Z r r2 a = some r' ∧
      fstep IFC.Sb_OpMov_2.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) .L)) ∧
      fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) LPC)) := by
  simp only [movAt, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs,
    Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
  obtain ⟨⟨hi, ⟨⟨v, K⟩, hr⟩⟩, ⟨b, hd⟩⟩ := h
  obtain ⟨r', hu⟩ := registerUpdate_some (Atm v K) hd
  refine ⟨Atm v K, r', hi, hr, hu, ?_, ?_⟩
  · rw [fstep_mov hi hr (run_tmr_mov_Sb K LPC), hu]; rfl
  · rw [fstep_mov hi hr (run_tmr_mov_Sf K LPC), hu]; rfl

/-- The state is at an enabled `Mov` (`movAt`) and its PC label is not `L`: the buggy new PC
label `L` differs from the base one `LPC`. -/
def movChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.Mov r1 r2) => movAt st r1 r2 && pc_lab (st_pc st) != .L
  | _ => false

/-- The two tables step a state the same exactly off `movChanges`. -/
theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpMov_2.rules st = fstep IFC.Sf.rules st ↔ movChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none =>
    simp only [fstep, movChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case Mov r1 r2 =>
      cases hr : registerContent r r1 with
      | none =>
        simp only [fstep, movChanges, movAt, SState_instr_lookup, instr_lookup, st_imem, st_pc,
          st_regs, hi, hr, Option.bind_eq_bind, Option.bind_some, Option.isSome_none,
          Bool.and_false, Bool.false_and]
      | some a =>
        obtain ⟨v, K⟩ := a
        rw [fstep_mov hi hr (run_tmr_mov_Sb K LPC), fstep_mov hi hr (run_tmr_mov_Sf K LPC)]
        cases hd : registerContent r r2 with
        | none =>
          rw [registerUpdate_none _ hd]
          simp only [movChanges, movAt, SState_instr_lookup, instr_lookup, st_imem, st_pc,
            st_regs, hi, hr, hd, Option.isSome_none, Bool.and_false, Bool.false_and,
            Option.map_none]
        | some b =>
          obtain ⟨r', hu⟩ := registerUpdate_some (Atm v K) hd
          rw [hu]
          simp only [movChanges, movAt, SState_instr_lookup, instr_lookup, st_imem, st_pc,
            st_regs, pc_lab, hi, hr, hd, Option.isSome_some, Option.map_some, Option.some.injEq,
            SState.St.injEq, Ptr_atom.PAtm.injEq, true_and, beq_self_eq_true, Bool.true_and,
            bne_eq_false_iff_eq]
          exact eq_comm
    all_goals simp only [fstep, movChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc,
      hi, Option.bind_eq_bind, Option.bind_some, iff_true] <;> rfl

end IFC.Claims.OpMov_2
