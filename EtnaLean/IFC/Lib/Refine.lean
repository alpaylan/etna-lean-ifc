import EtnaLean.IFC.Lib.SSNI
/-!
# IFC correctness: tables that strengthen side conditions keep SSNI

`TableRefines t t'`: every rule of `t` has the same result and PC labels as the rule of `t'`, and
a side condition that implies the one of `t'`. Then a step of `fstep t` is a step of `fstep t'`
(`fstep_refine`), so `propSSNI_smart t` answers `some b` only where `propSSNI_smart t'` does
(`propSSNI_smart_refine`), and a table refining `default_table` never answers `some false`
(`ssni_smart_of_refines`).
-/

namespace IFC.Lib
open IFC Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- `r` has the results of `r'` and a stronger side condition. -/
def RuleRefines {n : Nat} (r r' : AllowModify n) : Prop :=
  r.labRes = r'.labRes ∧ r.labResPC = r'.labResPC ∧
    ∀ ev : LAB n → Label, eval_cond ev r.allow = true → eval_cond ev r'.allow = true

def TableRefines (t t' : table) : Prop := ∀ op, RuleRefines (t op) (t' op)

theorem RuleRefines.refl {n : Nat} (r : AllowModify n) : RuleRefines r r :=
  ⟨rfl, rfl, fun _ h => h⟩

theorem run_tmr_refines {t t' : table} (ht : TableRefines t t') (op : OpCode)
    (labs : Vector Label (labelCount op)) (pc : Label)
    (h : (run_tmr t op labs pc).isSome = true) : run_tmr t' op labs pc = run_tmr t op labs pc := by
  obtain ⟨h1, h2, h3⟩ := ht op
  simp only [run_tmr, apply_rule] at h ⊢
  cases hc : eval_cond (mk_eval_var labs pc) (t op).allow
  · rw [hc] at h; cases h
  · rw [h3 _ hc, h1, h2]

theorem run_tmr_refine {t t' : table} (ht : TableRefines t t') {op : OpCode}
    {labs : Vector Label (labelCount op)} {pc : Label} {r : Option Label × Label}
    (h : run_tmr t op labs pc = some r) : run_tmr t' op labs pc = some r :=
  (run_tmr_refines ht op labs pc (by rw [h]; rfl)).trans h

theorem fstep_refine {t t' : table} (ht : TableRefines t t') {st st' : SState}
    (h : fstep t st = some st') : fstep t' st = some st' := by
  obtain ⟨im, μ, ⟨s⟩, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi] at h
  | some instr =>
  cases instr
  all_goals
    simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
      Option.bind_some] at h ⊢
    repeat' (first
      | (obtain ⟨_, _, h⟩ := h)
      | (split at h <;> (try simp only [Option.bind_eq_some_iff] at h)))
  all_goals (try (cases h; done))
  all_goals
    have hrt := ‹run_tmr t _ _ _ = some _›
    have hrt' := run_tmr_refine ht hrt
    clear ht
    simp only [*, Option.bind_some]

theorem propSSNI_smart_refine {t t' : table} (ht : TableRefines t t') {v : Variation SState}
    {b : Bool} (h : propSSNI_smart t v = some b) : propSSNI_smart t' v = some b := by
  obtain ⟨lab, st1, st2⟩ := v
  unfold propSSNI_smart at h ⊢
  simp only at h ⊢
  split at h
  · rename_i hpre
    rw [ite_eq_left hpre]
    split at h
    · rename_i st1' hs1
      rw [fstep_refine ht hs1]
      simp only
      split at h
      · rename_i hl
        rw [ite_eq_left hl]
        split at h
        · rename_i st2' hs2
          rw [fstep_refine ht hs2]
          exact h
        · cases h
      · rename_i hl
        rw [ite_eq_right hl]
        split at h
        · rename_i hl'
          rw [ite_eq_left hl']
          split at h
          · rename_i st2' hs2
            rw [fstep_refine ht hs2]
            exact h
          · cases h
        · rename_i hl'
          rw [ite_eq_right hl']
          exact h
    · cases h
  · cases h

/-- A table whose rules strengthen the side conditions of `default_table`, with the same result
and PC labels, satisfies SSNI_smart. -/
theorem ssni_smart_of_refines {t : table} (ht : TableRefines t default_table)
    (v : Variation SState) : propSSNI_smart t v ≠ some false :=
  fun h => ssni_smart_correct v (propSSNI_smart_refine ht h)

end IFC.Lib
