import EtnaLean.IFC.Claims.OpStore_5.Pred
import EtnaLean.IFC.Lib.Mem
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpStore_5: the `Store` step of both tables

The two tables differ only in the PC label of the `Store` rule (base: `LabPC`; buggy: `BOT`).
`storeEnabled` (from b) is exactly when the `Store` step succeeds (`fstep_Sb_of_storeEnabled`,
`fstep_Sf_of_storeEnabled`); otherwise both tables give the same answer
(`fstep_eq_of_storeEnabled_false`). Only the list and memory lemmas of `IFC.Lib` are used.
-/

namespace IFC.Claims.OpStore_5
open IFC IFC.Lib Value Atom Pointer Ptr_atom SState Instr

/-! ## `store` versus `load` -/

theorem store_of_load {m : memory} {p : Pointer} {old : Atom} (h : load m p = some old)
    (a : Atom) : ∃ m', store m p a = some m' := by
  obtain ⟨⟨i, s⟩, addr⟩ := p
  obtain ⟨lab, data, hf, hn⟩ := load_some h
  simp only at hf hn
  obtain ⟨h0, hlt⟩ := nth_error_Z_some_iff.1 ⟨_, hn⟩
  have hu : update_list_Z data addr a = some (data.set addr.toNat a) := by
    rw [update_list_Z_eq]; simp [h0]; omega
  rw [get_memframe_eq] at hf
  simp only at hf
  cases hfind : m.find s with
  | none => rw [hfind] at hf; cases hf
  | some l =>
    rw [hfind] at hf
    obtain ⟨hi0, hil⟩ := nth_error_Z_some_iff.1 ⟨_, hf⟩
    simp only [store, get_memframe_eq, hfind, hf, hu, Memory.upd_memframe]
    have hl' : update_list_Z l i (memframe.Fr lab (data.set addr.toNat a)) =
        some (l.set i.toNat (memframe.Fr lab (data.set addr.toNat a))) := by
      rw [update_list_Z_eq]; simp [hi0]; omega
    rw [hl']
    exact ⟨_, rfl⟩

theorem store_eq_none_of_load {m : memory} {p : Pointer} (h : load m p = none) (a : Atom) :
    store m p a = none := by
  cases hs : store m p a with
  | none => rfl
  | some m' =>
    obtain ⟨f, addr⟩ := p
    obtain ⟨lab, data, data', hf, hu, -⟩ := store_some hs
    simp only at hf hu
    obtain ⟨h0, hlt, -⟩ := update_list_Z_some hu
    obtain ⟨old, hold⟩ := (nth_error_Z_some_iff (l := data) (n := addr)).2 ⟨h0, by omega⟩
    simp only [load, hf, hold] at h
    cases h

/-! ## The `Store` rule of both tables -/

/-- The buggy `Store` rule: side condition `lp ⊔ pc ⊑ lf`, new PC label `L`. -/
theorem run_tmr_Sb_store (lp lf lv LPC : Label) :
    run_tmr Sb_OpStore_5.rules OpCode.OpStore #v[lp, lf, lv] LPC =
      if flows (join lp LPC) lf then some (some lv, .L) else none := by
  cases lp <;> cases lf <;> cases LPC <;> rfl

/-- The base `Store` rule: side condition `lp ⊔ pc ⊑ lf`, new PC label `pc`. -/
theorem run_tmr_Sf_store (lp lf lv LPC : Label) :
    run_tmr Sf.rules OpCode.OpStore #v[lp, lf, lv] LPC =
      if flows (join lp LPC) lf then some (some lv, LPC) else none := by
  cases lp <;> cases lf <;> cases LPC <;> rfl

/-! ## `storeEnabled` -/

theorem storeEnabled_some {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    (h : storeEnabled (St im μ σ r (PAtm j LPC)) = true) :
    ∃ r1 r2 p lp a lf old, nth_error_Z im j = some (Store r1 r2) ∧
      registerContent r r1 = some (Atm (Vptr p) lp) ∧ registerContent r r2 = some a ∧
      mlab μ p = some lf ∧ load μ p = some old ∧ flows (join lp LPC) lf = true := by
  unfold storeEnabled at h
  split at h
  · rename_i r1 r2 hi
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    split at h
    · rename_i p lp a h1 h2
      simp only [st_regs] at h1 h2
      split at h
      · rename_i lf old hl hld
        simp only [st_mem, st_pc, pc_lab] at hl hld h
        exact ⟨r1, r2, p, lp, a, lf, old, hi, h1, h2, hl, hld, h⟩
      · cases h
    · cases h
  · cases h

/-- The step of an enabled `Store` under the buggy table: the PC label becomes `L`. -/
theorem fstep_Sb_of_storeEnabled {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} (h : storeEnabled (St im μ σ r (PAtm j LPC)) = true) :
    ∃ μ', fstep Sb_OpStore_5.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ' σ r (PAtm (j + 1) .L)) ∧
      fstep Sf.rules (St im μ σ r (PAtm j LPC)) = some (St im μ' σ r (PAtm (j + 1) LPC)) := by
  obtain ⟨r1, r2, p, lp, ⟨v, lv⟩, lf, old, hi, h1, h2, hl, hld, hflow⟩ := storeEnabled_some h
  obtain ⟨μ', hs⟩ := store_of_load hld (Atm v lv)
  refine ⟨μ', ?_, ?_⟩ <;>
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl,
    Option.bind_eq_bind, Option.bind_some, run_tmr_Sb_store, run_tmr_Sf_store, hflow, ite_true, hs]

/-- Outside `storeEnabled`, both tables give the same step. -/
theorem fstep_eq_of_storeEnabled_false {st : SState} (h : storeEnabled st = false) :
    fstep Sb_OpStore_5.rules st = fstep Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some instr =>
  cases instr
  case Store r1 r2 =>
    simp only [storeEnabled, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem,
      pc_lab, hi] at h
    simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
      Option.bind_some]
    cases h1 : registerContent r r1 with
    | none => simp
    | some a1 =>
    obtain ⟨v1, lp⟩ := a1
    cases v1
    case Vptr p =>
      cases h2 : registerContent r r2 with
      | none => simp
      | some a2 =>
      obtain ⟨v, lv⟩ := a2
      cases hl : mlab μ p with
      | none => simp [hl]
      | some lf =>
      simp only [hl, Option.bind_some, run_tmr_Sb_store, run_tmr_Sf_store]
      cases hf : flows (join lp LPC) lf
      · simp
      · have hld : load μ p = none := by
          cases hld : load μ p with
          | none => rfl
          | some _ => simp [h1, h2, hl, hld, hf] at h
        simp [store_eq_none_of_load hld]
    all_goals simp
  all_goals
    simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
      Option.bind_some]
    all_goals rfl

end IFC.Claims.OpStore_5
