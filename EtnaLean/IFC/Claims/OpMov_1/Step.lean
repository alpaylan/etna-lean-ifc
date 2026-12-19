import EtnaLean.IFC.Claims.OpMov_1.Pred
import EtnaLean.IFC.Lib.Lists
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpMov_1: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpMov_1.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the
result label of `Mov`: `L` (buggy, `BOT`) against the source atom's label `K` (base, `Lab1`); the
new PC label (`LabPC`) is the same. So on a state at `Mov r1 r2` with both registers present
(`movRegs`, from `Pred.lean`), the buggy step writes `v@L` into `r2` and keeps the PC label
(`fstep_Sb_mov`); the two tables step a state differently exactly when the source label is not
`L` (`fstep_Sb_eq_Sf_iff`). Also here, shared by BS and FS: b unpacked (`member_spec`,
`secretSourceDiffers_spec`, `hiddenPointerToHighStamp_spec`) and the second state's `Mov` at an
observable PC (`movRegs_of_indist_low`).
-/

namespace IFC.Claims.OpMov_1
open IFC Instr Value Atom Pointer Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpMov_1.rules st1, fstep IFC.Sb_OpMov_1.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_mov_Sb (K LPC : Label) :
    run_tmr IFC.Sb_OpMov_1.rules .OpMov #v[K] LPC = some (some .L, LPC) := rfl

theorem run_tmr_mov_Sf (K LPC : Label) :
    run_tmr IFC.Sf.rules .OpMov #v[K] LPC = some (some K, LPC) := rfl

/-- A `Mov r1 r2` whose source holds `v@K`, under a table whose `Mov` rule gives the result
label `rl` and keeps the PC label. -/
theorem fstep_mov {t : table} {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K rl : Label} {r1 r2 : regId} {v : Value}
    (hi : nth_error_Z im j = some (Mov r1 r2)) (hr : registerContent r r1 = some (Atm v K))
    (ht : run_tmr t .OpMov #v[K] LPC = some (some rl, LPC)) :
    fstep t (St im μ σ r (PAtm j LPC)) =
      (registerUpdate r r2 (Atm v rl)).map fun r' => St im μ σ r' (PAtm (j + 1) LPC) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
    Option.bind_eq_bind, Option.bind_some, hr, ht]
  cases registerUpdate r r2 (Atm v rl) <;> rfl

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

/-- `movRegs` unpacked. -/
theorem movRegs_spec {st : SState} {r1 r2 : regId} (h : movRegs st = some (r1, r2)) :
    SState_instr_lookup st = some (Mov r1 r2) ∧
      (∃ a, registerContent (st_regs st) r1 = some a) ∧
      ∃ b, registerContent (st_regs st) r2 = some b := by
  unfold movRegs at h
  split at h
  · rename_i s1 s2 hi
    split at h
    · rename_i a b ha hb
      cases h
      exact ⟨hi, ⟨a, ha⟩, ⟨b, hb⟩⟩
    · cases h
  · cases h

/-- At an enabled `Mov r1 r2`, the buggy step writes the source value with label `L` into `r2`
and keeps the PC label. -/
theorem fstep_Sb_mov {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} (h : movRegs (St im μ σ r (PAtm j LPC)) = some (r1, r2)) :
    ∃ v K r', registerContent r r1 = some (Atm v K) ∧
      update_list_Z r r2 (Atm v .L) = some r' ∧
      fstep IFC.Sb_OpMov_1.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) LPC)) := by
  obtain ⟨hi, ⟨⟨v, K⟩, hr⟩, ⟨b, hd⟩⟩ := movRegs_spec h
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi hr hd
  obtain ⟨r', hu⟩ := registerUpdate_some (Atm v .L) hd
  refine ⟨v, K, r', hr, hu, ?_⟩
  rw [fstep_mov hi hr (run_tmr_mov_Sb K LPC), hu]; rfl

/-- The state is at an enabled `Mov r1 r2` whose source label is not `L`: the buggy result label
`L` differs from the base one. -/
def movChanges (st : SState) : Bool :=
  match movRegs st with
  | some (r1, _) =>
    match registerContent (st_regs st) r1 with
    | some (Atm _ K) => K != .L
    | none => false
  | none => false

/-- The two tables step a state the same exactly off `movChanges`. -/
theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpMov_1.rules st = fstep IFC.Sf.rules st ↔ movChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none =>
    simp only [fstep, movChanges, movRegs, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case Mov r1 r2 =>
      cases hr : registerContent r r1 with
      | none =>
        simp only [fstep, movChanges, movRegs, SState_instr_lookup, instr_lookup, st_imem, st_pc,
          st_regs, hi, hr, Option.bind_eq_bind, Option.bind_some]
      | some a =>
        obtain ⟨v, K⟩ := a
        rw [fstep_mov hi hr (run_tmr_mov_Sb K LPC), fstep_mov hi hr (run_tmr_mov_Sf K LPC)]
        cases hd : registerContent r r2 with
        | none =>
          rw [registerUpdate_none _ hd, registerUpdate_none _ hd]
          simp only [movChanges, movRegs, SState_instr_lookup, instr_lookup, st_imem, st_pc,
            st_regs, hi, hr, hd, Option.map_none]
        | some b =>
          obtain ⟨r', hu⟩ := registerUpdate_some (Atm v .L) hd
          obtain ⟨r'', hu'⟩ := registerUpdate_some (Atm v K) hd
          rw [hu, hu']
          simp only [movChanges, movRegs, SState_instr_lookup, instr_lookup, st_imem, st_pc,
            st_regs, hi, hr, hd, Option.map_some, Option.some.injEq, SState.St.injEq, true_and,
            and_true, bne_eq_false_iff_eq]
          constructor
          · intro he
            have h1 := IFC.Lib.nth_error_Z_update hu r2
            have h2 := IFC.Lib.nth_error_Z_update hu' r2
            rw [he, h2] at h1
            simp only [ite_true, Option.some.injEq, Atom.Atm.injEq, true_and] at h1
            exact h1
          · rintro rfl
            rw [hu] at hu'
            cases hu'
            rfl
    all_goals simp only [fstep, movChanges, movRegs, SState_instr_lookup, instr_lookup, st_imem,
      st_pc, hi, Option.bind_eq_bind, Option.bind_some, iff_true] <;> rfl

/-! ## b unpacked -/

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ r1 r2, movRegs st1 = some (r1, r2) ∧
      (secretSourceDiffers lab st1 st2 r1 = true ∨ hiddenPointerToHighStamp st1 r1 = true ∨
        (is_low_SState st1 lab = true ∧ hiddenPointerToHighStamp st2 r1 = true)) := by
  simp only [member] at h
  split at h
  · rename_i r1 r2 hm
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    exact ⟨r1, r2, hm, by rcases h with (h | h) | h <;> simp_all⟩
  · cases h

theorem secretSourceDiffers_spec {lab : Label} {st1 st2 : SState} {r1 : regId}
    (h : secretSourceDiffers lab st1 st2 r1 = true) :
    ∃ v1 k v2 k2, flows (pc_lab (st_pc st1)) lab = true ∧
      registerContent (st_regs st1) r1 = some (Atm v1 k) ∧
      registerContent (st_regs st2) r1 = some (Atm v2 k2) ∧ flows k lab = false ∧ v1 ≠ v2 := by
  unfold secretSourceDiffers at h
  simp only [Bool.and_eq_true, is_low_SState, isLow] at h
  obtain ⟨hpc, h⟩ := h
  split at h
  · rename_i v1 k v2 k2 h1 h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
    exact ⟨v1, k, v2, k2, hpc, h1, h2, h.1, h.2⟩
  · cases h

theorem hiddenPointerToHighStamp_spec {st : SState} {r1 : regId}
    (h : hiddenPointerToHighStamp st r1 = true) :
    ∃ fp i k l f, registerContent (st_regs st) r1 = some (Atm (Vptr (Ptr fp i)) k) ∧
      flows (pc_lab (st_pc st)) l = true ∧ flows k l = false ∧
      f ∈ framesReachableFrom l st fp ∧ flows (Memory.stamp f) l = false := by
  unfold hiddenPointerToHighStamp at h
  split at h
  · rename_i fp i k hr
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨l, -, ⟨hpc, hk⟩, f, hf, hs⟩ := h
    exact ⟨fp, i, k, l, f, hr, hpc, hk, hf, hs⟩
  · cases h

/-- At an observable PC, an indistinguishable second state is at the same enabled `Mov`. -/
theorem movRegs_of_indist_low {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory}
    {s1 s2 : List StackFrame} {rs1 rs2 : regSet} {pc1 pc2 : Ptr_atom} {r1 r2 : regId}
    (hi : indist lab (St im1 μ1 (.ST s1) rs1 pc1) (St im2 μ2 (.ST s2) rs2 pc2) = true)
    (hl : flows (pc_lab pc1) lab = true)
    (hm : movRegs (St im1 μ1 (.ST s1) rs1 pc1) = some (r1, r2)) :
    movRegs (St im2 μ2 (.ST s2) rs2 pc2) = some (r1, r2) := by
  obtain ⟨rfl, -, rfl, -, hrs⟩ := Lib.indist_St_low hi hl
  have hlen := Lib.indist_list_length hrs
  obtain ⟨hi1, ⟨a, ha⟩, ⟨b, hb⟩⟩ := movRegs_spec hm
  simp only [st_regs, registerContent] at ha hb
  have ha1 := Lib.nth_error_Z_some_iff.1 ⟨a, ha⟩
  have hb1 := Lib.nth_error_Z_some_iff.1 ⟨b, hb⟩
  rw [hlen] at ha1 hb1
  obtain ⟨a', ha'⟩ := Lib.nth_error_Z_some_iff.2 ha1
  obtain ⟨b', hb'⟩ := Lib.nth_error_Z_some_iff.2 hb1
  simp only [SState_instr_lookup, st_imem, st_pc] at hi1
  simp only [movRegs, SState_instr_lookup, st_imem, st_pc, st_regs, hi1, registerContent, ha',
    hb']

end IFC.Claims.OpMov_1
