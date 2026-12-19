import EtnaLean.IFC.Claims.OpLoad_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpLoad_1: bug soundness

On a valid member, st1's PC is observable, so indistinguishability makes st2's instruction memory
and PC equal to st1's, and both states execute the same `Load r1 r2`. Both buggy steps run
(`fstep_load`): the destination `r2` exists in st1 and the register lists have equal lengths.
`propSSNI_smart` takes its "st1 low" branch and answers `indist lab st1' st2' && …`. The new PC
label `LPC ⊔ (K ⊔ C)` is observable, so `indist` would relate the registers; but `r2` now holds
`Atm v1 bot` and `Atm v2 bot` with `v1 ≠ v2`, which are distinguishable (`bot` flows to every
observer). Well-formedness is never needed.
-/

namespace IFC.Claims.OpLoad_1
open IFC Etna Instr Value Atom Ptr_atom SState

theorem loadOperands_some {st : SState} {r1 r2 : regId} (h : loadOperands st = some (r1, r2)) :
    SState_instr_lookup st = some (Load r1 r2) := by
  unfold loadOperands at h
  split at h
  · rename_i r1' r2' hi; cases h; exact hi
  · cases h

/-- `observableCellValue` names a pointer register, its loaded atom and its frame label, both
labels observable. -/
theorem observableCellValue_some {lab : Label} {st : SState} {r1 : regId} {v : Value}
    (h : observableCellValue lab st r1 = some v) :
    ∃ p K C Ll, registerContent (st_regs st) r1 = some (Atm (Vptr p) K) ∧
      load (st_mem st) p = some (Atm v Ll) ∧ mlab (st_mem st) p = some C ∧
      flows K lab = true ∧ flows C lab = true := by
  unfold observableCellValue at h
  split at h
  · rename_i p K hr
    split at h
    · rename_i C v' Ll hc hl
      split at h
      · rename_i hkc
        cases h
        simp only [isLow, Bool.and_eq_true] at hkc
        exact ⟨p, K, C, Ll, hr, hl, hc, hkc.1, hkc.2⟩
      · cases h
    · cases h
  · cases h

/-- Writing distinguishable atoms at the same index makes the register lists distinguishable. -/
theorem regs_update_not_indist {lab : Label} {d : regId} {rs1 rs2 rs1' rs2' : regSet}
    {x1 x2 : Atom} (hx : indist_atom lab x1 x2 = false)
    (h1 : registerUpdate rs1 d x1 = some rs1') (h2 : registerUpdate rs2 d x2 = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  cases hi : indist_list indist_atom lab rs1' rs2'
  · rfl
  · rw [Lib.indist_list_nth_error_Z_some hi (registerContent_update h1)
      (registerContent_update h2)] at hx
    cases hx

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ hv hm hP
  have hv' : (indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
      (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) &&
      well_formed (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) &&
      well_formed (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2))) = true := hv
  have hind0 := (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hv').1).1
  simp only [member] at hm
  split at hm
  · rename_i r1 r2 hlo
    simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨hlow, hreg⟩, hm⟩ := hm
    split at hm
    · rename_i v1 v2 hcv1 hcv2
      simp only [is_low_SState, st_pc, pc_lab, isLow] at hlow
      obtain ⟨rfl, -, hpc, -, hrs⟩ := Lib.indist_St_low hind0 hlow
      cases hpc
      have hi : nth_error_Z im1 j1 = some (Load r1 r2) := loadOperands_some hlo
      obtain ⟨p1, K1, C1, Ll1, hr1, hl1, hc1, hk1, hC1⟩ := observableCellValue_some hcv1
      obtain ⟨p2, K2, C2, Ll2, hr2, hl2, hc2, hk2, hC2⟩ := observableCellValue_some hcv2
      simp only [st_regs, st_mem, hasRegister] at hr1 hl1 hc1 hr2 hl2 hc2 hreg
      -- the destination exists in both states (equal register-list lengths)
      obtain ⟨b1, hd1⟩ := Option.isSome_iff_exists.1 hreg
      obtain ⟨h0, hlt⟩ := Lib.nth_error_Z_some_iff.1 ⟨b1, hd1⟩
      obtain ⟨b2, hd2⟩ := (Lib.nth_error_Z_some_iff (l := rs2) (n := r2)).2
        ⟨h0, by rw [← Lib.indist_list_length hrs]; exact hlt⟩
      obtain ⟨rs1', hu1⟩ := registerUpdate_some (Atm v1 bot) hd1
      obtain ⟨rs2', hu2⟩ := registerUpdate_some (Atm v2 bot) (r := rs2) hd2
      have hs1 := fstep_load (σ := .ST s1) hi hr1 hl1 hc1 (run_tmr_load_Sb K1 C1 Ll1 LPC1)
      have hs2 := fstep_load (σ := .ST s2) hi hr2 hl2 hc2 (run_tmr_load_Sb K2 C2 Ll2 LPC1)
      rw [hu1] at hs1
      rw [hu2] at hs2
      -- the results are distinguishable: the new PC is observable, and `r2` holds `v1@bot` and
      -- `v2@bot`
      have hind : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) (join LPC1 (join K1 C1))))
          (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) (join LPC1 (join K2 C2)))) = false := by
        cases h : indist lab _ _
        · rfl
        have hpcl : flows (join LPC1 (join K1 C1)) lab = true :=
          Lib.flows_join_of hlow (Lib.flows_join_of hk1 hC1)
        obtain ⟨-, -, -, -, hrg⟩ := Lib.indist_St_low h hpcl
        have hx : indist_atom lab (Atm v1 bot) (Atm v2 bot) = false := by
          cases hx : indist_atom lab (Atm v1 bot) (Atm v2 bot)
          · rfl
          · have := (Lib.indist_atom_iff.1 hx).2 (Lib.flows_bot lab)
            simp [this] at hm
        rw [regs_update_not_indist hx hu1 hu2] at hrg
        cases hrg
      apply hP
      simp only [propSSNI_smart, hv', ite_true, hs1, hs2, Option.map_some, is_low_SState, st_pc,
        pc_lab, isLow, hlow, hind, Bool.false_and]
    · cases hm
  · cases hm

end IFC.Claims.OpLoad_1
