import EtnaLean.IFC.Claims.OpBCall_6.Step
/-!
# IFC/OpBCall_6: bug soundness

`Valid x → member x = true → ¬ P x`. A member has st1 at an observable PC and both states at a
`BCall r1 r2 _` with integer targets in `r1` that differ, and label values in `r2`. Under the
buggy table both calls step (the side condition is `TRUE`) and keep the old PC label, so st1's
result still has an observable PC. `propSSNI_smart` takes the "st1 low" branch and answers
`some (indist lab st1' st2' && …)`. With st1''s PC observable, `indist` needs equal PCs, but the
PCs are `PAtm a1 LPC1` and `PAtm a2 LPC2` with `a1 ≠ a2`, so the answer is `some false`.
Validity is used only for the precondition `if` of `propSSNI_smart`.
-/

namespace IFC.Claims.OpBCall_6
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

theorem regInt_some {st : SState} {r : regId} {a : Int} {l : Label}
    (h : regInt st r = some (a, l)) :
    registerContent (st_regs st) r = some (Atm (Vint a) l) := by
  unfold regInt at h
  split at h
  · cases h; assumption
  · cases h

theorem regIsLab_true {st : SState} {r : regId} (h : regIsLab st r = true) :
    ∃ B K, registerContent (st_regs st) r = some (Atm (Vlab B) K) := by
  unfold regIsLab at h
  split at h
  · rename_i B K hc; exact ⟨B, K, hc⟩
  · cases h

/-- What `highCallTargetsDiffer` says about the two states. -/
theorem highCallTargetsDiffer_true {lab : Label} {st1 st2 : SState}
    (h : highCallTargetsDiffer lab st1 st2 = true) :
    ∃ r1 r2 r3 r3' a1 a2 l1 l2 B1 K1 B2 K2,
      SState_instr_lookup st1 = some (BCall r1 r2 r3) ∧
      SState_instr_lookup st2 = some (BCall r1 r2 r3') ∧
      registerContent (st_regs st1) r1 = some (Atm (Vint a1) l1) ∧
      registerContent (st_regs st2) r1 = some (Atm (Vint a2) l2) ∧
      registerContent (st_regs st1) r2 = some (Atm (Vlab B1) K1) ∧
      registerContent (st_regs st2) r2 = some (Atm (Vlab B2) K2) ∧ a1 ≠ a2 ∧
      flows l1 lab = false := by
  unfold highCallTargetsDiffer at h
  split at h
  · rename_i r1 r2 r3 r1' r2' r3' hi1 hi2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hl1⟩, hl2⟩, h⟩ := h
    split at h
    · rename_i a1 l1 a2 l2 hr1 hr2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨B1, K1, hk1⟩ := regIsLab_true hl1
      obtain ⟨B2, K2, hk2⟩ := regIsLab_true hl2
      exact ⟨r1, r2, r3, r3', a1, a2, l1, l2, B1, K1, B2, K2, hi1, hi2, regInt_some hr1,
        regInt_some hr2, hk1, hk2, h.2, by simpa using h.1⟩
    · cases h
  · cases h

/-- Two `BCall` results, the first at an observable PC, are distinguishable when the targets
differ. -/
theorem indist_bcallState_false {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory} {σ1 σ2 : Stack}
    {regs1 regs2 : regSet} {j1 j2 : Int} {LPC1 LPC2 : Label} {r1 r2 : regId}
    {a1 a2 : Int} {B1 B2 K1 K2 : Label} (hl : flows LPC1 lab = true) (hd : a1 ≠ a2) :
    indist lab (bcallState im1 μ1 σ1 regs1 j1 LPC1 r1 a1 B1 K1 LPC1)
      (bcallState im2 μ2 σ2 regs2 j2 LPC2 r2 a2 B2 K2 LPC2) = false := by
  simp [indist, bcallState, st_imem, st_mem, st_pc, st_stack, st_regs, pc_lab, hl, hd]

/-- **BS, PROVED.** -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨hlow, hm⟩ := hm
  obtain ⟨r1, r2, r3, r3', a1, a2, l1, l2, B1, K1, B2, K2, hi1, hi2, hr1, hq1, hk1, hk2, hd, _⟩ :=
    highCallTargetsDiffer_true hm
  obtain ⟨im1, μ1, σ1, regs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, regs2, ⟨j2, LPC2⟩⟩ := st2
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi1 hi2 hr1 hk1 hq1 hk2
  simp only [is_low_SState, st_pc, pc_lab] at hlow
  have hind := indist_bcallState_false (im1 := im1) (im2 := im2) (μ1 := μ1) (μ2 := μ2)
    (σ1 := σ1) (σ2 := σ2) (regs1 := regs1) (regs2 := regs2) (j1 := j1) (j2 := j2)
    (LPC2 := LPC2) (r1 := r3) (r2 := r3') (B1 := B1) (B2 := B2) (K1 := K1) (K2 := K2) hlow hd
  simp only [Valid, validB] at hv
  simp only [P, Etna.Holds, propSSNI_smart, hv, ite_true, fstep_Sb_BCall hi1 hr1 hk1,
    fstep_Sb_BCall hi2 hq1 hk2, is_low_SState, st_pc, pc_lab, hlow]
  simp [hind]

end IFC.Claims.OpBCall_6
