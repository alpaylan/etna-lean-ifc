import EtnaLean.IFC.Claims.OpJump_2.Step
/-!
# IFC/OpJump_2: bug soundness

On a valid member st1's PC is observable, so `indist` gives st2 the same PC and instruction
memory: both states run the same `Jump r`. The buggy rule keeps the PC label, so both results
have the old (observable) PC label and the two integer targets as addresses; these differ, and
`indist` of the results fails on the PCs. Well-formedness of the results is never needed.
-/

namespace IFC.Claims.OpJump_2
open IFC Instr Value Atom Ptr_atom SState

/-- Under an observable first PC, `indist` is the low-PC conjunction. -/
theorem indist_of_low {lab : Label} {st1 st2 : SState}
    (hl : isLow (pc_lab (st_pc st1)) lab = true) :
    indist lab st1 st2 = (indist_imem lab (st_imem st1) (st_imem st2) &&
      indist_mem lab (st_mem st1) (st_mem st2) &&
      (st_pc st1 == st_pc st2 && indist_stack lab (st_stack st1) (st_stack st2) &&
        indist_list indist_atom lab (st_regs st1) (st_regs st2))) := by
  simp only [indist, hl, Bool.true_or, ite_true]

/-- Indistinguishable states with an observable first PC have the same instruction memory and
PC. -/
theorem indist_low_imem_pc {lab : Label} {st1 st2 : SState} (h : indist lab st1 st2 = true)
    (hl : isLow (pc_lab (st_pc st1)) lab = true) :
    st_imem st1 = st_imem st2 ∧ st_pc st1 = st_pc st2 := by
  rw [indist_of_low hl] at h
  simp only [indist_imem, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.2.1.1⟩

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, st1, st2⟩ hv hm hP
  have hv' : (indist lab st1 st2 && well_formed st1 && well_formed st2) = true := hv
  simp only [member, secretJumpTargetsDiffer, Bool.and_eq_true] at hm
  obtain ⟨hlow, hm⟩ := hm
  split at hm
  · rename_i ra hj
    split at hm
    · rename_i a1 l1 a2 l2 h1 h2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
      have hne : a1 ≠ a2 := hm.2
      have hi1 := jumpReg_eq_some hj
      have hr1 := intReg_eq_some h1
      have hr2 := intReg_eq_some h2
      simp only [Bool.and_eq_true] at hv'
      obtain ⟨him, hpc⟩ := indist_low_imem_pc hv'.1.1 hlow
      obtain ⟨im1, μ1, σ1, r1, ⟨j1, LPC1⟩⟩ := st1
      obtain ⟨im2, μ2, σ2, r2, ⟨j2, LPC2⟩⟩ := st2
      simp only [st_imem, st_pc] at him hpc
      cases him
      simp only [Ptr_atom.PAtm.injEq] at hpc
      obtain ⟨rfl, rfl⟩ := hpc
      have hi2 : SState_instr_lookup (St im1 μ2 σ2 r2 (PAtm j1 LPC1)) = some (Jump ra) := hi1
      simp only [st_regs] at hr1 hr2
      apply hP
      have hind : indist lab (St im1 μ1 σ1 r1 (PAtm a1 LPC1))
          (St im1 μ2 σ2 r2 (PAtm a2 LPC1)) = false := by
        rw [indist_of_low (st1 := St im1 μ1 σ1 r1 (PAtm a1 LPC1)) hlow]
        simp [st_pc, hne]
      simp only [propSSNI_smart, Bool.and_eq_true, hv'.1.1, hv'.1.2, hv'.2, and_self, ite_true,
        fstep_jump_Sb hi1 hr1, fstep_jump_Sb hi2 hr2, is_low_SState, st_pc, pc_lab]
      simp only [st_pc, pc_lab] at hlow
      simp only [hlow, ite_true, hind, Bool.false_and]
    · cases hm
  · cases hm

end IFC.Claims.OpJump_2
