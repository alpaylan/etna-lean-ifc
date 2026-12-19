import EtnaLean.IFC.Claims.OpBNZ_1.Step
/-!
# IFC/OpBNZ_1: bug soundness

On a valid member both states run a `BNZ` on an integer register; the buggy rule lowers both new
PC labels to `L`, which every observer sees, so `propSSNI_smart` compares the stepped states
under an observable PC:
- (A) st1's PC is observable: then `indist` gives st2 the same PC and instruction memory, so the
  two runs execute the same `BNZ n` at the same index; the zero tests differ and `n ≠ 1`, so the
  targets `j + 1` and `j + n` differ, and `indist` of the results fails on the PCs;
- (B) st1's PC is hidden: `propSSNI_smart` takes its high→low branch with both results low, and
  `indist` of the results fails on the registers or the stack, which `BNZ` does not change.
-/

namespace IFC.Claims.OpBNZ_1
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

/-- Two `BNZ n` targets from the same index differ when the zero tests differ and `n ≠ 1`. -/
theorem bnzTarget_ne {j n m1 m2 : Int} (hn : (n != 1) = true)
    (hz : zeroTestsDiffer m1 m2 = true) : bnzTarget j n m1 ≠ bnzTarget j n m2 := by
  unfold zeroTestsDiffer at hz
  unfold bnzTarget
  simp only [bne_iff_ne, ne_eq] at hn
  cases h1 : (m1 == 0) <;> cases h2 : (m2 == 0) <;> simp only [h1, h2] at hz ⊢ <;>
    simp at hz ⊢ <;> omega

theorem flows_L_any (lab : Label) : isLow .L lab = true := by cases lab <;> rfl

/-- A PC labelled `L` is observable at every label. -/
theorem is_low_pc_L {lab : Label} {im μ σ r j} :
    is_low_SState (St im μ σ r (PAtm j .L)) lab = true :=
  flows_L_any lab

/-- `indist` from a PC labelled `L` is the low-PC conjunction. -/
theorem indist_of_pc_L {lab : Label} {im μ σ r j} {st2 : SState} :
    indist lab (St im μ σ r (PAtm j .L)) st2 =
      (indist_imem lab im (st_imem st2) && indist_mem lab μ (st_mem st2) &&
        (PAtm j .L == st_pc st2 && indist_stack lab σ (st_stack st2) &&
          indist_list indist_atom lab r (st_regs st2))) :=
  indist_of_low (st1 := St im μ σ r (PAtm j .L)) (flows_L_any lab)

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, st1, st2⟩ hv hm hP
  have hv' : (indist lab st1 st2 && well_formed st1 && well_formed st2) = true := hv
  obtain ⟨im1, μ1, σ1, r1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, r2, ⟨j2, LPC2⟩⟩ := st2
  simp only [member] at hm
  split at hm
  · rename_i n m1 k n2 m2 k2 h1 h2
    obtain ⟨rc1, hi1, hr1⟩ := bnzOnInt_eq_some h1
    obtain ⟨rc2, hi2, hr2⟩ := bnzOnInt_eq_some h2
    simp only [st_regs] at hr1 hr2
    apply hP
    simp only [propSSNI_smart, hv', ite_true, fstep_bnz_Sb hi1 hr1, fstep_bnz_Sb hi2 hr2]
    split at hm
    · -- (A) st1's PC is observable
      rename_i hlow
      simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨_, hn⟩, hz⟩ := hm
      simp only [Bool.and_eq_true] at hv'
      obtain ⟨him, hpc⟩ := indist_low_imem_pc hv'.1.1 hlow
      simp only [st_imem, st_pc] at him hpc
      cases him
      cases hpc
      simp only [SState_instr_lookup, st_imem, st_pc] at hi1 hi2
      rw [hi1] at hi2
      cases hi2
      have hne := bnzTarget_ne (j := j1) hn hz
      have hind : indist lab (St im1 μ1 σ1 r1 (PAtm (bnzTarget j1 n m1) .L))
          (St im1 μ2 σ2 r2 (PAtm (bnzTarget j1 n m2) .L)) = false := by
        rw [indist_of_pc_L]
        simp [st_pc, hne]
      simp only [hlow, ite_true, hind, Bool.false_and]
    · -- (B) st1's PC is hidden
      rename_i hhigh
      have hdiff : (indist_stack lab σ1 σ2 && indist_list indist_atom lab r1 r2) = false := by
        simp only [regsOrStackDistinguishable, st_regs, st_stack] at hm
        cases hs : indist_stack lab σ1 σ2 <;> cases hr : indist_list indist_atom lab r1 r2 <;>
          simp_all
      have hind : indist lab (St im1 μ1 σ1 r1 (PAtm (bnzTarget j1 n m1) .L))
          (St im2 μ2 σ2 r2 (PAtm (bnzTarget j2 n2 m2) .L)) = false := by
        rw [indist_of_pc_L]
        simp only [st_pc, st_stack, st_regs, Bool.and_assoc] at hdiff ⊢
        simp [hdiff]
      simp only [Bool.not_eq_true] at hhigh
      simp only [hhigh, is_low_pc_L, hind, Bool.false_and, ite_true,
        Bool.false_eq_true, ite_false]
  · cases hm

end IFC.Claims.OpBNZ_1
