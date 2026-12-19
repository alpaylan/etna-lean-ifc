import EtnaLean.IFC.Claims.OpBNZ_3.Step
/-!
# IFC/OpBNZ_3: bug soundness

On a valid member, st1's PC is observable, so `indist` gives st2 the same PC and instruction
memory, hence the same `BNZ n r`. The buggy rule keeps both PC labels at the (observable) input
PC label, while the targets `j + 1` and `j + n` differ (the test values disagree on zero-ness and
`n ≠ 1`), so `indist` of the results fails on PC equality.
-/

namespace IFC.Claims.OpBNZ_3
open IFC Etna Instr Value Atom Ptr_atom SState

theorem bnzTarget_ne {j n m1 m2 : Int} (hn : n ≠ 1) (hz : ((m1 == 0) != (m2 == 0)) = true) :
    bnzTarget j n m1 ≠ bnzTarget j n m2 := by
  unfold bnzTarget
  cases h1 : (m1 == 0) <;> cases h2 : (m2 == 0) <;> simp_all <;> omega

/-- `intReg` names the integer in a register. -/
theorem intReg_eq_some {st : SState} {r : regId} {m : Int} {k : Label}
    (h : intReg st r = some (m, k)) : registerContent (st_regs st) r = some (Atm (Vint m) k) := by
  unfold intReg at h
  split at h
  · cases h; assumption
  · cases h

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, st1, st2⟩ hv hm hP
  obtain ⟨im1, μ1, σ1, r1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, r2, ⟨j2, LPC2⟩⟩ := st2
  have hv' : (indist lab (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) (St im2 μ2 σ2 r2 (PAtm j2 LPC2)) &&
      well_formed (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) &&
      well_formed (St im2 μ2 σ2 r2 (PAtm j2 LPC2))) = true := hv
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨hlow, hm⟩ := hm
  simp only [is_low_SState, st_pc, pc_lab, isLow] at hlow
  split at hm
  · rename_i n ra hi
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
    obtain ⟨hn, hs⟩ := hm
    unfold secretBranchDiffers at hs
    split at hs
    · rename_i m1 k m2 k2 h1 h2
      simp only [Bool.and_eq_true] at hs
      obtain ⟨_, hz⟩ := hs
      have hr1 := intReg_eq_some h1
      have hr2 := intReg_eq_some h2
      simp only [st_regs] at hr1 hr2
      -- `indist` of the inputs: same instruction memory and PC
      have hind := hv'
      simp only [Bool.and_eq_true] at hind
      obtain ⟨⟨hind, _⟩, _⟩ := hind
      simp only [indist, st_imem, st_mem, st_pc, pc_lab, st_stack, st_regs, isLow, hlow,
        Bool.true_or, ite_true, Bool.and_eq_true, indist_imem, beq_iff_eq,
        Ptr_atom.PAtm.injEq] at hind
      obtain ⟨⟨rfl, _⟩, ⟨⟨rfl, rfl⟩, _⟩, _⟩ := hind
      have hi2 : SState_instr_lookup (St im1 μ2 σ2 r2 (PAtm j1 LPC1)) = some (BNZ n ra) := hi
      have hres : indist lab (St im1 μ1 σ1 r1 (PAtm (bnzTarget j1 n m1) LPC1))
          (St im1 μ2 σ2 r2 (PAtm (bnzTarget j1 n m2) LPC1)) = false := by
        have hpc : (PAtm (bnzTarget j1 n m1) LPC1 == PAtm (bnzTarget j1 n m2) LPC1) = false := by
          simp [bnzTarget_ne hn hz]
        simp only [indist, st_imem, st_mem, st_pc, pc_lab, st_stack, st_regs, isLow, hlow,
          Bool.true_or, ite_true, hpc, Bool.false_and, Bool.and_false]
      apply hP
      simp only [propSSNI_smart, hv', ite_true, fstep_bnz_Sb hi hr1, fstep_bnz_Sb hi2 hr2,
        is_low_SState, st_pc, pc_lab, isLow, hlow, hres, Bool.false_and]
    · cases hs
  · cases hm

end IFC.Claims.OpBNZ_3
