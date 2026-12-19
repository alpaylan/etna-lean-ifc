import EtnaLean.IFC.Claims.OpLoad_2.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpLoad_2: bug soundness

On a valid member, both buggy steps run (`fstep_load_of_loadOperands`) and set the PC label to
`bot`, which is observable. So `propSSNI_smart` answers `indist lab st1' st2' && …` (from an
observable PC, or from a hidden PC whose step and the second state's step both become
observable), and `indist` fails: the results' PCs are observable, so `indist` compares the PC
indices and the registers. Either the PC indices differ, or (equal indices, so the same
instruction and the same destination `r2`) a register other than `r2` differs observably and
survives the update (`regs_set_not_indist`), or `r2` holds the two distinguishable loaded atoms
(`regs_set_not_indist_at`).
-/

namespace IFC.Claims.OpLoad_2
open IFC Etna Instr Value Atom Ptr_atom SState

/-- `regsDifferOutside` names an index other than `d` (counted from `i`) where both lists have
atoms that differ observably. -/
theorem regsDifferOutside_spec {lab : Label} {d : Int} :
    ∀ (i : Int) (rs1 rs2 : List Atom), regsDifferOutside lab d i rs1 rs2 = true →
      ∃ k : Nat, i + k ≠ d ∧ ∃ a b, rs1[k]? = some a ∧ rs2[k]? = some b ∧
        indist_atom lab a b = false
  | i, a :: as, b :: bs, h => by
    simp only [regsDifferOutside, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at h
    rcases h with ⟨hne, hab⟩ | h
    · exact ⟨0, by simpa using hne, a, b, rfl, rfl, hab⟩
    · obtain ⟨k, hk, a', b', h1, h2, h3⟩ := regsDifferOutside_spec (i + 1) as bs h
      exact ⟨k + 1, by omega, a', b', by simpa using h1, by simpa using h2, h3⟩
  | _, [], _, h => by simp [regsDifferOutside] at h
  | _, _ :: _, [], h => by simp [regsDifferOutside] at h

/-- A difference outside `d` survives writing `d` in both lists. -/
theorem regs_set_not_indist {lab : Label} {d : Int} {rs1 rs2 rs1' rs2' : List Atom}
    {x1 x2 : Atom} (h : regsDifferOutside lab d 0 rs1 rs2 = true)
    (h1 : update_list_Z rs1 d x1 = some rs1') (h2 : update_list_Z rs2 d x2 = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  obtain ⟨hd, _, rfl⟩ := Lib.update_list_Z_some h1
  obtain ⟨_, _, rfl⟩ := Lib.update_list_Z_some h2
  cases hi : indist_list indist_atom lab (rs1.set d.toNat x1) (rs2.set d.toNat x2)
  · rfl
  · obtain ⟨k, hk, a, b, ha, hb, hab⟩ := regsDifferOutside_spec 0 rs1 rs2 h
    have hk' : d.toNat ≠ k := by omega
    have := Lib.indist_list_getElem? hi k
    rw [List.getElem?_set_ne hk', List.getElem?_set_ne hk', ha, hb] at this
    simp only [indist_option, hab] at this
    cases this

/-- Distinguishable atoms written at the same index make the lists distinguishable. -/
theorem regs_set_not_indist_at {lab : Label} {d : Int} {rs1 rs2 rs1' rs2' : List Atom}
    {x1 x2 : Atom} (hx : indist_atom lab x1 x2 = false)
    (h1 : update_list_Z rs1 d x1 = some rs1') (h2 : update_list_Z rs2 d x2 = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  cases hi : indist_list indist_atom lab rs1' rs2'
  · rfl
  · have e1 : nth_error_Z rs1' d = some x1 := by rw [Lib.nth_error_Z_update h1]; simp
    have e2 : nth_error_Z rs2' d = some x2 := by rw [Lib.nth_error_Z_update h2]; simp
    rw [Lib.indist_list_nth_error_Z_some hi e1 e2] at hx
    cases hx

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ hv hm hP
  have hv' : (indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
      (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) &&
      well_formed (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) &&
      well_formed (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2))) = true := hv
  have him : im1 = im2 := by
    simp only [Bool.and_eq_true] at hv'
    exact (Lib.indist_St.1 hv'.1.1).1
  simp only [member] at hm
  split at hm
  · rename_i K1 C1 a1 d1 K2 C2 a2 d2 h1 h2
    -- what the member says, uniformly: the PC indices, a register outside `d1`, or the cells
    have hdiff : j1 ≠ j2 ∨ regsDifferOutside lab d1 0 rs1 rs2 = true ∨
        indist_atom lab a1 a2 = false := by
      split at hm
      · simp only [secretCellRead, Bool.and_eq_true, Bool.not_eq_true'] at hm
        exact Or.inr (Or.inr hm.2)
      · simp only [secretStatesDiffer, st_pc, st_regs, Bool.or_eq_true, bne_iff_ne, ne_eq,
          Bool.not_eq_true'] at hm
        rcases hm with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    obtain ⟨r1, rs1', hi1, hu1, hs1, -⟩ := fstep_load_of_loadOperands h1
    obtain ⟨r1', rs2', hi2, hu2, hs2, -⟩ := fstep_load_of_loadOperands h2
    -- the results are distinguishable: both PCs are `bot`, so `indist` compares indices and
    -- registers
    have hind : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot))
        (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) = false := by
      cases h : indist lab _ _
      · rfl
      obtain ⟨_, _, hpc, _, hrg⟩ := Lib.indist_St_low h (Lib.flows_bot lab)
      injection hpc with hj
      have hj' : j1 = j2 := by omega
      subst hj'
      rw [← him, hi1] at hi2
      injection hi2 with hd
      injection hd with _ hd
      subst hd
      rcases hdiff with hne | hr | ha
      · exact absurd rfl hne
      · rw [regs_set_not_indist hr hu1 hu2] at hrg; cases hrg
      · rw [regs_set_not_indist_at ha hu1 hu2] at hrg; cases hrg
    apply hP
    have hb : isLow bot lab = true := Lib.flows_bot lab
    cases hl : isLow LPC1 lab <;>
      simp only [propSSNI_smart, hv', ite_true, hs1, hs2, is_low_SState, st_pc, pc_lab, hl, hb,
        hind, Bool.false_and, Bool.false_eq_true, ite_false]
  · cases hm

end IFC.Claims.OpLoad_2
