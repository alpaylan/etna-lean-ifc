import EtnaLean.IFC.Claims.OpMSize_4.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpMSize_4: bug soundness

On a valid member, both buggy steps run (`fstep_msize_of_msizeOperands`) and set the PC label to
the observable pointer label `K`. So `propSSNI_smart` takes its "high → low, both low" branch and
answers `indist lab st1' st2' && …`, and `indist` fails: the PCs are now observable, and the
results differ in the PC (address or label), the stack, or a register other than the
destination (`regs_set_not_indist`). For the last case, the results' `indist` gives equal imems
and PC addresses, so both states run the same `MSize` and write the same destination.
-/

namespace IFC.Claims.OpMSize_4
open IFC Etna Instr Value Atom Ptr_atom SState

/-- `regsDifferExcept` names an index other than `d` (counted from `i`) where the lists differ
observably, or the lists have different lengths. -/
theorem regsDifferExcept_spec {obs : Label} {d : Int} :
    ∀ (i : Int) (rs1 rs2 : List Atom), regsDifferExcept obs d i rs1 rs2 = true →
      rs1.length ≠ rs2.length ∨
        ∃ k : Nat, i + k ≠ d ∧ ∃ a b, rs1[k]? = some a ∧ rs2[k]? = some b ∧
          indist_atom obs a b = false
  | _, [], [], h => by simp [regsDifferExcept] at h
  | i, a :: as, b :: bs, h => by
    simp only [regsDifferExcept, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at h
    rcases h with ⟨hne, hab⟩ | h
    · exact Or.inr ⟨0, by simpa using hne, a, b, rfl, rfl, hab⟩
    · rcases regsDifferExcept_spec (i + 1) as bs h with hl | ⟨k, hk, a', b', h1, h2, h3⟩
      · exact Or.inl (by simpa using hl)
      · exact Or.inr ⟨k + 1, by omega, a', b', by simpa using h1, by simpa using h2, h3⟩
  | _, [], _ :: _, _ => Or.inl (by simp)
  | _, _ :: _, [], _ => Or.inl (by simp)

/-- A difference outside `d` survives writing `d` in both lists. -/
theorem regs_set_not_indist {obs : Label} {d : Int} {rs1 rs2 rs1' rs2' : List Atom}
    {x1 x2 : Atom} (h : regsDifferExcept obs d 0 rs1 rs2 = true)
    (h1 : update_list_Z rs1 d x1 = some rs1') (h2 : update_list_Z rs2 d x2 = some rs2') :
    indist_list indist_atom obs rs1' rs2' = false := by
  obtain ⟨hd, _, rfl⟩ := Lib.update_list_Z_some h1
  obtain ⟨_, _, rfl⟩ := Lib.update_list_Z_some h2
  cases hi : indist_list indist_atom obs (rs1.set d.toNat x1) (rs2.set d.toNat x2)
  · rfl
  · rcases regsDifferExcept_spec 0 rs1 rs2 h with hl | ⟨k, hk, a, b, ha, hb, hab⟩
    · exact absurd (by simpa using Lib.indist_list_length hi) hl
    · have hk' : d.toNat ≠ k := by omega
      have := Lib.indist_list_getElem? hi k
      rw [List.getElem?_set_ne hk', List.getElem?_set_ne hk', ha, hb] at this
      simp only [indist_option, hab] at this
      cases this

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ hv hm hP
  simp only [member, Bool.and_eq_true, Bool.not_eq_true', st_pc, pc_lab, isLow] at hm
  obtain ⟨hhigh, hm⟩ := hm
  split at hm
  · rename_i k1 k2 r h1 h2 h3
    obtain ⟨d1, C1, n1, ho1, hk1, hd1⟩ := msizeOperands_of_msizeLowPtrLabel h1
    obtain ⟨d2, C2, n2, ho2, hk2, -⟩ := msizeOperands_of_msizeLowPtrLabel h2
    rw [h3, Option.some.injEq] at hd1
    subst hd1
    obtain ⟨rs1', hu1, hs1, -⟩ := fstep_msize_of_msizeOperands ho1
    obtain ⟨rs2', hu2, hs2, -⟩ := fstep_msize_of_msizeOperands ho2
    obtain ⟨_, _, _, hi1, -⟩ := msizeOperands_some ho1
    obtain ⟨_, _, _, hi2, -⟩ := msizeOperands_some ho2
    -- the results are distinguishable: their PCs are observable, and `observablyApart` names a
    -- failing conjunct of `indist`'s observable-PC branch
    have hind : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) k1))
        (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) k2)) = false := by
      cases h : indist lab _ _
      · rfl
      obtain ⟨him, _, hpc, hst, hrg⟩ := Lib.indist_St_low h hk1
      simp only [observablyApart, pcAddr, st_pc, st_stack, st_regs, Bool.or_eq_true,
        bne_iff_ne, ne_eq, Bool.not_eq_true'] at hm
      injection hpc with hj hk
      rcases hm with ((hj' | hk') | hs) | hr
      · omega
      · exact absurd hk hk'
      · rw [Lib.indist_stack_iff, hst] at hs; cases hs
      · -- same imem and PC address: both states run the same `MSize`, so `d2 = d1`
        have hj12 : j1 = j2 := by omega
        subst him hj12
        simp only [instr_lookup] at hi1 hi2
        rw [hi1, Option.some.injEq, Instr.MSize.injEq] at hi2
        obtain ⟨-, rfl⟩ := hi2
        rw [regs_set_not_indist hr hu1 hu2] at hrg; cases hrg
    apply hP
    have hv' : (indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
        (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) &&
        well_formed (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) &&
        well_formed (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2))) = true := hv
    simp only [propSSNI_smart, hv', ite_true, hs1, hs2, is_low_SState, st_pc, pc_lab, isLow,
      hhigh, hk1, hk2, hind, Bool.false_and, Bool.false_eq_true, ite_false]
  · cases hm

end IFC.Claims.OpMSize_4
