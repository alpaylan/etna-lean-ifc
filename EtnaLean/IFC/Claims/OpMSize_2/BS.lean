import EtnaLean.IFC.Claims.OpMSize_2.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpMSize_2: bug soundness

On a member, both buggy steps run (`fstep_msize_of_msizeOperands`) and set the PC label to `L`,
which is observable. So `propSSNI_smart` answers `indist lab st1' st2' && …` in both of its
branches that matter (st1 observable; st1 hidden and both results observable). `indist` of the
results, read through its observable-PC branch, gives equal PC indices, hence the same
instruction and destination, indistinguishable stacks and registers (`results_indist`). Each
disjunct of `member` contradicts one of these: the destination holds the two distinguishable
`Vint n @ C` atoms (`atom_not_indist_of_frameMetaDiffers`, `regs_set_not_indist_at`), or a
register other than the destination differs (`regs_set_not_indist`), or the PC index or stack
differs (they are unchanged by the step).
-/

namespace IFC.Claims.OpMSize_2
open IFC Etna Instr Value Atom Ptr_atom SState

/-- `regsDifferExcept` names an index other than `d` (counted from `i`) where the lists differ
observably, or the lists have different lengths. -/
theorem regsDifferExcept_spec {lab : Label} {d : regId} :
    ∀ (i : Nat) (rs1 rs2 : regSet), regsDifferExcept lab d i rs1 rs2 = true →
      rs1.length ≠ rs2.length ∨
        ∃ k : Nat, ((i + k : Nat) : Int) ≠ d ∧ ∃ a b, rs1[k]? = some a ∧ rs2[k]? = some b ∧
          indist_atom lab a b = false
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
theorem regs_set_not_indist {lab : Label} {d : regId} {rs1 rs2 rs1' rs2' : regSet}
    {x1 x2 : Atom} (h : regsDifferExcept lab d 0 rs1 rs2 = true)
    (h1 : update_list_Z rs1 d x1 = some rs1') (h2 : update_list_Z rs2 d x2 = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  obtain ⟨hd, _, rfl⟩ := Lib.update_list_Z_some h1
  obtain ⟨_, _, rfl⟩ := Lib.update_list_Z_some h2
  cases hi : indist_list indist_atom lab (rs1.set d.toNat x1) (rs2.set d.toNat x2)
  · rfl
  · rcases regsDifferExcept_spec 0 rs1 rs2 h with hl | ⟨k, hk, a, b, ha, hb, hab⟩
    · exact absurd (by simpa using Lib.indist_list_length hi) hl
    · have hk' : d.toNat ≠ k := by omega
      have := Lib.indist_list_getElem? hi k
      rw [List.getElem?_set_ne hk', List.getElem?_set_ne hk', ha, hb] at this
      simp only [indist_option, hab] at this
      cases this

/-- Distinguishable atoms written at the same index make the lists distinguishable. -/
theorem regs_set_not_indist_at {lab : Label} {d : regId} {rs1 rs2 rs1' rs2' : regSet}
    {x1 x2 : Atom} (hx : indist_atom lab x1 x2 = false)
    (h1 : update_list_Z rs1 d x1 = some rs1') (h2 : update_list_Z rs2 d x2 = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  cases hi : indist_list indist_atom lab rs1' rs2'
  · rfl
  · have e1 : nth_error_Z rs1' d = some x1 := by rw [Lib.nth_error_Z_update h1]; simp
    have e2 : nth_error_Z rs2' d = some x2 := by rw [Lib.nth_error_Z_update h2]; simp
    rw [Lib.indist_list_nth_error_Z_some hi e1 e2] at hx
    cases hx

/-- Frames that differ visibly give distinguishable size atoms `Vint n @ C`. -/
theorem atom_not_indist_of_frameMetaDiffers {lab C1 C2 : Label} {n1 n2 : Nat}
    (h : frameMetaDiffers lab C1 n1 C2 n2 = true) :
    indist_atom lab (Atm (Vint n1) C1) (Atm (Vint n2) C2) = false := by
  cases hi : indist_atom lab (Atm (Vint n1) C1) (Atm (Vint n2) C2)
  · rfl
  · obtain ⟨rfl, hv⟩ := Lib.indist_atom_iff.1 hi
    simp only [frameMetaDiffers, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne,
      isLow] at h
    have hn : (n1 : Int) = n2 := by simpa using hv h.1
    exact absurd (by omega) h.2

/-- Indistinguishable buggy results (both at PC label `L`) of two enabled `MSize` steps: the
PC indices are equal, the stacks are indistinguishable, no register outside the destination
differs, and the pointed frames do not differ visibly. -/
theorem results_indist {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory}
    {s1 s2 : List StackFrame} {rs1 rs2 rs1' rs2' : regSet} {j1 j2 : Int} {LPC1 LPC2 : Label}
    {K1 C1 K2 C2 : Label} {n1 n2 : Nat} {d1 d2 : regId}
    (h1 : msizeOperands (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) = some (K1, C1, n1, d1))
    (h2 : msizeOperands (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) = some (K2, C2, n2, d2))
    (hu1 : update_list_Z rs1 d1 (Atm (Vint n1) C1) = some rs1')
    (hu2 : update_list_Z rs2 d2 (Atm (Vint n2) C2) = some rs2')
    (hind : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot))
      (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) = true) :
    j1 = j2 ∧ indist_list indist_stackFrame lab s1 s2 = true ∧
      regsDifferExcept lab d1 0 rs1 rs2 = false ∧ frameMetaDiffers lab C1 n1 C2 n2 = false := by
  obtain ⟨rfl, _, hpc, hst, hrg⟩ := Lib.indist_St_low hind (Lib.flows_bot lab)
  have hj : j1 = j2 := by injection hpc with hj; omega
  subst hj
  obtain ⟨r1, _, _, hi1, -⟩ := msizeOperands_some h1
  obtain ⟨r1', _, _, hi2, -⟩ := msizeOperands_some h2
  simp only [instr_lookup] at hi1 hi2
  rw [hi1, Option.some.injEq, Instr.MSize.injEq] at hi2
  obtain ⟨-, rfl⟩ := hi2
  refine ⟨rfl, hst, ?_, ?_⟩
  · cases h : regsDifferExcept lab d1 0 rs1 rs2
    · rfl
    · rw [regs_set_not_indist h hu1 hu2] at hrg; cases hrg
  · cases h : frameMetaDiffers lab C1 n1 C2 n2
    · rfl
    · rw [regs_set_not_indist_at (atom_not_indist_of_frameMetaDiffers h) hu1 hu2] at hrg
      cases hrg

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ hv hm hP
  simp only [member] at hm
  split at hm
  · rename_i K1 C1 n1 d1 K2 C2 n2 d2 h1 h2
    obtain ⟨rs1', hu1, hs1, -⟩ := fstep_msize_of_msizeOperands h1
    obtain ⟨rs2', hu2, hs2, -⟩ := fstep_msize_of_msizeOperands h2
    have hind : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot))
        (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) = false := by
      cases h : indist lab _ _
      · rfl
      obtain ⟨rfl, hst, hrg, hfm⟩ := results_indist h1 h2 hu1 hu2 h
      simp only [hfm, hiddenByPcDiffers, st_pc, st_stack, st_regs, Lib.indist_stack_iff, hst,
        hrg, bne_self_eq_false, Bool.not_true, Bool.or_false, Bool.and_false, ite_self] at hm
      cases hm
    apply hP
    have hv' : (indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
        (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) &&
        well_formed (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) &&
        well_formed (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2))) = true := hv
    cases hlow : flows LPC1 lab
    · simp only [propSSNI_smart, hv', ite_true, hs1, hs2, is_low_SState, st_pc, pc_lab, isLow,
        hlow, Lib.flows_bot, hind, Bool.false_and, Bool.false_eq_true, ite_false]
    · simp only [propSSNI_smart, hv', ite_true, hs1, hs2, is_low_SState, st_pc, pc_lab, isLow,
        hlow, hind, Bool.false_and]
  · cases hm

end IFC.Claims.OpMSize_2
