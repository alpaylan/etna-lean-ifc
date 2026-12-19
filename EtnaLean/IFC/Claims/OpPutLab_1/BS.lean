import EtnaLean.IFC.Claims.OpPutLab_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpPutLab_1: bug soundness

On a member, st1's PC is not observable, and both states are at a `PutLab` whose target register
exists. The buggy table gives both new PCs the label `L`, so `propSSNI_smart` answers
`indist lab st1' st2' && …`, and `indist` of the two results is checked in its low-PC branch
(equal instruction memories and PCs, related stacks and registers). If it held, the PC indices
would be equal, so (equal instruction memories) both states ran the same `PutLab l r` and wrote
the same atom to the same register `r`. Each disjunct of `member` then breaks it:
- the PC indices differ: the new PCs `(j1 + 1, L)` and `(j2 + 1, L)` differ;
- the stacks are not related: the step leaves them unchanged;
- a register other than `r` differs, or the lengths differ (`regsDifferOutside_spec`): the step
  leaves the other registers and the lengths unchanged.
-/

namespace IFC.Claims.OpPutLab_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-! ## The blind predicate, unpacked -/

theorem putLabTarget_some {st : SState} {r : regId} (h : putLabTarget st = some r) :
    ∃ l, SState_instr_lookup st = some (.PutLab l r) ∧
      (registerContent (st_regs st) r).isSome = true := by
  unfold putLabTarget at h
  split at h
  · rename_i l r' hi
    split at h
    · rename_i hs; cases h; exact ⟨l, hi, hs⟩
    · cases h
  · cases h

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ l1 r1 l2 r2, SState_instr_lookup st1 = some (.PutLab l1 r1) ∧
      (registerContent (st_regs st1) r1).isSome = true ∧
      SState_instr_lookup st2 = some (.PutLab l2 r2) ∧
      (registerContent (st_regs st2) r2).isSome = true ∧
      is_low_SState st1 lab = false ∧ visibleDifferenceOutside lab r1 st1 st2 = true := by
  simp only [member] at h
  split at h
  · rename_i r1 r2 h1 h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨l1, hi1, hr1⟩ := putLabTarget_some h1
    obtain ⟨l2, hi2, hr2⟩ := putLabTarget_some h2
    exact ⟨l1, r1, l2, r2, hi1, hr1, hi2, hr2, h.1, h.2⟩
  · cases h

/-- `regsDifferOutside` (from index `k`): the lengths differ, or the lists have
distinguishable entries at a position other than `r`. -/
theorem regsDifferOutside_spec {lab : Label} {r : regId} {k : Int} {rs1 rs2 : regSet}
    (h : regsDifferOutside lab r k rs1 rs2 = true) :
    rs1.length ≠ rs2.length ∨ ∃ n : Nat, k + n ≠ r ∧ ∃ a1 a2, rs1[n]? = some a1 ∧
      rs2[n]? = some a2 ∧ indist_atom lab a1 a2 = false := by
  induction rs1 generalizing rs2 k with
  | nil => cases rs2 <;> simp_all [regsDifferOutside]
  | cons a1 rs1 ih =>
    cases rs2 with
    | nil => simp
    | cons a2 rs2 =>
      simp only [regsDifferOutside, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true'] at h
      rcases h with ⟨hk, ha⟩ | h
      · exact Or.inr ⟨0, by omega, a1, a2, rfl, rfl, ha⟩
      · rcases ih h with hl | ⟨n, hn, b1, b2, e1, e2, hb⟩
        · exact Or.inl (by simpa using hl)
        · exact Or.inr ⟨n + 1, by omega, b1, b2, by simpa using e1, by simpa using e2, hb⟩

/-- Writing register `r` keeps a distinguishing difference outside `r`. -/
theorem regs_not_indist_outside {lab : Label} {r : regId} {rs1 rs2 rs1' rs2' : regSet}
    {a1 a2 : Atom} (hd : regsDifferOutside lab r 0 rs1 rs2 = true)
    (u1 : registerUpdate rs1 r a1 = some rs1') (u2 : registerUpdate rs2 r a2 = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  cases hi : indist_list indist_atom lab rs1' rs2'
  · rfl
  exfalso
  rcases regsDifferOutside_spec hd with hl | ⟨n, hn, b1, b2, e1, e2, hb⟩
  · apply hl
    rw [← Lib.update_list_Z_length u1, ← Lib.update_list_Z_length u2]
    exact Lib.indist_list_length hi
  · have hn' : (n : Int) ≠ r := by omega
    have z1 := Lib.nth_error_Z_update u1 n
    have z2 := Lib.nth_error_Z_update u2 n
    simp only [hn', ite_false, Lib.nth_error_Z_eq, Int.natCast_nonneg, ite_true,
      Int.toNat_natCast] at z1 z2
    rw [e1] at z1; rw [e2] at z2
    have := Lib.indist_list_nth_error_Z_some (n := n) hi
      (by rw [Lib.nth_error_Z_eq]; simpa using z1) (by rw [Lib.nth_error_Z_eq]; simpa using z2)
    rw [hb] at this; cases this

/-- Writing an existing register succeeds. -/
theorem registerUpdate_some {r : regSet} {i : regId} (a : Atom)
    (h : (registerContent r i).isSome = true) : ∃ r', registerUpdate r i a = some r' :=
  Option.isSome_iff_exists.1 (by rw [registerUpdate_isSome]; exact h)

/-! ## BS -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, L1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, L2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨l1, r1, l2, r2, hi1, hr1, hi2, hr2, hhigh, hd⟩ := member_spec hm
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi1 hi2
  simp only [st_regs] at hr1 hr2
  simp only [is_low_SState, isLow, pc_lab, st_pc] at hhigh
  obtain ⟨rs1', u1⟩ := registerUpdate_some (Atm (Vlab l1) bot) hr1
  obtain ⟨rs2', u2⟩ := registerUpdate_some (Atm (Vlab l2) bot) hr2
  have hs1 : fstep IFC.Sb_OpPutLab_1.rules (St im1 μ1 (.ST s1) rs1 (PAtm j1 L1)) =
      some (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot)) := by
    rw [fstep_putLab_Sb hi1, putLabStep, u1]; rfl
  have hs2 : fstep IFC.Sb_OpPutLab_1.rules (St im2 μ2 (.ST s2) rs2 (PAtm j2 L2)) =
      some (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) := by
    rw [fstep_putLab_Sb hi2, putLabStep, u2]; rfl
  -- The two results are distinguishable.
  have hind' : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot))
      (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨him, _, hpc, hstk, hregs⟩ := Lib.indist_St_low h (Lib.flows_bot lab)
    simp only [PAtm.injEq, and_true] at hpc
    have hj : j1 = j2 := by omega
    subst him hj
    -- Same instruction memory and PC index: the same `PutLab l r` in both states.
    rw [hi1, Option.some.injEq, PutLab.injEq] at hi2
    obtain ⟨rfl, rfl⟩ := hi2
    simp only [visibleDifferenceOutside, st_pc, st_stack, st_regs, bne_self_eq_false,
      Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at hd
    rcases hd with hst | hrd
    · rw [Lib.indist_stack_iff, hstk] at hst; cases hst
    · rw [regs_not_indist_outside hrd u1 u2] at hregs; cases hregs
  apply hP
  simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, is_low_SState, isLow, st_pc, pc_lab,
    hhigh, Lib.flows_bot, hind', Bool.and_self, ite_true, Bool.false_and, Bool.false_eq_true,
    ite_false]

end IFC.Claims.OpPutLab_1
