import EtnaLean.IFC.Claims.OpPut_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpPut_1: bug soundness

On a member, st1's PC is not observable, and both states are at a `Put` whose destination
register exists. The buggy table gives both new PCs the label `L`, so `propSSNI_smart` answers
`indist lab st1' st2' && …`, and `indist` of the two results is checked in its low-PC branch
(equal instruction memories, equal PCs, related stacks and registers). Each disjunct of
`visibleDifference` breaks it:
- the PC indices differ: the new PCs `(j1 + 1, L)` and `(j2 + 1, L)` differ;
- the stacks are not related: the step leaves them unchanged;
- a register other than st1's destination differs, or the lengths differ
  (`regsDifferOutside_spec`): since the instruction memories and (now) the PC indices are equal,
  st2 runs the same `Put x r`, and the update at `r` leaves the other registers and the lengths
  unchanged (`regs_not_indist_outside`).
-/

namespace IFC.Claims.OpPut_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-! ## The blind predicate, unpacked -/

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ x1 r1 x2 r2, SState_instr_lookup st1 = some (.Put x1 r1) ∧
      SState_instr_lookup st2 = some (.Put x2 r2) ∧
      flows (pc_lab (st_pc st1)) lab = false ∧
      (registerContent (st_regs st1) r1).isSome = true ∧
      (registerContent (st_regs st2) r2).isSome = true ∧
      ((st_pc st1).1 != (st_pc st2).1 ||
        !indist_stack lab (st_stack st1) (st_stack st2) ||
        regsDifferOutside lab r1 0 (st_regs st1) (st_regs st2)) = true := by
  simp only [member, Bool.and_eq_true, Bool.not_eq_true', is_low_SState, isLow] at h
  obtain ⟨⟨⟨hh, h1⟩, h2⟩, hd⟩ := h
  unfold putWithValidDest at h1 h2
  unfold visibleDifference putDest at hd
  split at h1
  · rename_i x1 r1 e1
    split at h2
    · rename_i x2 r2 e2
      rw [e1] at hd
      exact ⟨x1, r1, x2, r2, e1, e2, hh, h1, h2, hd⟩
    · cases h2
  · cases h1

/-- `regsDifferOutside` (from index `k`): the lengths differ, or the lists have
distinguishable entries at a position other than `r`. -/
theorem regsDifferOutside_spec {lab : Label} {r : Int} {k : Int} {rs1 rs2 : regSet}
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

/-! ## BS -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, L1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, L2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨x1, r1, x2, r2, hi1, hi2, hhigh, hr1, hr2, hd⟩ := member_spec hm
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi1 hi2
  simp only [st_regs] at hr1 hr2
  simp only [pc_lab, st_pc] at hhigh
  obtain ⟨rs1', u1⟩ := registerUpdate_some (Atm (Vint x1) bot) hr1
  obtain ⟨rs2', u2⟩ := registerUpdate_some (Atm (Vint x2) bot) hr2
  have hs1 : fstep IFC.Sb_OpPut_1.rules (St im1 μ1 (.ST s1) rs1 (PAtm j1 L1)) =
      some (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot)) := by
    rw [fstep_put_Sb hi1, putStep, u1]; rfl
  have hs2 : fstep IFC.Sb_OpPut_1.rules (St im2 μ2 (.ST s2) rs2 (PAtm j2 L2)) =
      some (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) := by
    rw [fstep_put_Sb hi2, putStep, u2]; rfl
  -- The two results are distinguishable.
  have hind' : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot))
      (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨him, _, hpc, hstk, hregs⟩ := Lib.indist_St_low h (Lib.flows_bot lab)
    simp only [PAtm.injEq, and_true] at hpc
    have hj : j1 = j2 := by omega
    subst him hj
    simp only [st_pc, st_stack, st_regs, Bool.or_eq_true, Bool.not_eq_true'] at hd
    rcases hd with (hj' | hst) | hrd
    · simp at hj'
    · rw [Lib.indist_stack_iff, hstk] at hst; cases hst
    · -- Same instruction memory and PC index: the same `Put`, so the same destination.
      rw [hi1] at hi2
      simp only [Option.some.injEq, Put.injEq] at hi2
      obtain ⟨rfl, rfl⟩ := hi2
      rw [regs_not_indist_outside hrd u1 u2] at hregs; cases hregs
  apply hP
  simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, is_low_SState, st_pc, pc_lab, hhigh,
    Lib.flows_bot, hind', Bool.and_self, ite_true, Bool.false_and, Bool.false_eq_true, ite_false]

end IFC.Claims.OpPut_1
