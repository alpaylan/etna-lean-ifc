import EtnaLean.IFC.Claims.OpPSetOff_4.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpPSetOff_4: bug soundness

On a member, st1's PC is not observable, and both states are at the same `PSetOff r1 r2 r3` with
well-shaped operands. The buggy table gives both new PCs the label `L`, so `propSSNI_smart`
answers `indist lab st1' st2' && …`, and `indist` of the two results is checked in its low-PC
branch (equal PCs, related stacks and registers). Each disjunct of `distinguishableOnceLow`
breaks it:
- the PC indices differ: the new PCs `(j1 + 1, L)` and `(j2 + 1, L)` differ;
- the stacks are not related: the step leaves them unchanged;
- a register other than `r3` differs, or the lengths differ (`regsDifferAwayFrom_spec`): the
  step leaves the other registers and the lengths unchanged.
-/

namespace IFC.Claims.OpPSetOff_4
open IFC Etna Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## The blind predicate, unpacked -/

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ r1 r2 r3, SState_instr_lookup st1 = some (.PSetOff r1 r2 r3) ∧
      SState_instr_lookup st2 = some (.PSetOff r1 r2 r3) ∧
      flows (pc_lab (st_pc st1)) lab = false ∧
      psetoffOperandsOk (st_regs st1) r1 r2 r3 = true ∧
      psetoffOperandsOk (st_regs st2) r1 r2 r3 = true ∧
      distinguishableOnceLow lab r3 st1 st2 = true := by
  simp only [member] at h
  cases h1 : SState_instr_lookup st1 with
  | none => rw [h1] at h; cases h
  | some i1 =>
    cases h2 : SState_instr_lookup st2 with
    | none => rw [h1, h2] at h; cases i1 <;> cases h
    | some i2 =>
      rw [h1, h2] at h
      cases i1 <;> try cases h
      rename_i r1 r2 r3
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨he, hh⟩, o1⟩, o2⟩, hd⟩ := h
      exact ⟨r1, r2, r3, rfl, he ▸ rfl, hh, o1, o2, hd⟩

/-- `regsDifferAwayFrom` (from index `k`): the lengths differ, or the lists have
distinguishable entries at a position other than `r`. -/
theorem regsDifferAwayFrom_spec {lab : Label} {r : Int} {k : Int} {rs1 rs2 : regSet}
    (h : regsDifferAwayFrom lab r k rs1 rs2 = true) :
    rs1.length ≠ rs2.length ∨ ∃ n : Nat, k + n ≠ r ∧ ∃ a1 a2, rs1[n]? = some a1 ∧
      rs2[n]? = some a2 ∧ indist_atom lab a1 a2 = false := by
  induction rs1 generalizing rs2 k with
  | nil => cases rs2 <;> simp_all [regsDifferAwayFrom]
  | cons a1 rs1 ih =>
    cases rs2 with
    | nil => simp
    | cons a2 rs2 =>
      simp only [regsDifferAwayFrom, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true'] at h
      rcases h with ⟨hk, ha⟩ | h
      · exact Or.inr ⟨0, by omega, a1, a2, rfl, rfl, ha⟩
      · rcases ih h with hl | ⟨n, hn, b1, b2, e1, e2, hb⟩
        · exact Or.inl (by simpa using hl)
        · exact Or.inr ⟨n + 1, by omega, b1, b2, by simpa using e1, by simpa using e2, hb⟩

/-- Writing register `r` keeps a distinguishing difference away from `r`. -/
theorem regs_not_indist_awayFrom {lab : Label} {r : regId} {rs1 rs2 rs1' rs2' : regSet}
    {a1 a2 : Atom} (hd : regsDifferAwayFrom lab r 0 rs1 rs2 = true)
    (u1 : registerUpdate rs1 r a1 = some rs1') (u2 : registerUpdate rs2 r a2 = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  cases hi : indist_list indist_atom lab rs1' rs2'
  · rfl
  exfalso
  rcases regsDifferAwayFrom_spec hd with hl | ⟨n, hn, b1, b2, e1, e2, hb⟩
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

/-- On a state at `PSetOff r1 r2 r3` with well-shaped operands, the buggy step succeeds and gives
the state with `r3` overwritten and PC `(j + 1, L)`; memory, stack and imem are unchanged. -/
theorem fstep_Sb_of_ok {im : imem} {μ : memory} {σ : Stack} {rs : regSet} {j : Int}
    {LPC : Label} {r1 r2 r3 : regId}
    (hi : nth_error_Z im j = some (PSetOff r1 r2 r3))
    (hok : psetoffOperandsOk rs r1 r2 r3 = true) :
    ∃ a rs', registerUpdate rs r3 a = some rs' ∧
      fstep IFC.Sb_OpPSetOff_4.rules (St im μ σ rs (PAtm j LPC)) =
        some (St im μ σ rs' (PAtm (j + 1) bot)) := by
  obtain ⟨⟨⟨fp, o⟩, K1, h1⟩, ⟨n, K2, h2⟩, h3⟩ := psetoffOperandsOk_iff.1 hok
  obtain ⟨rs', u⟩ := registerUpdate_some (Atm (Vptr (Ptr fp n)) (join K1 K2)) h3
  exact ⟨_, rs', u, by rw [fstep_pSetOff_Sb hi h1 h2, pSetOffStep, u]; rfl⟩

/-! ## BS -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, L1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, L2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨r1, r2, r3, hi1, hi2, hhigh, ok1, ok2, hd⟩ := member_spec hm
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi1 hi2
  simp only [st_regs] at ok1 ok2
  simp only [pc_lab, st_pc] at hhigh
  obtain ⟨a1, rs1', u1, hs1⟩ := fstep_Sb_of_ok (μ := μ1) (σ := .ST s1) (LPC := L1) hi1 ok1
  obtain ⟨a2, rs2', u2, hs2⟩ := fstep_Sb_of_ok (μ := μ2) (σ := .ST s2) (LPC := L2) hi2 ok2
  -- The two results are distinguishable.
  have hind' : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) bot))
      (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) bot)) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨_, _, hpc, hstk, hregs⟩ := Lib.indist_St_low h (Lib.flows_bot lab)
    simp only [PAtm.injEq, and_true] at hpc
    simp only [distinguishableOnceLow, st_pc, st_stack, st_regs, bne_iff_ne, ne_eq,
      Bool.or_eq_true, Bool.not_eq_true'] at hd
    rcases hd with (hj | hst) | hrd
    · exact absurd (by omega) hj
    · rw [Lib.indist_stack_iff, hstk] at hst; cases hst
    · rw [regs_not_indist_awayFrom hrd u1 u2] at hregs; cases hregs
  apply hP
  simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, is_low_SState, st_pc, pc_lab, hhigh,
    Lib.flows_bot, hind', Bool.and_self, ite_true, Bool.false_and, Bool.false_eq_true, ite_false]

end IFC.Claims.OpPSetOff_4
