import EtnaLean.IFC.Claims.OpBRet_4.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBRet_4: bug soundness

On an input in b, both states are at a `BRet`, st1's PC is not observable, and both top frames
are `SF (PAtm jp LPC') _ rr B` with `LPC' ⊑ lab`, `B ⊑ lab`, and `rr` among the saved registers.
The returned registers' labels satisfy the buggy side condition `R ⊑ B ⊔ LPC'`, so both buggy
steps succeed, to the same observable PC `PAtm jp LPC'`. Register `rr` then holds the two
different values at the observable label `B`, so the results are distinguishable and the
high-to-low branch of `propSSNI_smart` answers `some false`.

`Valid` is used only for the precondition of `propSSNI_smart`: b fixes the two top frames
itself, so no `indist` reasoning on the inputs is needed. Uses only basic library lemmas
(`Lib/Lists.lean`, `indist_St_low` and `indist_atom_iff` of `Lib/Indist.lean`).
-/

namespace IFC.Claims.OpBRet_4
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-! ## What b says -/

theorem returnedValuesDiffer_true {jp LPC' saved rr B} {st1 st2 : SState}
    (h : returnedValuesDiffer (SF (PAtm jp LPC') saved rr B) st1 st2 = true) :
    ∃ v1 R1 v2 R2, registerContent (st_regs st1) rr = some (Atm v1 R1) ∧
      registerContent (st_regs st2) rr = some (Atm v2 R2) ∧ v1 ≠ v2 ∧
      flows R1 (join B LPC') = true ∧ flows R2 (join B LPC') = true := by
  simp only [returnedValuesDiffer] at h
  split at h
  · rename_i v1 R1 v2 R2 h1 h2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨v1, R1, v2, R2, h1, h2, h.1.1, h.1.2, h.2⟩
  · cases h

theorem member_true {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ jp LPC' saved1 saved2 rr B rest1 rest2,
      unStack (st_stack st1) = SF (PAtm jp LPC') saved1 rr B :: rest1 ∧
      unStack (st_stack st2) = SF (PAtm jp LPC') saved2 rr B :: rest2 ∧
      SState_instr_lookup st1 = some BRet ∧ SState_instr_lookup st2 = some BRet ∧
      flows (pc_lab (st_pc st1)) lab = false ∧ flows LPC' lab = true ∧ flows B lab = true ∧
      (registerContent saved1 rr).isSome = true ∧ (registerContent saved2 rr).isSome = true ∧
      returnedValuesDiffer (SF (PAtm jp LPC') saved1 rr B) st1 st2 = true := by
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, pc1⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, regs2, pc2⟩ := st2
  rcases s1 with _ | ⟨⟨⟨jp, LPC'⟩, saved1, rr, B⟩, rest1⟩
  · simp [member, topFrame, st_stack] at h
  rcases s2 with _ | ⟨⟨⟨jp2, LPC'2⟩, saved2, rr2, B2⟩, rest2⟩
  · simp [member, topFrame, st_stack] at h
  simp only [member, topFrame, st_stack, highPCReturn, sameObservableFrame, Bool.and_eq_true,
    beq_iff_eq, isHigh, isLow, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hi1, hi2⟩, hpc⟩, ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hLPC'⟩, hB⟩, hs1⟩, hs2⟩⟩, hret⟩ := h
  exact ⟨jp, LPC', saved1, saved2, rr, B, rest1, rest2, rfl, rfl, hi1, hi2, hpc, hLPC', hB,
    hs1, hs2, hret⟩

/-! ## The two buggy steps -/

/-- A `BRet` whose buggy side condition holds and whose saved registers have the result register
steps under the buggy table. -/
theorem fstep_Sb_BRet {im : imem} {μ : memory} {σ' : List StackFrame} {regs saved r' : regSet}
    {j LPC jp LPC' rr B a R} (hi : nth_error_Z im j = some BRet)
    (hc : registerContent regs rr = some (Atm a R)) (hf : flows R (join B LPC') = true)
    (hu : registerUpdate saved rr (Atm a B) = some r') :
    fstep IFC.Sb_OpBRet_4.rules
        (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: σ')) regs (PAtm j LPC)) =
      some (St im μ (.ST σ') r' (PAtm jp LPC')) := by
  rw [fstep_BRet _ hi, hc]
  simp only [run_tmr_Sb_BRet, hf, ite_true, hu, Option.map_some]

/-- Register sets that hold different values at an observable label in register `rr` are
distinguishable. -/
theorem regs_distinct {lab B : Label} {r1 r2 : regSet} {rr : regId} {v1 v2 : Value}
    (hB : flows B lab = true) (hne : v1 ≠ v2)
    (h1 : registerContent r1 rr = some (Atm v1 B)) (h2 : registerContent r2 rr = some (Atm v2 B)) :
    indist_list indist_atom lab r1 r2 = false := by
  cases h : indist_list indist_atom lab r1 r2
  · rfl
  · have := indist_atom_iff.1 (indist_list_nth_error_Z_some h h1 h2)
    exact absurd (this.2 hB) hne

/-! ## Bug soundness -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro ⟨lab, st1, st2⟩ hv hm
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hw1⟩, hw2⟩ := hv
  obtain ⟨jp, LPC', saved1, saved2, rr, B, rest1, rest2, hs1, hs2, hi1, hi2, hpc, hLPC', hB,
    hsv1, hsv2, hret⟩ := member_true hm
  obtain ⟨v1, R1, v2, R2, hc1, hc2, hne, hR1, hR2⟩ := returnedValuesDiffer_true hret
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, regs2, ⟨j2, LPC2⟩⟩ := st2
  simp only [st_stack, st_regs, st_pc, st_imem, unStack, pc_lab, SState_instr_lookup,
    instr_lookup] at hs1 hs2 hi1 hi2 hpc hc1 hc2
  subst hs1 hs2
  -- both buggy steps succeed, to the observable PC `PAtm jp LPC'`
  obtain ⟨r1', hu1⟩ := exists_registerUpdate (Atm v1 B) hsv1
  obtain ⟨r2', hu2⟩ := exists_registerUpdate (Atm v2 B) hsv2
  have hst1 := fstep_Sb_BRet (σ' := rest1) (μ := μ1) (jp := jp) (LPC := LPC1) hi1 hc1 hR1 hu1
  have hst2 := fstep_Sb_BRet (σ' := rest2) (μ := μ2) (jp := jp) (LPC := LPC2) hi2 hc2 hR2 hu2
  -- the results hold different values at the observable label `B` in register `rr`
  have hres : indist lab (St im1 μ1 (.ST rest1) r1' (PAtm jp LPC'))
      (St im2 μ2 (.ST rest2) r2' (PAtm jp LPC')) = false := by
    cases h : indist lab (St im1 μ1 (.ST rest1) r1' (PAtm jp LPC'))
      (St im2 μ2 (.ST rest2) r2' (PAtm jp LPC'))
    · rfl
    · obtain ⟨-, -, -, -, hr⟩ := indist_St_low h hLPC'
      have e1 := nth_error_Z_update hu1 rr
      have e2 := nth_error_Z_update hu2 rr
      simp only [ite_true] at e1 e2
      rw [regs_distinct hB hne e1 e2] at hr
      cases hr
  unfold P Etna.Holds propSSNI_smart
  simp [hind, hw1, hw2, hst1, hst2, is_low_SState, st_pc, pc_lab, hpc, hLPC', hres]

end IFC.Claims.OpBRet_4
