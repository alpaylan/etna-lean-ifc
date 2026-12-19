import EtnaLean.IFC.Claims.OpBRet_2.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBRet_2: bug soundness

On an input in b, st1 is at a `BRet` from a non-observable PC, and both states have the top frame
`SF (PAtm jp LPC') _ rr B` with `LPC'` and `B` observable. The current register `rr` holds
`v_i @ R_i` with `R_i ⊑ B`, which is all the buggy side condition asks, so both states step, to
the same observable PC `PAtm jp LPC'`. Register `rr` then holds `v1 ≠ v2` at the observable label
`B`, so the results are distinguishable and `propSSNI_smart` answers `some false` (its branch
"st1 high, st1' low, st2' low").

Validity is used only for the precondition of `propSSNI_smart`. Uses only basic library lemmas:
the list lemmas (`Lib/Lists.lean`) and `indist_St_low`, `indist_atom_iff` (`Lib/Indist.lean`);
none of the correctness theorems.
-/

namespace IFC.Claims.OpBRet_2
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-! ## What b says -/

theorem atBRet_true {st : SState} (h : atBRet st = true) : SState_instr_lookup st = some BRet := by
  simpa [atBRet] using h

theorem returnedValue_some {rs : regSet} {r : regId} {B : Label} {v : Value}
    (h : returnedValue rs r B = some v) :
    ∃ R, registerContent rs r = some (Atm v R) ∧ flows R B = true := by
  unfold returnedValue at h
  split at h
  · rename_i v' R hc
    by_cases hf : flows R B = true
    · simp only [hf, ite_true, Option.some.injEq] at h
      exact ⟨R, h ▸ hc, hf⟩
    · simp [hf] at h
  · cases h

theorem topFrame_some {st : SState} {sf : StackFrame} (h : topFrame st = some sf) :
    ∃ rest, unStack (st_stack st) = sf :: rest := by
  unfold topFrame at h
  cases hs : unStack (st_stack st) with
  | nil => simp [hs] at h
  | cons sf' rest => simp only [hs, List.head?_cons, Option.some.injEq] at h; exact ⟨rest, h ▸ rfl⟩

/-- Everything a member of b says, in the form the proofs use. -/
theorem member_true {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    flows (pc_lab (st_pc st1)) lab = false ∧ SState_instr_lookup st1 = some BRet ∧
    SState_instr_lookup st2 = some BRet ∧
    ∃ jp LPC' saved1 saved2 rr B rest1 rest2 v1 R1 v2 R2,
      unStack (st_stack st1) = SF (PAtm jp LPC') saved1 rr B :: rest1 ∧
      unStack (st_stack st2) = SF (PAtm jp LPC') saved2 rr B :: rest2 ∧
      flows LPC' lab = true ∧ flows B lab = true ∧
      (registerContent saved1 rr).isSome = true ∧ (registerContent saved2 rr).isSome = true ∧
      registerContent (st_regs st1) rr = some (Atm v1 R1) ∧ flows R1 B = true ∧
      registerContent (st_regs st2) rr = some (Atm v2 R2) ∧ flows R2 B = true ∧ v1 ≠ v2 := by
  simp only [member, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hpc, ha1⟩, ha2⟩, h⟩ := h
  refine ⟨by simpa using hpc, atBRet_true ha1, atBRet_true ha2, ?_⟩
  split at h
  · rename_i p1 saved1 r1 B1 p2 saved2 r2 B2 ht1 ht2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hp, rfl⟩, rfl⟩, rfl⟩, hB⟩, hsv1⟩, hsv2⟩, hv⟩ := h
    obtain ⟨rest1, hs1⟩ := topFrame_some ht1
    obtain ⟨rest2, hs2⟩ := topFrame_some ht2
    obtain ⟨jp, LPC'⟩ := p1
    split at hv
    · rename_i v1 v2 hr1 hr2
      obtain ⟨R1, hc1, hR1⟩ := returnedValue_some hr1
      obtain ⟨R2, hc2, hR2⟩ := returnedValue_some hr2
      exact ⟨jp, LPC', saved1, saved2, r1, B1, rest1, rest2, v1, R1, v2, R2, hs1, hs2, hp, hB,
        hsv1, hsv2, hc1, hR1, hc2, hR2, by simpa using hv⟩
    · cases hv
  · cases h

/-! ## The buggy step -/

/-- A `BRet` whose buggy side condition `R ⊑ B` holds and whose saved registers have the result
register steps under the buggy table. -/
theorem fstep_Sb_BRet {im : imem} {μ : memory} {σ' : List StackFrame} {regs saved r' : regSet}
    {j LPC jp LPC' rr B a R} (hi : nth_error_Z im j = some BRet)
    (hc : registerContent regs rr = some (Atm a R)) (hf : flows R B = true)
    (hu : registerUpdate saved rr (Atm a B) = some r') :
    fstep IFC.Sb_OpBRet_2.rules (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: σ')) regs (PAtm j LPC)) =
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
  obtain ⟨hpc, hi1, hi2, jp, LPC', saved1, saved2, rr, B, rest1, rest2, v1, R1, v2, R2, hs1, hs2,
    hLPC', hB, hsv1, hsv2, hc1, hR1, hc2, hR2, hne⟩ := member_true hm
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, regs2, ⟨j2, LPC2⟩⟩ := st2
  simp only [st_stack, st_regs, st_pc, st_imem, unStack, pc_lab, SState_instr_lookup,
    instr_lookup] at hpc hi1 hi2 hs1 hs2 hc1 hc2
  subst hs1 hs2
  -- both buggy steps succeed, to the observable PC `PAtm jp LPC'`
  obtain ⟨r1', hu1⟩ := exists_registerUpdate (Atm v1 B) hsv1
  obtain ⟨r2', hu2⟩ := exists_registerUpdate (Atm v2 B) hsv2
  have e1 := fstep_Sb_BRet (σ' := rest1) (μ := μ1) (jp := jp) (LPC' := LPC') (LPC := LPC1) hi1 hc1 hR1 hu1
  have e2 := fstep_Sb_BRet (σ' := rest2) (μ := μ2) (jp := jp) (LPC' := LPC') (LPC := LPC2) hi2 hc2 hR2 hu2
  -- the results hold different values at the observable label `B` in register `rr`
  have hres : indist lab (St im1 μ1 (.ST rest1) r1' (PAtm jp LPC'))
      (St im2 μ2 (.ST rest2) r2' (PAtm jp LPC')) = false := by
    cases h : indist lab (St im1 μ1 (.ST rest1) r1' (PAtm jp LPC'))
      (St im2 μ2 (.ST rest2) r2' (PAtm jp LPC'))
    · rfl
    · obtain ⟨-, -, -, -, hr⟩ := indist_St_low h hLPC'
      have f1 := nth_error_Z_update hu1 rr
      have f2 := nth_error_Z_update hu2 rr
      simp only [ite_true] at f1 f2
      rw [regs_distinct hB hne f1 f2] at hr
      cases hr
  unfold P Etna.Holds propSSNI_smart
  simp [hind, hw1, hw2, e1, e2, is_low_SState, st_pc, pc_lab, hpc, hLPC', hres]

end IFC.Claims.OpBRet_2
