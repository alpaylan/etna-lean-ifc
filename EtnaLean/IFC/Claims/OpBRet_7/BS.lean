import EtnaLean.IFC.Claims.OpBRet_7.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBRet_7: bug soundness

On a valid input in b, st1 is at a `BRet` with an observable PC, so indistinguishability gives
st2 the same instruction memory and PC, the same top frame `SF (PAtm jp LPC') saved rr B` (its
return address is observable), and registers related pointwise. The buggy side condition
`LPC ⊑ B ⊔ LPC'` does not read the returned label, so both buggy steps succeed, to the same
observable PC `PAtm jp LPC'`. Register `rr` then holds the two different values at the
observable label `B`, so the results are distinguishable and `propSSNI_smart` answers
`some false`.

Uses only basic library lemmas: the list lemmas (`Lib/Lists.lean`) and the eliminators of
`indist` (`Lib/Indist.lean`); none of the correctness theorems.
-/

namespace IFC.Claims.OpBRet_7
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-! ## What b says -/

theorem regValue_some {st : SState} {r : regId} {v : Value} (h : regValue st r = some v) :
    ∃ l, registerContent (st_regs st) r = some (Atm v l) := by
  unfold regValue at h
  split at h
  · rename_i v' l hc; cases h; exact ⟨l, hc⟩
  · cases h

theorem member_true {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ jp LPC' saved rr B rest v1 v2,
      unStack (st_stack st1) = SF (PAtm jp LPC') saved rr B :: rest ∧
      SState_instr_lookup st1 = some BRet ∧ flows (pc_lab (st_pc st1)) lab = true ∧
      flows LPC' lab = true ∧ flows B lab = true ∧
      flows (pc_lab (st_pc st1)) (join B LPC') = true ∧
      (registerContent saved rr).isSome = true ∧
      regValue st1 rr = some v1 ∧ regValue st2 rr = some v2 ∧ v1 ≠ v2 := by
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, pc1⟩ := st1
  rcases s1 with _ | ⟨⟨⟨jp, LPC'⟩, saved, rr, B⟩, rest⟩
  · simp [member, topFrame, st_stack, unStack] at h
  simp only [member, topFrame, st_stack, unStack, exposingFrame, frameResultReg,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨hat, hpc⟩, ⟨⟨⟨hLPC', hB⟩, hside⟩, hsaved⟩⟩, hdiff⟩ := h
  have hi : SState_instr_lookup (St im1 μ1 (.ST (SF (PAtm jp LPC') saved rr B :: rest)) regs1 pc1)
      = some BRet := by
    unfold atBRet at hat
    split at hat
    · assumption
    · cases hat
  split at hdiff
  · rename_i v1 v2 h1 h2
    exact ⟨jp, LPC', saved, rr, B, rest, v1, v2, rfl, hi, hpc, hLPC', hB, hside, hsaved, h1, h2,
      by simpa using hdiff⟩
  · cases hdiff

/-! ## The two buggy steps -/

/-- A `BRet` whose buggy side condition holds and whose saved registers have the result register
steps under the buggy table, whatever the label `R` of the returned register. -/
theorem fstep_Sb_BRet {im : imem} {μ : memory} {σ' : List StackFrame} {regs saved r' : regSet}
    {j LPC jp LPC' rr B a R} (hi : nth_error_Z im j = some BRet)
    (hc : registerContent regs rr = some (Atm a R)) (hf : flows LPC (join B LPC') = true)
    (hu : registerUpdate saved rr (Atm a B) = some r') :
    fstep IFC.Sb_OpBRet_7.rules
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
  obtain ⟨jp, LPC', saved, rr, B, rest, v1, v2, hs1, hi, hlow, hLPC', hB, hflow, hsaved,
    hv1, hv2, hne⟩ := member_true hm
  obtain ⟨R1, hc1⟩ := regValue_some hv1
  obtain ⟨R2, hc2⟩ := regValue_some hv2
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, ⟨j, LPC⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, regs2, pc2⟩ := st2
  simp only [st_stack, st_regs, st_pc, st_imem, unStack, pc_lab, SState_instr_lookup,
    instr_lookup] at hs1 hc1 hc2 hi hflow hlow
  subst hs1
  -- indistinguishability at the observable PC: same imem and PC, same top frame, related registers
  obtain ⟨rfl, -, rfl, hstk, hregs⟩ := indist_St_low hind hlow
  obtain ⟨⟨p2, saved2, rr2, B2⟩, rest2, rfl⟩ : ∃ sf rest2, s2 = sf :: rest2 := by
    cases s2 with
    | nil => simp at hstk
    | cons sf rest2 => exact ⟨sf, rest2, rfl⟩
  simp only [indist_list_cons, Bool.and_eq_true] at hstk
  obtain ⟨rfl, hsaved2, rfl, rfl⟩ := indist_stackFrame_iff.1 hstk.1 (Or.inl hLPC')
  obtain ⟨rfl, -⟩ := indist_atom_iff.1 (indist_list_nth_error_Z_some hregs hc1 hc2)
  -- both buggy steps succeed
  obtain ⟨r1', hu1⟩ := exists_registerUpdate (Atm v1 B) hsaved
  have hsaved' : (registerContent saved2 rr).isSome = true := by
    rw [← registerUpdate_isSome saved2 rr (Atm v2 B), registerUpdate, update_list_Z_eq,
      ← indist_list_length hsaved2]
    obtain ⟨h0, hl, -⟩ := update_list_Z_some hu1
    simp [h0, hl]
  obtain ⟨r2', hu2⟩ := exists_registerUpdate (Atm v2 B) hsaved'
  have hs1 := fstep_Sb_BRet (σ' := rest) (μ := μ1) (jp := jp) hi hc1 hflow hu1
  have hs2 := fstep_Sb_BRet (σ' := rest2) (μ := μ2) (jp := jp) hi hc2 hflow hu2
  -- the results hold different values at the observable label `B` in register `rr`
  have hres : indist lab (St im1 μ1 (.ST rest) r1' (PAtm jp LPC'))
      (St im1 μ2 (.ST rest2) r2' (PAtm jp LPC')) = false := by
    cases h : indist lab (St im1 μ1 (.ST rest) r1' (PAtm jp LPC'))
      (St im1 μ2 (.ST rest2) r2' (PAtm jp LPC'))
    · rfl
    · obtain ⟨-, -, -, -, hr⟩ := indist_St_low h hLPC'
      have e1 := nth_error_Z_update hu1 rr
      have e2 := nth_error_Z_update hu2 rr
      simp only [ite_true] at e1 e2
      rw [regs_distinct hB hne e1 e2] at hr
      cases hr
  unfold P Etna.Holds propSSNI_smart
  simp [hind, hw1, hw2, hs1, hs2, is_low_SState, st_pc, pc_lab, hlow, hres]

end IFC.Claims.OpBRet_7
