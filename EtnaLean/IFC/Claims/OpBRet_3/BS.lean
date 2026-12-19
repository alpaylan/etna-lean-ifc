import EtnaLean.IFC.Claims.OpBRet_3.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBRet_3: bug soundness

On a valid input in b, both states are at a `BRet`, the first at a non-observable PC, and both
top frames return to the same observable address `ret` with the same result register `r1` and the
same observable result label `B`. The returned labels flow to `ret`'s label, so the buggy side
condition `R ⊑ LPC'` holds and both states step, to the same observable PC `ret`. Register `r1`
then holds the two different values at the observable label `B`, so the results are
distinguishable and the second branch of `propSSNI_smart` (st1 high, st1' and st2' low) answers
`some false`.

b states both stacks directly, so `Valid` is used only for the outer guard of `propSSNI_smart`.
Uses only basic library lemmas: the list lemmas (`Lib/Lists.lean`) and `indist_St_low`,
`indist_atom_iff` (`Lib/Indist.lean`); none of the correctness theorems.
-/

namespace IFC.Claims.OpBRet_3
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-! ## What b says -/

theorem atBRet_true {st : SState} (h : atBRet st = true) : SState_instr_lookup st = some BRet :=
  beq_iff_eq.1 h

theorem returnedValuesDiffer_true {rs1 rs2 : regSet} {r : regId} {ret : Label}
    (h : returnedValuesDiffer rs1 rs2 r ret = true) :
    ∃ v1 l1 v2 l2, registerContent rs1 r = some (Atm v1 l1) ∧
      registerContent rs2 r = some (Atm v2 l2) ∧
      flows l1 ret = true ∧ flows l2 ret = true ∧ v1 ≠ v2 := by
  unfold returnedValuesDiffer at h
  split at h
  · rename_i v1 l1 v2 l2 h1 h2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact ⟨v1, l1, v2, l2, h1, h2, h.1.1, h.1.2, h.2⟩
  · cases h

/-- The facts of b: both states at a `BRet`, the first PC not observable, the same top frame
fields `SF (PAtm jp LPC') _ rr B` with observable `LPC'` and `B`, the result register in both
saved register files, and the two current contents of `rr` differ in value with labels that flow
to `LPC'`. -/
theorem member_true {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ jp LPC' saved1 saved2 rr B rest1 rest2 v1 R1 v2 R2,
      unStack (st_stack st1) = SF (PAtm jp LPC') saved1 rr B :: rest1 ∧
      unStack (st_stack st2) = SF (PAtm jp LPC') saved2 rr B :: rest2 ∧
      SState_instr_lookup st1 = some BRet ∧ SState_instr_lookup st2 = some BRet ∧
      flows (pc_lab (st_pc st1)) lab = false ∧ flows LPC' lab = true ∧ flows B lab = true ∧
      (registerContent saved1 rr).isSome = true ∧ (registerContent saved2 rr).isSome = true ∧
      registerContent (st_regs st1) rr = some (Atm v1 R1) ∧
      registerContent (st_regs st2) rr = some (Atm v2 R2) ∧
      flows R1 LPC' = true ∧ flows R2 LPC' = true ∧ v1 ≠ v2 := by
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, pc1⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, regs2, pc2⟩ := st2
  rcases s1 with _ | ⟨⟨⟨jp, LPC'⟩, saved1, r1, B1⟩, rest1⟩ <;>
    rcases s2 with _ | ⟨⟨ret2, saved2, r2, B2⟩, rest2⟩ <;>
    simp only [member, st_stack, unStack, Bool.false_eq_true] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hpc⟩, rfl⟩, rfl⟩, rfl⟩, hret⟩, hB⟩, hs1⟩, hs2⟩, hd⟩ := h
  obtain ⟨v1, R1, v2, R2, hc1, hc2, hf1, hf2, hne⟩ := returnedValuesDiffer_true hd
  exact ⟨jp, LPC', saved1, saved2, r1, B1, rest1, rest2, v1, R1, v2, R2, rfl, rfl,
    atBRet_true ha1, atBRet_true ha2, hpc, hret, hB, hs1, hs2, hc1, hc2, hf1, hf2, hne⟩

/-! ## The buggy step -/

/-- A `BRet` whose returned label flows to the return label and whose saved registers have the
result register steps under the buggy table. -/
theorem fstep_Sb_BRet {im : imem} {μ : memory} {σ' : List StackFrame} {regs saved r' : regSet}
    {j LPC jp LPC' rr B a R} (hi : nth_error_Z im j = some BRet)
    (hc : registerContent regs rr = some (Atm a R)) (hf : flows R LPC' = true)
    (hu : registerUpdate saved rr (Atm a B) = some r') :
    fstep IFC.Sb_OpBRet_3.rules
        (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: σ')) regs (PAtm j LPC)) =
      some (St im μ (.ST σ') r' (PAtm jp LPC')) := by
  rw [fstep_BRet _ hi, hc]
  simp only [run_tmr_Sb_BRet, hf, ite_true, hu, Option.map_some]

theorem exists_registerUpdate {rs : regSet} {r : regId} (a : Atom)
    (h : (registerContent rs r).isSome = true) : ∃ rs', registerUpdate rs r a = some rs' := by
  rw [← registerUpdate_isSome rs r a] at h
  exact Option.isSome_iff_exists.1 h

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
  obtain ⟨jp, LPC', saved1, saved2, rr, B, rest1, rest2, v1, R1, v2, R2, hs1, hs2, hi1, hi2,
    hhigh, hLPC', hB, hsv1, hsv2, hc1, hc2, hf1, hf2, hne⟩ := member_true hm
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, regs2, ⟨j2, LPC2⟩⟩ := st2
  simp only [st_stack, st_regs, st_pc, st_imem, unStack, pc_lab, SState_instr_lookup,
    instr_lookup] at hs1 hs2 hc1 hc2 hi1 hi2 hhigh
  subst hs1 hs2
  -- both buggy steps succeed, to the observable PC `PAtm jp LPC'`
  obtain ⟨r1', hu1⟩ := exists_registerUpdate (Atm v1 B) hsv1
  obtain ⟨r2', hu2⟩ := exists_registerUpdate (Atm v2 B) hsv2
  have hst1 := fstep_Sb_BRet (σ' := rest1) (μ := μ1) (LPC := LPC1) (jp := jp) hi1 hc1 hf1 hu1
  have hst2 := fstep_Sb_BRet (σ' := rest2) (μ := μ2) (LPC := LPC2) (jp := jp) hi2 hc2 hf2 hu2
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
  simp [hind, hw1, hw2, hst1, hst2, is_low_SState, st_pc, pc_lab, hhigh, hLPC', hres]

end IFC.Claims.OpBRet_3
