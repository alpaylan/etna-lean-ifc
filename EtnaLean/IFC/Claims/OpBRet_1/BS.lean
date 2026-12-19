import EtnaLean.IFC.Claims.OpBRet_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBRet_1: bug soundness

b already names everything both buggy steps need: both states are at a `BRet`, their top frames
have the same return address `PAtm jp LPC'`, result register `r1` and result label `B`, `r1`
indexes both saved register lists, and `r1` exists in both current register lists. The buggy
`BRet` has no side condition, so both states step, to the same PC `PAtm jp LPC'`, which is
observable. Register `r1` of the results holds `Atm v1 B` and `Atm v2 B` with `v1 ≠ v2` and `B`
observable, so the results are distinguishable. Whatever branch `propSSNI_smart` takes (st1's PC
observable, or not and then st1's and st2's results both observable), it answers `some false`.

`Valid` is used only for the precondition of `propSSNI_smart`. Uses only basic library lemmas:
the list lemmas (`Lib/Lists.lean`) and the eliminators of `indist` (`Lib/Indist.lean`); none of
the correctness theorems.
-/

namespace IFC.Claims.OpBRet_1
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-! ## What b says -/

theorem atBRet_true {st : SState} (h : atBRet st = true) : SState_instr_lookup st = some BRet := by
  unfold atBRet at h
  split at h
  · assumption
  · cases h

theorem valuesDiffer_true {rs1 rs2 : regSet} {r : regId} (h : valuesDiffer rs1 rs2 r = true) :
    ∃ v1 l1 v2 l2, registerContent rs1 r = some (Atm v1 l1) ∧
      registerContent rs2 r = some (Atm v2 l2) ∧ v1 ≠ v2 := by
  unfold valuesDiffer at h
  split at h
  · rename_i v1 l1 v2 l2 h1 h2
    exact ⟨v1, l1, v2, l2, h1, h2, by simpa using h⟩
  · cases h

theorem topFrame_some {st : SState} {sf : StackFrame} (h : topFrame st = some sf) :
    ∃ rest, unStack (st_stack st) = sf :: rest := by
  unfold topFrame at h
  split at h
  · rename_i sf' rest hs; cases h; exact ⟨rest, hs⟩
  · cases h

theorem bretLeak_true {lab : Label} {st1 st2 : SState} (h : bretLeak lab st1 st2 = true) :
    SState_instr_lookup st1 = some BRet ∧ SState_instr_lookup st2 = some BRet ∧
    ∃ jp LPC' saved1 saved2 r1 B rest1 rest2,
      unStack (st_stack st1) = SF (PAtm jp LPC') saved1 r1 B :: rest1 ∧
      unStack (st_stack st2) = SF (PAtm jp LPC') saved2 r1 B :: rest2 ∧
      flows LPC' lab = true ∧ flows B lab = true ∧
      inRange saved1 r1 = true ∧ inRange saved2 r1 = true ∧
      valuesDiffer (st_regs st1) (st_regs st2) r1 = true := by
  unfold bretLeak at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h⟩ := h
  refine ⟨atBRet_true h1, atBRet_true h2, ?_⟩
  split at h
  · rename_i ret1 saved1 r1 b1 ret2 saved2 r2 b2 ht1 ht2
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hlpc⟩, hb⟩, hin1⟩, hin2⟩, hd⟩ := h
    obtain ⟨rest1, hs1⟩ := topFrame_some ht1
    obtain ⟨rest2, hs2⟩ := topFrame_some ht2
    obtain ⟨jp, LPC'⟩ := ret1
    simp only [isLow, pc_lab] at hlpc hb
    exact ⟨jp, LPC', saved1, saved2, r1, b1, rest1, rest2, hs1, hs2, hlpc, hb, hin1, hin2, hd⟩
  · cases h

/-! ## The buggy step -/

/-- A `BRet` whose result register exists in the current and in the saved registers steps under
the buggy table (it has no side condition), to the frame's return address. -/
theorem fstep_Sb_BRet {im : imem} {μ : memory} {σ' : List StackFrame} {regs saved r' : regSet}
    {j LPC jp LPC' rr B a R} (hi : nth_error_Z im j = some BRet)
    (hc : registerContent regs rr = some (Atm a R))
    (hu : registerUpdate saved rr (Atm a B) = some r') :
    fstep IFC.Sb_OpBRet_1.rules (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: σ')) regs (PAtm j LPC)) =
      some (St im μ (.ST σ') r' (PAtm jp LPC')) := by
  rw [fstep_BRet _ hi, hc]
  simp only [run_tmr_Sb_BRet, hu, Option.map_some]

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
  simp only [member] at hm
  obtain ⟨hi1, hi2, jp, LPC', saved1, saved2, rr, B, rest1, rest2, hs1, hs2, hLPC', hB, hin1,
    hin2, hdiff⟩ := bretLeak_true hm
  obtain ⟨v1, R1, v2, R2, hc1, hc2, hne⟩ := valuesDiffer_true hdiff
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, regs2, ⟨j2, LPC2⟩⟩ := st2
  simp only [st_stack, st_regs, st_pc, st_imem, unStack, SState_instr_lookup,
    instr_lookup] at hs1 hs2 hc1 hc2 hi1 hi2
  subst hs1 hs2
  -- both buggy steps succeed, to the same observable PC
  obtain ⟨r1', hu1⟩ := registerUpdate_isSome_of_inRange (Atm v1 B) hin1
  obtain ⟨r2', hu2⟩ := registerUpdate_isSome_of_inRange (Atm v2 B) hin2
  have hst1 := fstep_Sb_BRet (σ' := rest1) (μ := μ1) (jp := jp) (LPC' := LPC') (LPC := LPC1)
    hi1 hc1 hu1
  have hst2 := fstep_Sb_BRet (σ' := rest2) (μ := μ2) (jp := jp) (LPC' := LPC') (LPC := LPC2)
    hi2 hc2 hu2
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
  by_cases hl : flows LPC1 lab = true <;>
    simp [hind, hw1, hw2, hst1, hst2, is_low_SState, st_pc, pc_lab, hl, hLPC', hres]

end IFC.Claims.OpBRet_1
