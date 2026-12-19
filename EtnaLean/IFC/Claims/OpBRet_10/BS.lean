import EtnaLean.IFC.Claims.OpBRet_10.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBRet_10: bug soundness

On a valid input in b, both states are at an enabled `BRet` whose top frame returns to an
observable address. Indistinguishability gives the same top frame in both (directly when the PC
is observable, through `cropTop` when it is not, since both top frames are observable and so are
kept). Both buggy steps succeed, to the same observable PC, and write the returned atoms into
the same register `r1` with label `bot = L`. Their values differ, so the results are
distinguishable, and `propSSNI_smart` answers `some false` in both of its branches (observable
first PC, or non-observable first PC returning to an observable one).

Uses only basic library lemmas: the list lemmas (`Lib/Lists.lean`), the eliminators of `indist`
and `cropTop_cons` (`Lib/Indist.lean`) and `flows_bot` (`Lib/Lattice.lean`); none of the
correctness theorems.
-/

namespace IFC.Claims.OpBRet_10
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-! ## What b says -/

theorem atBRet_true {st : SState} (h : atBRet st = true) : SState_instr_lookup st = some BRet := by
  unfold atBRet at h
  split at h
  · assumption
  · cases h

theorem returnEnabled_true {st : SState} (h : returnEnabled st = true) :
    ∃ jp LPC' saved r1 B rest a R sa,
      st_stack st = .ST (SF (PAtm jp LPC') saved r1 B :: rest) ∧
      registerContent (st_regs st) r1 = some (Atm a R) ∧ registerContent saved r1 = some sa ∧
      flows (join R (pc_lab (st_pc st))) (join B LPC') = true := by
  unfold returnEnabled at h
  split at h
  · rename_i jp LPC' saved r1 B rest hs
    split at h
    · rename_i a R sa hc hsv
      exact ⟨jp, LPC', saved, r1, B, rest, a, R, sa, hs, hc, hsv, h⟩
    · cases h
  · cases h

/-! ## The top frames agree -/

/-- Indistinguishable states whose top frames both return to an observable address have the same
return address and result register (whether or not the PC is observable). -/
theorem top_frames_eq {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory}
    {rest1 rest2 : List StackFrame} {regs1 regs2 saved1 saved2 : regSet} {pc1 pc2 : Ptr_atom}
    {jp1 jp2 : Int} {L1 L2 B1 B2 : Label} {rr1 rr2 : regId}
    (h : indist lab (St im1 μ1 (.ST (SF (PAtm jp1 L1) saved1 rr1 B1 :: rest1)) regs1 pc1)
      (St im2 μ2 (.ST (SF (PAtm jp2 L2) saved2 rr2 B2 :: rest2)) regs2 pc2) = true)
    (hL1 : flows L1 lab = true) (hL2 : flows L2 lab = true) :
    PAtm jp1 L1 = PAtm jp2 L2 ∧ rr1 = rr2 := by
  have hsf : indist_stackFrame lab (SF (PAtm jp1 L1) saved1 rr1 B1)
      (SF (PAtm jp2 L2) saved2 rr2 B2) = true := by
    by_cases hpc : flows (pc_lab pc1) lab = true
    · obtain ⟨-, -, -, hstk, -⟩ := indist_St_low h hpc
      simp only [indist_list_cons, Bool.and_eq_true] at hstk
      exact hstk.1
    · obtain ⟨-, -, -, hcrop⟩ := indist_St_high h (by simpa using hpc)
      have e1 : sfLow lab (SF (PAtm jp1 L1) saved1 rr1 B1) = true := hL1
      have e2 : sfLow lab (SF (PAtm jp2 L2) saved2 rr2 B2) = true := hL2
      rw [cropTop_cons, cropTop_cons, e1, e2] at hcrop
      simp only [ite_true, indist_list_cons, Bool.and_eq_true] at hcrop
      exact hcrop.1
  obtain ⟨hp, -, hr, -⟩ := indist_stackFrame_iff.1 hsf (Or.inl hL1)
  exact ⟨hp, hr⟩

/-! ## The buggy steps -/

/-- An enabled `BRet` whose saved registers have the result register steps under the buggy
table, returning the atom at label `bot`. -/
theorem fstep_Sb_BRet {im : imem} {μ : memory} {σ' : List StackFrame} {regs saved r' : regSet}
    {j LPC jp LPC' rr B a R} (hi : nth_error_Z im j = some BRet)
    (hc : registerContent regs rr = some (Atm a R))
    (hf : flows (join R LPC) (join B LPC') = true)
    (hu : registerUpdate saved rr (Atm a bot) = some r') :
    fstep IFC.Sb_OpBRet_10.rules
        (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: σ')) regs (PAtm j LPC)) =
      some (St im μ (.ST σ') r' (PAtm jp LPC')) := by
  rw [fstep_BRet _ hi, hc]
  simp only [run_tmr_Sb_BRet, hf, ite_true, hu, Option.map_some]

/-- Register sets holding different values at label `bot` in the same register are
distinguishable at every observer. -/
theorem regs_distinct {lab : Label} {r1 r2 : regSet} {rr : regId} {v1 v2 : Value}
    (hne : v1 ≠ v2) (h1 : registerContent r1 rr = some (Atm v1 bot))
    (h2 : registerContent r2 rr = some (Atm v2 bot)) :
    indist_list indist_atom lab r1 r2 = false := by
  cases h : indist_list indist_atom lab r1 r2
  · rfl
  · have := indist_atom_iff.1 (indist_list_nth_error_Z_some h h1 h2)
    exact absurd (this.2 (flows_bot lab)) hne

/-! ## Bug soundness -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro ⟨lab, st1, st2⟩ hv hm
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hw1⟩, hw2⟩ := hv
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨hat1, hat2⟩, hen1⟩, hen2⟩, hob1⟩, hob2⟩, hdiff⟩ := hm
  have hi1 := atBRet_true hat1
  have hi2 := atBRet_true hat2
  obtain ⟨jp1, L1, saved1, rr1, B1, rest1, a1, R1, sa1, hs1, hc1, hsv1, hf1⟩ :=
    returnEnabled_true hen1
  obtain ⟨jp2, L2, saved2, rr2, B2, rest2, a2, R2, sa2, hs2, hc2, hsv2, hf2⟩ :=
    returnEnabled_true hen2
  obtain ⟨im1, μ1, s1, regs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, s2, regs2, ⟨j2, LPC2⟩⟩ := st2
  simp only [st_stack, st_regs, st_pc, st_imem, pc_lab, SState_instr_lookup, instr_lookup]
    at hs1 hc1 hi1 hf1 hs2 hc2 hi2 hf2
  subst hs1 hs2
  simp only [returnsObservable, st_stack] at hob1 hob2
  simp only [returnedValuesDiffer, returnedAtom, st_stack, st_regs, hc1, hc2, bne_iff_ne,
    ne_eq] at hdiff
  -- the two top frames agree on the return address and the result register
  obtain ⟨hp, rfl⟩ := top_frames_eq hind hob1 hob2
  obtain ⟨rfl, rfl⟩ := Ptr_atom.PAtm.inj hp
  -- both buggy steps succeed
  obtain ⟨r1', hu1⟩ := exists_registerUpdate (rs := saved1) (r := rr1) (Atm a1 bot) (by simp [hsv1])
  obtain ⟨r2', hu2⟩ := exists_registerUpdate (rs := saved2) (r := rr1) (Atm a2 bot) (by simp [hsv2])
  have hst1 := fstep_Sb_BRet (σ' := rest1) (μ := μ1) (jp := jp1) hi1 hc1 hf1 hu1
  have hst2 := fstep_Sb_BRet (σ' := rest2) (μ := μ2) (jp := jp1) hi2 hc2 hf2 hu2
  -- the results hold different values at `bot` in register `rr1`, at the observable PC
  have hres : indist lab (St im1 μ1 (.ST rest1) r1' (PAtm jp1 L1))
      (St im2 μ2 (.ST rest2) r2' (PAtm jp1 L1)) = false := by
    cases h : indist lab (St im1 μ1 (.ST rest1) r1' (PAtm jp1 L1))
      (St im2 μ2 (.ST rest2) r2' (PAtm jp1 L1))
    · rfl
    · obtain ⟨-, -, -, -, hr⟩ := indist_St_low h hob1
      rw [regs_distinct hdiff (registerContent_update hu1) (registerContent_update hu2)] at hr
      cases hr
  unfold P Etna.Holds propSSNI_smart
  simp [hind, hw1, hw2, hst1, hst2, is_low_SState, st_pc, pc_lab, hob1, hres]

end IFC.Claims.OpBRet_10
