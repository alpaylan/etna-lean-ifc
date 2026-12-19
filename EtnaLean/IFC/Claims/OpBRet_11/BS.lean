import EtnaLean.IFC.Claims.OpBRet_11.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBRet_11: bug soundness

On an input in b, both states are at a `BRet` that can return (`canReturn`: the result register
exists in the current and saved registers, and the side condition holds), so both buggy steps
succeed (`canReturn_step`) and return to PCs labelled `bot`, which every observer sees. Whatever
the first state's PC label, `propSSNI_smart` then answers `some (indist lab st1' st2' && …)`
(observable PC: both step; non-observable PC: both results are observable). With observable PCs,
`indist` needs equal PCs, related stacks and related registers. The results' PCs are the return
addresses, their stacks the frames below, and their registers the saved registers updated at the
result register, so each of `framesDiffer`'s disjuncts makes `indist` false
(`returned_not_indist`).

`Valid` is used only for the precondition `if`; `highReturn` is not used. Only basic library
lemmas are used (`Lib/Lists.lean`, `indist_St_low`, `flows_bot`), none of the correctness
theorems.
-/

namespace IFC.Claims.OpBRet_11
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-! ## What b says -/

theorem atBRet_true {st : SState} (h : atBRet st = true) : SState_instr_lookup st = some BRet := by
  simpa [atBRet] using h

/-- A state at a `BRet` that can return steps under the buggy table: it pops the top frame,
writes the result into the saved registers and returns to the frame's address at label `bot`. -/
theorem canReturn_step {im : imem} {μ : memory} {below : List StackFrame} {regs saved : regSet}
    {j LPC jp LPC' rr B}
    (ha : atBRet (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: below)) regs (PAtm j LPC)) = true)
    (hc : canReturn (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: below)) regs (PAtm j LPC)) =
      true) :
    ∃ a r', registerUpdate saved rr a = some r' ∧
      fstep IFC.Sb_OpBRet_11.rules
          (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: below)) regs (PAtm j LPC)) =
        some (St im μ (.ST below) r' (PAtm jp bot)) := by
  have hi := atBRet_true ha
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  simp only [canReturn, topFrame, st_stack, st_regs, st_pc, unStack, List.head?_cons,
    pc_lab] at hc
  split at hc
  · rename_i a _ hr hs
    obtain ⟨v, R⟩ := a
    obtain ⟨r', hu⟩ := exists_registerUpdate (rs := saved) (r := rr) (Atm v B) (by simp [hs])
    refine ⟨Atm v B, r', hu, ?_⟩
    rw [fstep_Sb_BRet hi hr]
    simp [atom_lab] at hc
    simp [hc, hu]
  · cases hc

/-- `savedDiffer` names an index, neither result register, where the saved registers hold
distinguishable atoms. -/
theorem savedDiffer_true {lab : Label} {r1 r2 : regId} :
    ∀ {n : Int} {rs1 rs2 : regSet}, savedDiffer lab r1 r2 n rs1 rs2 = true →
      ∃ k : Nat, n + k ≠ r1 ∧ n + k ≠ r2 ∧ ∃ a1 a2, rs1[k]? = some a1 ∧ rs2[k]? = some a2 ∧
        indist_atom lab a1 a2 = false
  | n, [], rs2, h => by cases rs2 <;> simp [savedDiffer] at h
  | n, _ :: _, [], h => by simp [savedDiffer] at h
  | n, a1 :: rs1, a2 :: rs2, h => by
    simp only [savedDiffer, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨0, by simpa using h1, by simpa using h2, a1, a2, rfl, rfl, h3⟩
    · obtain ⟨k, hk1, hk2, b1, b2, hb1, hb2, hb⟩ := savedDiffer_true h
      exact ⟨k + 1, by omega, by omega, b1, b2, by simpa using hb1, by simpa using hb2, hb⟩

/-- Two returns to `bot`-labelled PCs, from frames that differ as `framesDiffer` says, give
distinguishable states. -/
theorem returned_not_indist {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory}
    {below1 below2 : List StackFrame} {rs1 rs2 r1' r2' : regSet} {j1 j2 : Int} {rr1 rr2 : regId}
    {a1 a2 : Atom} (hu1 : registerUpdate rs1 rr1 a1 = some r1')
    (hu2 : registerUpdate rs2 rr2 a2 = some r2')
    (hd : (j1 != j2 || rs1.length != rs2.length || savedDiffer lab rr1 rr2 0 rs1 rs2 ||
      !indist_stack lab (.ST below1) (.ST below2)) = true) :
    indist lab (St im1 μ1 (.ST below1) r1' (PAtm j1 bot))
      (St im2 μ2 (.ST below2) r2' (PAtm j2 bot)) = false := by
  cases h : indist lab (St im1 μ1 (.ST below1) r1' (PAtm j1 bot))
      (St im2 μ2 (.ST below2) r2' (PAtm j2 bot))
  · rfl
  · obtain ⟨-, -, hpc, hstk, hregs⟩ := indist_St_low h (flows_bot lab)
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hd
    rcases hd with ((hj | hl) | hs) | hb
    · exact absurd (PAtm.inj hpc).1 hj
    · have := indist_list_length hregs
      rw [update_list_Z_length hu1, update_list_Z_length hu2] at this
      exact absurd this hl
    · obtain ⟨k, hk1, hk2, b1, b2, hb1, hb2, hb⟩ := savedDiffer_true hs
      have e1 := nth_error_Z_update hu1 k
      have e2 := nth_error_Z_update hu2 k
      simp only [Int.zero_add] at hk1 hk2
      simp only [hk1, hk2, ite_false, nth_error_Z_eq, Int.natCast_nonneg, ite_true,
        Int.toNat_natCast, hb1, hb2] at e1 e2
      have hi := indist_list_getElem? hregs k
      rw [e1, e2] at hi
      rw [show indist_atom lab b1 b2 = true from hi] at hb
      cases hb
    · rw [indist_stack_iff, hstk] at hb
      cases hb

/-! ## Bug soundness -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro ⟨lab, st1, st2⟩ hv hm
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hw1⟩, hw2⟩ := hv
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨ha1, ha2⟩, hc1⟩, hc2⟩, -⟩, hfd⟩ := hm
  obtain ⟨im1, μ1, ⟨s1⟩, regs1, ⟨k1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, regs2, ⟨k2, LPC2⟩⟩ := st2
  obtain _ | ⟨⟨⟨j1, l1⟩, rs1, rr1, B1⟩, below1⟩ := s1
  · simp [framesDiffer, st_stack, unStack] at hfd
  obtain _ | ⟨⟨⟨j2, l2⟩, rs2, rr2, B2⟩, below2⟩ := s2
  · simp [framesDiffer, st_stack, unStack] at hfd
  simp only [framesDiffer, st_stack, unStack] at hfd
  obtain ⟨_, r1', hu1, hs1⟩ := canReturn_step ha1 hc1
  obtain ⟨_, r2', hu2, hs2⟩ := canReturn_step ha2 hc2
  have hres := returned_not_indist (im1 := im1) (im2 := im2) (μ1 := μ1) (μ2 := μ2) hu1 hu2 hfd
  unfold P Etna.Holds propSSNI_smart
  simp [hind, hw1, hw2, hs1, hs2, is_low_SState, st_pc, pc_lab, hres, flows_bot]

end IFC.Claims.OpBRet_11
