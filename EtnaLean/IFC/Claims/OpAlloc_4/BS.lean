import EtnaLean.IFC.Claims.OpAlloc_4.Common
import EtnaLean.IFC.Lib.Reach
/-!
# IFC/OpAlloc_4: bug soundness

Under the buggy table both states of an input in b step at their `Alloc` to a PC labelled
`bot` (`fstep_alloc`). Both results then have an observable PC, so whichever branch
`propSSNI_smart` takes it answers `some (indist st1' st2' && well_formed st1' && well_formed st2')`
(`propSSNI_smart_of_bot_steps`). b's three disjuncts make one conjunct false:
- st1's (or st2's) PC label does not flow to `K ⊔ K'`: at observer `K ⊔ K'` the registers of the
  result are roots, the new pointer is observable, and the new frame's stamp `K ⊔ K' ⊔ LPC` does
  not flow to `K ⊔ K'`, so the result is not well formed (`not_well_formed_of_alloc`);
- the PC indices, the stacks, or a register other than `r3` differ: the results have equal-label
  observable PCs, so `indist` compares exactly these and fails (`not_indist_of_differ`).
-/

namespace IFC.Claims.OpAlloc_4
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- When both states step to an observable-at-every-label PC, SSNI_smart compares the results. -/
theorem propSSNI_smart_of_bot_steps {lab : Label} {st1 st2 st1' st2' : SState}
    (hv : Valid (.Var lab st1 st2))
    (hs1 : fstep IFC.Sb_OpAlloc_4.rules st1 = some st1')
    (hs2 : fstep IFC.Sb_OpAlloc_4.rules st2 = some st2')
    (hp1 : pc_lab (st_pc st1') = bot) (hp2 : pc_lab (st_pc st2') = bot) :
    propSSNI_smart IFC.Sb_OpAlloc_4.rules (.Var lab st1 st2) =
      some (indist lab st1' st2' && well_formed st1' && well_formed st2') := by
  simp only [Valid, validB] at hv
  unfold propSSNI_smart
  simp [hv, hs1, hs2, is_low_SState, hp1, hp2, flows_bot]

/-- A result of the buggy `Alloc` whose old PC label does not flow to `K ⊔ K'` is not well
formed: its new pointer, labelled `K ⊔ K'`, is a root at observer `K ⊔ K'` (the PC is `bot`) and
the frame it points to is stamped `K ⊔ K' ⊔ LPC`. -/
theorem not_well_formed_of_alloc {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K K' : Label} {dfp : mframe} {n : Nat} (hn : n < r.length)
    (hd : dfp.2 = join K (join K' LPC)) (hab : flows LPC (join K K') = false) :
    well_formed (St im μ σ (r.set n (Atm (Vptr (Ptr dfp 0)) (join K K'))) (PAtm j bot)) = false := by
  cases hw : well_formed (St im μ σ (r.set n (Atm (Vptr (Ptr dfp 0)) (join K K'))) (PAtm j bot))
  · rfl
  · have hr : Reach (join K K') (St im μ σ (r.set n (Atm (Vptr (Ptr dfp 0)) (join K K')))
        (PAtm j bot)) dfp :=
      Reach.root (Or.inl ⟨flows_bot _, List.mem_set hn _⟩) ⟨0, _, rfl, flows_refl _⟩
    have h := well_formed_iff.1 hw _ _ hr
    rw [hd, ← join_assoc, flows_join, flows_refl, hab] at h
    cases h

/-- `regsDifferOutside` is `false` on equal-length register files that are `indist_atom` at
every position other than `r3` (position `k` is register `n + k`). -/
theorem regsDifferOutside_false {lab : Label} {r3 : regId} {rs1 rs2 : regSet} {n : Int}
    (hl : rs1.length = rs2.length)
    (h : ∀ k (h1 : k < rs1.length) (h2 : k < rs2.length), n + k ≠ r3 →
      indist_atom lab rs1[k] rs2[k] = true) :
    regsDifferOutside lab r3 n rs1 rs2 = false := by
  induction rs1 generalizing rs2 n with
  | nil => cases rs2 <;> simp_all [regsDifferOutside]
  | cons a1 rs1 ih =>
    cases rs2 with
    | nil => simp at hl
    | cons a2 rs2 =>
      have ht : regsDifferOutside lab r3 (n + 1) rs1 rs2 = false := by
        refine ih (by simpa using hl) fun k h1 h2 hk => ?_
        have := h (k + 1) (by simpa using h1) (by simpa using h2) (by omega)
        simpa using this
      simp only [regsDifferOutside, ht, Bool.or_false]
      by_cases hn : n = r3
      · simp [hn]
      · have h0 : indist_atom lab a1 a2 = true := by
          exact h 0 (by simp) (by simp) (by simpa using hn)
        simp [h0]

/-- Register files that differ outside `r3` stay distinguishable after both set `r3`. -/
theorem not_indist_set_of_differ {lab : Label} {r3 : regId} (h0 : 0 ≤ r3) {rs1 rs2 : regSet}
    (hd : regsDifferOutside lab r3 0 rs1 rs2 = true) (a1 a2 : Atom) :
    indist_list indist_atom lab (rs1.set r3.toNat a1) (rs2.set r3.toNat a2) = false := by
  cases hi : indist_list indist_atom lab (rs1.set r3.toNat a1) (rs2.set r3.toNat a2)
  · rfl
  · have hf : regsDifferOutside lab r3 0 rs1 rs2 = false := by
      apply regsDifferOutside_false
      · simpa using indist_list_length hi
      · intro k h1 h2 hk
        have hk' : r3.toNat ≠ k := by have := Int.toNat_of_nonneg h0; omega
        have := indist_list_getElem? hi k
        simp only [List.getElem?_set_ne hk', List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2] at this
        simpa [indist_option] using this
    rw [hf] at hd; cases hd

/-- Two results of the buggy `Alloc` (PC label `bot`) are distinguishable when the old PC
indices, stacks, or registers other than `r3` differ. -/
theorem not_indist_of_differ {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory} {s1 s2 : List StackFrame}
    {rs1 rs2 : regSet} {j1 j2 : Int} {r3 : regId} (h0 : 0 ≤ r3) (a1 a2 : Atom)
    (hd : (j1 != j2 || !indist_stack lab (.ST s1) (.ST s2) ||
      regsDifferOutside lab r3 0 rs1 rs2) = true) :
    indist lab (St im1 μ1 (.ST s1) (rs1.set r3.toNat a1) (PAtm (j1 + 1) bot))
      (St im2 μ2 (.ST s2) (rs2.set r3.toNat a2) (PAtm (j2 + 1) bot)) = false := by
  cases hi : indist lab (St im1 μ1 (.ST s1) (rs1.set r3.toNat a1) (PAtm (j1 + 1) bot))
      (St im2 μ2 (.ST s2) (rs2.set r3.toNat a2) (PAtm (j2 + 1) bot))
  · rfl
  · obtain ⟨-, -, hpc, hs, hr⟩ := indist_St_low hi (flows_bot lab)
    simp only [PAtm.injEq, and_true] at hpc
    have hj : j1 = j2 := by omega
    simp [hj, indist_stack_iff, hs] at hd
    rw [not_indist_set_of_differ h0 hd a1 a2] at hr
    cases hr

/-- **Bug soundness**: b only selects valid inputs on which SSNI_smart fails under the buggy
table. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x := by
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ := x
  simp only [member] at hb
  split at hb
  · rename_i r1 r2 r3 i2 hi1 hi2
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨rfl, hb⟩ := hb
    split at hb
    · rename_i K1 K1' K2 K2' ho1 ho2
      obtain ⟨d1, μ1', hd1, hn1, hs1, -⟩ := fstep_alloc hi1 ho1
      obtain ⟨d2, μ2', hd2, hn2, hs2, -⟩ := fstep_alloc hi2 ho2
      have h0 : 0 ≤ r3 := by
        obtain ⟨_, _, _, _, _, h3⟩ := of_allocOperandLabels ho1
        exact (registerContent_isSome_iff.1 h3).1
      unfold P Etna.Holds
      rw [propSSNI_smart_of_bot_steps hv hs1 hs2 rfl rfl]
      simp only [Bool.or_eq_true, pcAboveOperands, highPcHidesDifference, st_pc, pc_lab,
        st_stack, st_regs, Bool.not_eq_true', Bool.and_eq_true] at hb
      rcases hb with (hab | hab) | ⟨-, hdiff⟩
      · simp [not_well_formed_of_alloc hn1 hd1 hab]
      · simp [not_well_formed_of_alloc hn2 hd2 hab]
      · simp [not_indist_of_differ h0 _ _ (by simpa using hdiff)]
    · cases hb
  · cases hb

end IFC.Claims.OpAlloc_4
