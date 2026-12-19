import EtnaLean.IFC.Claims.OpBCall_5.Step
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpBCall_5: bug soundness

`Valid x → member x = true → ¬ P x`. A member has st1 at a non-observable PC and both states at
a `BCall` with an observable target label. Under the buggy table both calls step (the side
condition is `TRUE`) and set the PC label to the target's label alone, so both results have an
observable PC. `propSSNI_smart` then takes the "st1 high, st1' low, st2' low" branch and compares
`indist lab st1' st2'`. With observable PCs that needs equal PCs (the targets), indistinguishable
registers (unchanged by the call), and indistinguishable stacks. The stacks are the input
stacks with one frame pushed on each, and `indist_list` on two conses needs the tails related.
b's `visibleDifference` breaks one of the three, so the answer is `some false`.
-/

namespace IFC.Claims.OpBCall_5
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-- What `lowTargetBCall` returning a target says about the state. -/
theorem lowTargetBCall_some {obs : Label} {st : SState} {t : Int × Label}
    (h : lowTargetBCall obs st = some t) :
    ∃ r1 r2 r3 addr Ll B K, SState_instr_lookup st = some (BCall r1 r2 r3) ∧
      registerContent (st_regs st) r1 = some (Atm (Vint addr) Ll) ∧
      registerContent (st_regs st) r2 = some (Atm (Vlab B) K) ∧
      flows Ll obs = true ∧ t = (addr, Ll) := by
  unfold lowTargetBCall at h
  split at h
  · rename_i r1 r2 r3 hi
    split at h
    · rename_i addr Ll B K h1 h2
      split at h
      · rename_i hl
        cases h
        exact ⟨r1, r2, r3, addr, Ll, B, K, hi, h1, h2, hl, rfl⟩
      · cases h
    · cases h
  · cases h

/-- Two `BCall` results with observable PCs are distinguishable when the targets, the registers
or the input stacks are. -/
theorem indist_bcallState_false {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory} {σ1 σ2 : Stack}
    {regs1 regs2 : regSet} {j1 j2 : Int} {LPC1 LPC2 : Label} {r1 r2 : regId}
    {a1 a2 : Int} {B1 B2 K1 K2 Ll1 Ll2 : Label} (hl : flows Ll1 lab = true)
    (hd : ((a1, Ll1) != (a2, Ll2)) = true ∨ indist_list indist_atom lab regs1 regs2 = false ∨
      indist_stack lab σ1 σ2 = false) :
    indist lab (bcallState im1 μ1 σ1 regs1 j1 LPC1 r1 a1 B1 K1 Ll1)
      (bcallState im2 μ2 σ2 regs2 j2 LPC2 r2 a2 B2 K2 Ll2) = false := by
  obtain ⟨s1⟩ := σ1
  obtain ⟨s2⟩ := σ2
  simp only [indist, bcallState, st_imem, st_mem, st_pc, st_stack, st_regs, pc_lab, hl,
    Bool.true_or, ite_true, indist_stack, unStack, indist_list_cons] at hd ⊢
  rcases hd with h | h | h
  · have hne : PAtm a1 Ll1 ≠ PAtm a2 Ll2 := by
      intro he; cases he; simp at h
    simp [hne]
  · simp [h]
  · simp [h]

/-- **BS, PROVED.** -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hhigh, hm⟩ := hm
  split at hm
  · rename_i t1 t2 ht1 ht2
    obtain ⟨r1, r2, r3, a1, Ll1, B1, K1, hi1, hr1, hk1, hl1, rfl⟩ := lowTargetBCall_some ht1
    obtain ⟨q1, q2, q3, a2, Ll2, B2, K2, hi2, hq1, hk2, hl2, rfl⟩ := lowTargetBCall_some ht2
    obtain ⟨im1, μ1, σ1, regs1, ⟨j1, LPC1⟩⟩ := st1
    obtain ⟨im2, μ2, σ2, regs2, ⟨j2, LPC2⟩⟩ := st2
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi1 hi2 hr1 hk1 hq1 hk2
    simp only [visibleDifference, st_regs, st_stack, Bool.or_eq_true, Bool.not_eq_true'] at hm
    have hd : ((a1, Ll1) != (a2, Ll2)) = true ∨ indist_list indist_atom lab regs1 regs2 = false ∨
        indist_stack lab σ1 σ2 = false := by
      rcases hm with (h | h) | h <;> simp [h]
    have hind := indist_bcallState_false (im1 := im1) (im2 := im2) (μ1 := μ1) (μ2 := μ2)
      (j1 := j1) (j2 := j2) (LPC1 := LPC1) (LPC2 := LPC2) (r1 := r3) (r2 := q3) (B1 := B1)
      (B2 := B2) (K1 := K1) (K2 := K2) hl1 hd
    simp only [Valid, validB] at hv
    simp only [is_low_SState, st_pc, pc_lab] at hhigh
    simp only [P, Etna.Holds, propSSNI_smart, hv, ite_true, fstep_Sb_BCall hi1 hr1 hk1,
      fstep_Sb_BCall hi2 hq1 hk2]
    simp only [is_low_SState, bcallState, st_pc, pc_lab, hhigh, hl1, hl2, Bool.false_eq_true,
      ite_false, ite_true]
    simp only [bcallState] at hind
    simp [hind]
  · cases hm

end IFC.Claims.OpBCall_5
