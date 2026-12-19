import EtnaLean.IFC.Claims.OpNop_1.Step
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpNop_1: bug soundness

A member has both states at a `Nop`, the first under a PC that `lab` cannot see. The buggy step
labels both new PCs `L`, which `lab` sees, so `propSSNI_smart` takes its "high to low" branch
and compares the two results with `indist` through its low branch: equal PCs, `indist_stack` and
`indist_list indist_atom` on the registers. The step leaves the stacks and registers alone and
adds one to both PC indices, so each disjunct of `lowViewDiffers` falsifies one of these
(`indist_nopStep_bot`), and the answer is `some false`. Validity is used only to pass the
precondition of `propSSNI_smart`.
-/

namespace IFC.Claims.OpNop_1
open IFC Etna Instr Ptr_atom SState

/-- After a buggy `Nop` step the PC is observable at every label. -/
theorem is_low_nopStep_bot (lab : Label) (st : SState) :
    is_low_SState (nopStep bot st) lab = true := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  exact Lib.flows_bot lab

/-- Two results of buggy `Nop` steps are distinguishable when the states differ in their PC
index, stack or registers. -/
theorem indist_nopStep_bot {lab : Label} {st1 st2 : SState}
    (hd : lowViewDiffers lab st1 st2 = true) :
    indist lab (nopStep bot st1) (nopStep bot st2) = false := by
  obtain ⟨im1, μ1, σ1, r1, ⟨j1, L1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, r2, ⟨j2, L2⟩⟩ := st2
  simp only [lowViewDiffers, pcIndex, st_pc, st_stack, st_regs, Bool.or_eq_true] at hd
  simp only [indist, nopStep, st_pc, st_stack, st_regs, pc_lab, Lib.flows_bot, Bool.true_or,
    ite_true, Bool.and_eq_false_iff]
  right
  rcases hd with (hd | hd) | hd
  · left; left
    have hj : j1 + 1 ≠ j2 + 1 := by simp at hd; omega
    simpa using hj
  · left; right; simpa using hd
  · right; simpa using hd

/-- **BS, PROVED.** -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro ⟨lab, st1, st2⟩ hv hm
  simp only [Valid, validB] at hv
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨h1, h2⟩, hh⟩, hd⟩ := hm
  have hh' : is_low_SState st1 lab = false := by simpa [pcHigh] using hh
  unfold P Holds
  simp only [propSSNI_smart, hv, ite_true, fstep_nop_Sb h1, fstep_nop_Sb h2, hh',
    is_low_nopStep_bot, indist_nopStep_bot hd, Bool.false_and, Bool.false_eq_true, ite_false]
  simp

end IFC.Claims.OpNop_1
