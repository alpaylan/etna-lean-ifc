import EtnaLean.IFC.Claims.OpBCall_4.Step
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpBCall_4: bug soundness

`Valid x → member x = true → ¬ P x`. In a member, both states are at a `BCall` with well-typed
operands. Under the buggy table both calls step (the side condition is `TRUE`), and both set the
PC label to `L`, which every observer sees. Whatever st1's PC was, `propSSNI_smart` answers
`some (indist lab st1' st2' && …)`. If st1's PC is observable, that is its first branch. If not,
st1' and st2' are both observable, and that is the "st1 high, st1' low, st2' low" branch. With
observable PCs, `indist` needs equal PCs (the targets), indistinguishable registers (the call
leaves them unchanged), and indistinguishable stacks. The stacks are the input stacks with one
frame pushed on each, and `indist_list` on two conses needs the tails related. Any of b's three
differences breaks one of these, so the answer is `some false`.
-/

namespace IFC.Claims.OpBCall_4
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-- What `bcallTarget` returning a target says about the state. -/
theorem bcallTarget_some {st : SState} {a : Int} (h : bcallTarget st = some a) :
    ∃ r1 r2 r3 Ll B K, SState_instr_lookup st = some (BCall r1 r2 r3) ∧
      registerContent (st_regs st) r1 = some (Atm (Vint a) Ll) ∧
      registerContent (st_regs st) r2 = some (Atm (Vlab B) K) := by
  unfold bcallTarget at h
  split at h
  · rename_i r1 r2 r3 hi
    split at h
    · rename_i addr Ll B K h1 h2
      cases h
      exact ⟨r1, r2, r3, Ll, B, K, hi, h1, h2⟩
    · cases h
  · cases h

/-- Two `BCall` results with PC label `L` are distinguishable when the targets, the registers
or the input stacks are. -/
theorem indist_bcallState_false {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory} {σ1 σ2 : Stack}
    {regs1 regs2 : regSet} {j1 j2 : Int} {LPC1 LPC2 : Label} {r1 r2 : regId}
    {a1 a2 : Int} {B1 B2 K1 K2 : Label}
    (hd : (a1 != a2) = true ∨ indist_list indist_atom lab regs1 regs2 = false ∨
      indist_stack lab σ1 σ2 = false) :
    indist lab (bcallState im1 μ1 σ1 regs1 j1 LPC1 r1 a1 B1 K1 .L)
      (bcallState im2 μ2 σ2 regs2 j2 LPC2 r2 a2 B2 K2 .L) = false := by
  obtain ⟨s1⟩ := σ1
  obtain ⟨s2⟩ := σ2
  simp only [indist, bcallState, st_imem, st_mem, st_pc, st_stack, st_regs, pc_lab, flows_L,
    Bool.true_or, ite_true, indist_stack, unStack, indist_list_cons] at hd ⊢
  rcases hd with h | h | h
  · have hne : PAtm a1 .L ≠ PAtm a2 .L := by
      intro he; cases he; simp at h
    simp [hne]
  · simp [h]
  · simp [h]

/-- **BS, PROVED.** -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member] at hm
  split at hm
  · rename_i a1 a2 ht1 ht2
    obtain ⟨r1, r2, r3, Ll1, B1, K1, hi1, hr1, hk1⟩ := bcallTarget_some ht1
    obtain ⟨q1, q2, q3, Ll2, B2, K2, hi2, hq1, hk2⟩ := bcallTarget_some ht2
    obtain ⟨im1, μ1, σ1, regs1, ⟨j1, LPC1⟩⟩ := st1
    obtain ⟨im2, μ2, σ2, regs2, ⟨j2, LPC2⟩⟩ := st2
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi1 hi2 hr1 hk1 hq1 hk2
    simp only [regsOrStackDistinguishable, st_regs, st_stack, Bool.or_eq_true,
      Bool.not_eq_true'] at hm
    have hind := indist_bcallState_false (lab := lab) (im1 := im1) (im2 := im2) (μ1 := μ1)
      (μ2 := μ2) (j1 := j1) (j2 := j2) (LPC1 := LPC1) (LPC2 := LPC2) (r1 := r3) (r2 := q3)
      (B1 := B1) (B2 := B2) (K1 := K1) (K2 := K2) (σ1 := σ1) (σ2 := σ2) (regs1 := regs1)
      (regs2 := regs2) (a1 := a1) (a2 := a2) (by rcases hm with h | h | h <;> simp [h])
    simp only [Valid, validB] at hv
    simp only [P, Etna.Holds, propSSNI_smart, hv, ite_true, fstep_Sb_BCall hi1 hr1 hk1,
      fstep_Sb_BCall hi2 hq1 hk2]
    simp only [is_low_SState, bcallState, st_pc, pc_lab, flows_L, ite_true]
    simp only [bcallState] at hind
    split <;> simp [hind]
  · cases hm

end IFC.Claims.OpBCall_4
