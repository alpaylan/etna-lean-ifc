import EtnaLean.IFC.Claims.OpBCall_2.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBCall_2: bug soundness

`Valid x → member x = true → ¬ P x`. A member has st1 at a non-observable PC `LPC` and at a
`BCall` whose label argument has an observable label `K`. Under the buggy table the call steps
(the side condition is `TRUE`), pushes a frame with return label `K`, and sets the PC label to
`Ll ⊔ LPC`, still not observable. `propSSNI_smart` then takes the "st1 high, st1' high" branch
and answers `some (indist lab st1 st1' && …)`. Both PCs are high, so `indist` compares the
`cropTop`s of the stacks. The new frame's return label `K` is observable, so `cropTop` keeps the
whole new stack (`|σ| + 1` frames), while `cropTop σ` has at most `|σ|` frames: the lengths
differ and `indist` is false.
-/

namespace IFC.Claims.OpBCall_2
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-- What `bcallArgLabel` returning a label says about the state. -/
theorem bcallArgLabel_some {st : SState} {K : Label} (h : bcallArgLabel st = some K) :
    ∃ r1 r2 r3 addr Ll B, SState_instr_lookup st = some (BCall r1 r2 r3) ∧
      registerContent (st_regs st) r1 = some (Atm (Vint addr) Ll) ∧
      registerContent (st_regs st) r2 = some (Atm (Vlab B) K) := by
  unfold bcallArgLabel at h
  split at h
  · rename_i r1 r2 r3 hi
    split at h
    · rename_i addr Ll B K' h1 h2
      cases h
      exact ⟨r1, r2, r3, addr, Ll, B, hi, h1, h2⟩
    · cases h
  · cases h

theorem cropTop_length_le (lab : Label) (s : List StackFrame) :
    (cropTop lab s).length ≤ s.length := by
  simp only [cropTop, List.length_drop]; omega

/-- The new PC label `Ll ⊔ LPC` is not observable when `LPC` is not. -/
theorem flows_join_high {LPC lab : Label} (Ll : Label) (h : flows LPC lab = false) :
    flows (join Ll LPC) lab = false := by
  cases hj : flows (join Ll LPC) lab
  · rfl
  · rw [flows_of_join_right hj] at h; exact h

/-- Two lists of different lengths are not `indist_list`. -/
theorem indist_list_of_length_ne {A : Type} {ind : Label → A → A → Bool} {lab : Label}
    {l1 l2 : List A} (h : l1.length ≠ l2.length) : indist_list ind lab l1 l2 = false := by
  cases hi : indist_list ind lab l1 l2
  · rfl
  · exact absurd (indist_list_length hi) h

/-- A high-PC state is distinguishable from its buggy `BCall` result when the pushed return
label `K` is observable: `cropTop` keeps the new frame and the whole old stack. -/
theorem indist_bcallState_false {lab : Label} {im : imem} {μ : memory} {σ : Stack}
    {regs : regSet} {r3 : regId} {addr : Int} {B Ll K : Label}
    {j : Int} {LPC : Label} (hpc : flows LPC lab = false) (hK : flows K lab = true) :
    indist lab (St im μ σ regs (PAtm j LPC))
      (bcallState im μ σ regs j LPC r3 addr B Ll K) = false := by
  obtain ⟨s⟩ := σ
  have hjoin := flows_join_high Ll hpc
  have hcrop : cropTop lab (SF (PAtm (j + 1) K) regs r3 B :: s) =
      SF (PAtm (j + 1) K) regs r3 B :: s := by
    rw [cropTop_cons]; simp [sfLow, hK]
  have hlen : (cropTop lab s).length ≠ (SF (PAtm (j + 1) K) regs r3 B :: s).length := by
    have := cropTop_length_le lab s
    simp only [List.length_cons]; omega
  simp only [indist, bcallState, st_imem, st_mem, st_pc, st_stack, pc_lab, unStack, hpc, hjoin,
    Bool.false_or, Bool.false_eq_true, ite_false, hcrop, indist_list_of_length_ne hlen,
    Bool.and_false]

/-- **BS, PROVED.** -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, highPcCallWithLowArgLabel, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hhigh, hm⟩ := hm
  split at hm
  · rename_i K hK1
    obtain ⟨r1, r2, r3, addr, Ll, B, hi, hr1, hr2⟩ := bcallArgLabel_some hK1
    obtain ⟨im, μ, σ, regs, ⟨j, LPC⟩⟩ := st1
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi hr1 hr2
    simp only [is_low_SState, st_pc, pc_lab] at hhigh
    have hind := indist_bcallState_false (im := im) (μ := μ) (σ := σ) (regs := regs) (r3 := r3)
      (addr := addr) (B := B) (Ll := Ll) (j := j) hhigh hm
    have hjoin := flows_join_high Ll hhigh
    simp only [Valid, validB] at hv
    simp only [P, Etna.Holds, propSSNI_smart, hv, ite_true, fstep_Sb_BCall hi hr1 hr2]
    simp only [is_low_SState, bcallState, st_pc, pc_lab, hhigh, hjoin, Bool.false_eq_true,
      ite_false]
    simp only [bcallState] at hind
    simp [hind]
  · cases hm

end IFC.Claims.OpBCall_2
