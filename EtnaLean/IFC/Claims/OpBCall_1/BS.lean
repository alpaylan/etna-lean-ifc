import EtnaLean.IFC.Claims.OpBCall_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBCall_1: bug soundness

`Valid x → member x = true → ¬ P x`. A member has st1 at a `BCall r1 r2 _` with an integer in
`r1` and a label in `r2`, so st1 steps under the buggy table and pushes a frame whose return
address is labelled `L`, observable at every label.
- (a) st1's PC is not observable. The new PC `Ll ⊔ LPC` is not observable either, so
  `propSSNI_smart` compares `indist lab st1 st1'`, i.e. the `cropTop`s of the two stacks. The
  pushed frame is observable, so `cropTop` keeps all of st1's stack, which is one frame longer than
  the input stack, and the input's `cropTop` is no longer than the input stack: the lengths differ
  (`indist_bcall_high_false`).
- (b) st1's PC is observable and the label values in `r2` differ. Validity gives st2 the same
  instruction memory and PC, so st2 runs the same `BCall` (its operands have the right shapes by
  b). Both results have an observable top frame, so `indist` (in either branch of its PC test)
  compares the result labels, which differ (`indist_bcall_frames_false`).
-/

namespace IFC.Claims.OpBCall_1
open IFC IFC.Lib Instr OpCode Value Atom Ptr_atom StackFrame Stack SState

/-- What `bcallReady` returning the operand registers says about the state. -/
theorem bcallReady_some {st : SState} {r1 r2 : regId} (h : bcallReady st = some (r1, r2)) :
    ∃ r3 addr Ll B K, SState_instr_lookup st = some (BCall r1 r2 r3) ∧
      registerContent (st_regs st) r1 = some (Atm (Vint addr) Ll) ∧
      registerContent (st_regs st) r2 = some (Atm (Vlab B) K) := by
  unfold bcallReady at h
  split at h
  · rename_i q1 q2 r3 hi
    split at h
    · rename_i hc
      cases h
      simp only [holdsInt, heldLabel, Bool.and_eq_true, Option.isSome_iff_exists] at hc
      obtain ⟨h1, B, h2⟩ := hc
      split at h1
      · rename_i addr Ll hr1
        split at h2
        · rename_i B' K hr2
          exact ⟨r3, addr, Ll, B', K, hi, hr1, hr2⟩
        · cases h2
      · cases h1
    · cases h
  · cases h

/-- What `calleeLabelsDiffer` says: st2's `r1` holds an integer, both `r2`s hold labels, and the
label values differ. -/
theorem calleeLabelsDiffer_true {st1 st2 : SState} {r1 r2 : regId}
    (h : calleeLabelsDiffer st1 st2 r1 r2 = true) :
    (∃ addr Ll, registerContent (st_regs st2) r1 = some (Atm (Vint addr) Ll)) ∧
      ∃ B1 K1 B2 K2, registerContent (st_regs st1) r2 = some (Atm (Vlab B1) K1) ∧
        registerContent (st_regs st2) r2 = some (Atm (Vlab B2) K2) ∧ B1 ≠ B2 := by
  simp only [calleeLabelsDiffer, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · unfold holdsInt at h1
    split at h1
    · rename_i addr Ll hr; exact ⟨addr, Ll, hr⟩
    · cases h1
  · split at h2
    · rename_i B1 B2 hb1 hb2
      unfold heldLabel at hb1 hb2
      split at hb1
      · rename_i B1' K1 hr1
        cases hb1
        split at hb2
        · rename_i B2' K2 hr2
          cases hb2
          exact ⟨B1, K1, B2, K2, hr1, hr2, by simpa using h2⟩
        · cases hb2
      · cases hb1
    · cases h2

/-- A frame whose return address is labelled `L` is observable, so `cropTop` keeps it and all
below it. -/
theorem cropTop_cons_L (lab : Label) (k : Int) (rs : regSet) (x : regId) (B : Label)
    (s : List StackFrame) : cropTop lab (SF (PAtm k .L) rs x B :: s) = SF (PAtm k .L) rs x B :: s := by
  rw [cropTop_cons]; simp [sfLow, flows_L]

theorem cropTop_length_le (lab : Label) (s : List StackFrame) : (cropTop lab s).length ≤ s.length := by
  simp [cropTop, List.length_drop]

/-- (a) A buggy call from a non-observable PC is distinguishable from its input: the result's
`cropTop` is the whole input stack plus the pushed frame. -/
theorem indist_bcall_high_false {lab : Label} {im : imem} {μ : memory} {σ : Stack} {regs : regSet}
    {j : Int} {LPC : Label} {r3 : regId} {addr : Int} {Ll B : Label}
    (hh : flows LPC lab = false) :
    indist lab (St im μ σ regs (PAtm j LPC)) (bcallState im μ σ regs j LPC r3 addr Ll B .L) = false := by
  obtain ⟨s⟩ := σ
  have hj : flows (join Ll LPC) lab = false := by simp [flows_join, hh]
  have hlen : indist_list indist_stackFrame lab (cropTop lab s)
      (SF (PAtm (j + 1) .L) regs r3 B :: s) = false := by
    cases hi : indist_list indist_stackFrame lab (cropTop lab s) (SF (PAtm (j + 1) .L) regs r3 B :: s)
    · rfl
    · have := indist_list_length hi
      have := cropTop_length_le lab s
      simp at *; omega
  simp only [indist, bcallState, st_imem, st_mem, st_pc, st_stack, st_regs, pc_lab, hh, hj,
    Bool.or_false, Bool.false_eq_true, ite_false, unStack, cropTop_cons_L, hlen, Bool.and_false]

/-- (b) Two buggy calls with different result labels are distinguishable: both top frames are
observable. -/
theorem indist_bcall_frames_false {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory}
    {σ1 σ2 : Stack} {regs1 regs2 : regSet} {j1 j2 : Int} {LPC1 LPC2 : Label} {x1 x2 : regId}
    {a1 a2 : Int} {Ll1 Ll2 B1 B2 : Label} (hB : B1 ≠ B2) :
    indist lab (bcallState im1 μ1 σ1 regs1 j1 LPC1 x1 a1 Ll1 B1 .L)
      (bcallState im2 μ2 σ2 regs2 j2 LPC2 x2 a2 Ll2 B2 .L) = false := by
  obtain ⟨s1⟩ := σ1
  obtain ⟨s2⟩ := σ2
  have hf : indist_stackFrame lab (SF (PAtm (j1 + 1) .L) regs1 x1 B1)
      (SF (PAtm (j2 + 1) .L) regs2 x2 B2) = false := by
    simp [indist_stackFrame, pc_lab, flows_L, hB]
  simp only [indist, bcallState, st_imem, st_mem, st_pc, st_stack, st_regs, indist_stack, unStack,
    cropTop_cons_L, indist_list_cons, hf, Bool.false_and, Bool.and_false]
  split <;> simp

/-- **BS, PROVED.** -/
theorem bug_soundness (x : Input) (hv : Valid x) (hm : member x = true) : ¬ P x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member] at hm
  split at hm
  · rename_i r1 r2 hr
    obtain ⟨r3, a1, Ll1, B1, K1, hi1, hr1, hk1⟩ := bcallReady_some hr
    obtain ⟨im1, μ1, σ1, regs1, ⟨j1, LPC1⟩⟩ := st1
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi1 hr1 hk1
    simp only [Valid, validB] at hv
    simp only [P, Etna.Holds, propSSNI_smart, hv, ite_true, fstep_Sb_BCall hi1 hr1 hk1]
    cases hlow : is_low_SState (St im1 μ1 σ1 regs1 (PAtm j1 LPC1)) lab
    · -- (a) a call from a non-observable PC
      simp only [is_low_SState, st_pc, pc_lab] at hlow
      have hj : flows (join Ll1 LPC1) lab = false := by simp [flows_join, hlow]
      have hind := indist_bcall_high_false (im := im1) (μ := μ1) (σ := σ1) (regs := regs1)
        (j := j1) (r3 := r3) (addr := a1) (Ll := Ll1) (B := B1) hlow
      simp only [bcallState] at hind
      simp [is_low_SState, bcallState, st_pc, pc_lab, hj, hind]
    · -- (b) a call from an observable PC, with different result labels
      simp only [hlow, Bool.not_true, Bool.false_or] at hm
      obtain ⟨⟨a2, Ll2, hq1⟩, B1', K1', B2, K2, hk1', hk2, hB⟩ := calleeLabelsDiffer_true hm
      simp only [st_regs, hk1, Option.some.injEq, Atom.Atm.injEq, Value.Vlab.injEq] at hk1'
      obtain ⟨rfl, rfl⟩ := hk1'
      obtain ⟨im2, μ2, σ2, regs2, pc2⟩ := st2
      simp only [st_regs] at hq1 hk2
      simp only [Bool.and_eq_true] at hv
      obtain ⟨σ1'⟩ := σ1
      obtain ⟨σ2'⟩ := σ2
      simp only [is_low_SState, st_pc, pc_lab] at hlow
      obtain ⟨rfl, -, rfl, -, -⟩ := indist_St_low hv.1.1 hlow
      have hind := indist_bcall_frames_false (lab := lab) (im1 := im1) (im2 := im1) (μ1 := μ1)
        (μ2 := μ2) (σ1 := .ST σ1') (σ2 := .ST σ2') (regs1 := regs1) (regs2 := regs2) (j1 := j1)
        (j2 := j1) (LPC1 := LPC1) (LPC2 := LPC1) (x1 := r3) (x2 := r3) (a1 := a1) (a2 := a2)
        (Ll1 := Ll1) (Ll2 := Ll2) hB
      simp [fstep_Sb_BCall hi1 hq1 hk2, hind]
  · cases hm

end IFC.Claims.OpBCall_1
