import EtnaLean.IFC.Claims.OpStore_5.Step
import EtnaLean.IFC.Lib.Reach
/-!
# IFC/OpStore_5: bug soundness

On a member, both states run an enabled `Store`, and under the buggy table both results have the
PC label `L`, observable at every level. So whichever branch `propSSNI_smart` takes, it answers
`indist lab st1' st2' && well_formed st1' && well_formed st2'` (`propSSNI_low_results`), and each
disjunct of b makes one conjunct false:
- (A) the observable result PCs make `indist` compare the PC addresses, stacks and registers,
  which the inputs (and so the results) differ in (`indist_results_false`);
- (B) with the PC label `L`, the registers are roots at every level, so a register pointer
  observable at `l` into a block stamped above `l` breaks `well_formed`
  (`well_formed_false_of_regsPointAboveStamp`).
-/

namespace IFC.Claims.OpStore_5
open IFC Etna IFC.Lib Value Atom Pointer Ptr_atom SState Instr Variation

/-- When both states step to PCs observable at `lab`, `propSSNI_smart` answers the
indistinguishability and well-formedness of the results, in either branch. -/
theorem propSSNI_low_results {t : table} {lab : Label} {st1 st2 st1' st2' : SState}
    (hv : (indist lab st1 st2 && well_formed st1 && well_formed st2) = true)
    (h1 : fstep t st1 = some st1') (h2 : fstep t st2 = some st2')
    (hl1 : is_low_SState st1' lab = true) (hl2 : is_low_SState st2' lab = true) :
    propSSNI_smart t (Var lab st1 st2) =
      some (indist lab st1' st2' && well_formed st1' && well_formed st2') := by
  unfold propSSNI_smart
  cases is_low_SState st1 lab <;> simp [hv, h1, h2, hl1, hl2]

theorem is_low_PAtm_L (lab : Label) (im : imem) (μ : memory) (σ : Stack) (r : regSet) (j : Int) :
    is_low_SState (St im μ σ r (PAtm j .L)) lab = true := flows_L lab

/-- (A): once both PCs are observable, `indist` compares PC addresses, stacks and registers. -/
theorem indist_results_false {lab : Label} {im1 im2 : imem} {μ1 μ2 μ1' μ2' : memory}
    {σ1 σ2 : Stack} {r1 r2 : regSet} {j1 j2 : Int} {LPC1 LPC2 : Label}
    (hd : hiddenPartsDiffer lab (St im1 μ1 σ1 r1 (PAtm j1 LPC1))
      (St im2 μ2 σ2 r2 (PAtm j2 LPC2)) = true) :
    indist lab (St im1 μ1' σ1 r1 (PAtm (j1 + 1) .L)) (St im2 μ2' σ2 r2 (PAtm (j2 + 1) .L)) =
      false := by
  simp only [hiddenPartsDiffer, pcAddr, st_pc, st_stack, st_regs, Bool.or_eq_true, bne_iff_ne,
    ne_eq, Bool.not_eq_true'] at hd
  simp only [indist, st_pc, st_stack, st_regs, pc_lab, flows_L, Bool.true_or, ite_true,
    Bool.and_eq_false_iff]
  right
  rcases hd with (hd | hd) | hd
  · left; left
    simp only [beq_eq_false_iff_ne, ne_eq, Ptr_atom.PAtm.injEq, and_true]
    omega
  · left; right; exact hd
  · right; exact hd

/-- (B): under a PC labelled `L`, a register pointer observable at `l` into a block stamped above
`l` is a reachable root at `l`. -/
theorem well_formed_false_of_regsPointAboveStamp {l : Label} {im : imem} {μ : memory} {σ : Stack}
    {r : regSet} {j : Int} (h : regsPointAboveStamp l r = true) :
    well_formed (St im μ σ r (PAtm j .L)) = false := by
  cases hw : well_formed (St im μ σ r (PAtm j .L)) with
  | false => rfl
  | true =>
  exfalso
  obtain ⟨⟨v, la⟩, ha, hp⟩ := List.any_eq_true.1 h
  rcases v with _ | ⟨⟨b, i⟩⟩ | _
  · simp at hp
  · simp only [Memory.stamp, isLow, Bool.and_eq_true, Bool.not_eq_true'] at hp
    have hroot : RootAtom l (St im μ σ r (PAtm j .L)) (Atm (Vptr (Ptr b i)) la) :=
      Or.inl ⟨flows_L l, ha⟩
    have := well_formed_iff.1 hw l b (Reach.root hroot ⟨i, la, rfl, hp.1⟩)
    rw [hp.2] at this
    cases this
  · simp at hp

theorem regsPointAboveStamp_of_hidden {st : SState} (h : hiddenRegsPointAboveStamp st = true) :
    ∃ l, regsPointAboveStamp l (st_regs st) = true := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at hl
  exact ⟨l, hl.2⟩

/-- **Bug soundness.** -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, st1, st2⟩ hv hm hP
  obtain ⟨im1, μ1, σ1, r1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, r2, ⟨j2, LPC2⟩⟩ := st2
  simp only [member, Bool.and_eq_true, Bool.or_eq_true] at hm
  obtain ⟨⟨he1, he2⟩, hm⟩ := hm
  obtain ⟨μ1', hb1, -⟩ := fstep_Sb_of_storeEnabled he1
  obtain ⟨μ2', hb2, -⟩ := fstep_Sb_of_storeEnabled he2
  have hres := propSSNI_low_results hv hb1 hb2 (is_low_PAtm_L ..) (is_low_PAtm_L ..)
  apply hP
  rw [hres]
  rcases hm with (⟨-, hd⟩ | hb) | hb
  · rw [indist_results_false hd]; rfl
  · obtain ⟨l, hl⟩ := regsPointAboveStamp_of_hidden hb
    simp only [st_regs] at hl
    rw [well_formed_false_of_regsPointAboveStamp hl]; simp
  · obtain ⟨l, hl⟩ := regsPointAboveStamp_of_hidden hb
    simp only [st_regs] at hl
    rw [well_formed_false_of_regsPointAboveStamp hl]; simp

end IFC.Claims.OpStore_5
