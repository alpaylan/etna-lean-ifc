import EtnaLean.IFC.Lib.Steps.Common
/-!
# IFC correctness: noninterference when the PC is not observable

`ssni_high_stay`: a step from a state whose PC is not observable, to a state whose PC is not
observable either, is invisible: the result is indistinguishable from the state. Only the memory
and the cropped stack count: the stamp of an allocation and the label of a written frame or cell
are above the PC label (the side conditions of `Store` and `Write`), and the frame `BCall`
pushes or `BRet` pops has a non-observable return label.

`ssni_high_ret`: two indistinguishable states whose PCs are not observable, both stepping to an
observable PC, both return (`BRet`, the only instruction that lowers the PC label) to the same
observable stack frame; the returned atom's label is not observable (`BRet`'s side condition with
the non-observable PC label).
-/

namespace IFC.Lib
open IFC Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

variable {obs : Label}

theorem cropTop_cons_high {sf : StackFrame} {s : List StackFrame} (h : sfLow obs sf = false) :
    cropTop obs (sf :: s) = cropTop obs s := by
  rw [cropTop_cons, h]; rfl

theorem cropTop_cons_low {sf : StackFrame} {s : List StackFrame} (h : sfLow obs sf = true) :
    cropTop obs (sf :: s) = sf :: s := by
  rw [cropTop_cons, h]; rfl

theorem ssni_high_stay {i : Instr} {st st' : SState} (hs : Step i st st')
    (hhigh : flows (pc_lab (st_pc st)) obs = false)
    (hhigh' : flows (pc_lab (st_pc st')) obs = false) : indist obs st st' = true := by
  cases hs with
  | bCall =>
    simp only [st_pc, pc_lab] at hhigh hhigh'
    refine indist_intro_high (MemIndist.refl _) hhigh hhigh' ?_
    rw [cropTop_cons_high (by simpa using flows_false_of_join_right hhigh)]
    exact indist_stackFrames_refl _
  | bRet =>
    simp only [st_pc, pc_lab] at hhigh hhigh'
    refine indist_intro_high (MemIndist.refl _) hhigh hhigh' ?_
    rw [cropTop_cons_high (by simpa using hhigh')]
    exact indist_stackFrames_refl _
  | alloc _ _ hc _ =>
    simp only [st_pc, pc_lab] at hhigh hhigh'
    exact indist_intro_high
      (alloc_indist_self hc (flows_false_of_join_right (flows_false_of_join_right hhigh)))
      hhigh hhigh' (indist_stackFrames_refl _)
  | store _ _ hc hf hd =>
    simp only [st_pc, pc_lab] at hhigh hhigh'
    refine indist_intro_high ?_ hhigh hhigh' (indist_stackFrames_refl _)
    refine store_indist_self hd fun lab data old hfr _ hlab => ?_
    rw [mlab_frame hc hfr] at hlab
    rw [flows_of_join_right (flows_trans hf hlab)] at hhigh
    cases hhigh
  | write _ _ hc hd hf he =>
    simp only [st_pc, pc_lab] at hhigh hhigh'
    refine indist_intro_high ?_ hhigh hhigh' (indist_stackFrames_refl _)
    refine store_indist_self he fun lab data old hfr hn hlab => ?_
    obtain ⟨d, hfd, hnd⟩ := load_frame hc hd
    rw [hfd] at hfr
    simp only [Option.some.injEq, memframe.Fr.injEq] at hfr
    obtain ⟨rfl, rfl⟩ := hfr
    rw [hnd] at hn
    cases hn
    refine indist_atom_of_high ?_
    cases hlv : flows _ obs
    · rfl
    · have := flows_trans hf (flows_join_of hlab hlv)
      rw [flows_of_join_left (flows_of_join_left this)] at hhigh
      cases hhigh
  | _ =>
    exact indist_intro_high (MemIndist.refl _) hhigh hhigh' (indist_stackFrames_refl _)

theorem ssni_high_ret {i i' : Instr} {st1 st2 st1' st2' : SState} (hind : indist obs st1 st2 = true)
    (hhigh : flows (pc_lab (st_pc st1)) obs = false) (h1 : Step i st1 st1') (h2 : Step i' st2 st2')
    (hl1 : flows (pc_lab (st_pc st1')) obs = true) (hl2 : flows (pc_lab (st_pc st2')) obs = true) :
    indist obs st1' st2' = true := by
  obtain ⟨im1, μ1, ⟨s1⟩, r1, pc1⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, r2, pc2⟩ := st2
  obtain ⟨rfl, hm, hhigh2, hcrop⟩ := indist_St_high hind hhigh
  have hi : i = BRet := by
    refine Decidable.byContradiction fun hne => ?_
    rw [h1.pc_mono hne hl1] at hhigh
    cases hhigh
  have hi' : i' = BRet := by
    refine Decidable.byContradiction fun hne => ?_
    have h' : flows (pc_lab pc2) obs = true := h2.pc_mono hne hl2
    rw [h'] at hhigh2
    cases hhigh2
  subst hi hi'
  cases h1 with
  | @bRet _ _ _ _ _ LPC _ LPC' _ _ B _ _ _ ha hf hb =>
    cases h2 with
    | bRet ha' hf' hb' =>
      simp only [st_pc, pc_lab] at hl1 hl2 hhigh
      rw [cropTop_cons_low (by simpa using hl1), cropTop_cons_low (by simpa using hl2),
        indist_list_cons, Bool.and_eq_true] at hcrop
      obtain ⟨hsf, hst⟩ := hcrop
      obtain ⟨he, hsv, rfl, rfl⟩ := indist_stackFrame_iff.1 hsf (Or.inl hl1)
      cases he
      refine indist_intro hm hst fun _ => ⟨rfl, regs_update_indist hsv (indist_atom_of_high ?_) hb hb'⟩
      cases hB : flows B obs
      · rfl
      · rw [flows_of_join_right (flows_trans hf (flows_join_of hB hl1))] at hhigh
        cases hhigh

end IFC.Lib
