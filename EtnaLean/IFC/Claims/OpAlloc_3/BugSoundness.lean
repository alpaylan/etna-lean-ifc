import EtnaLean.IFC.Claims.OpAlloc_3.Common
import EtnaLean.IFC.Lib.Reach
/-!
# IFC/OpAlloc_3: bug soundness

Under the buggy table a well-typed `Alloc r1 r2 r3` steps, keeps the PC label `pc`, and puts a
pointer labelled `K'` (the label of `r2`) to the new frame, stamped `K ⊔ K' ⊔ pc`, into `r3`
(`fstep_Sb_alloc`). At the observer `pc ⊔ K'` that register is a root and the pointer is
observable, so the frame is reachable; when `K ⋢ pc ⊔ K'` its stamp does not flow to
`pc ⊔ K'` and the result is not well formed (`not_well_formed_of_low_root`). Every non-discard
branch of `propSSNI_smart` that b reaches asks for `well_formed st1'`, so it answers
`some false` (`bug_soundness`).
-/

namespace IFC.Claims.OpAlloc_3
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- The buggy step of a well-typed `Alloc`: same PC label, a `K'` pointer to the new frame among
the registers, and the frame's stamp is `K ⊔ K' ⊔ pc`. -/
theorem fstep_Sb_alloc {st : SState} {K K' : Label} (h : allocOperandLabels st = some (K, K')) :
    ∃ st' dfp, fstep IFC.Sb_OpAlloc_3.rules st = some st' ∧
      pc_lab (st_pc st') = pc_lab (st_pc st) ∧ Atm (Vptr (Ptr dfp 0)) K' ∈ st_regs st' ∧
      dfp.2 = join K (join K' (pc_lab (st_pc st))) := by
  obtain ⟨r1, r2, r3, i, Ll, hi, h1, hi0, h2, h3⟩ := of_allocOperandLabels h
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [st_regs] at h1 h2 h3
  obtain ⟨dfp, μ', ha, hd⟩ :=
    alloc_of_nonneg hi0 Ll (join K (join K' LPC)) (Atm (Vint 0) bot) μ
  refine ⟨St im μ' σ (r.set r3.toNat (Atm (Vptr (Ptr dfp 0)) K')) (PAtm (j + 1) LPC), dfp,
    ?_, rfl, ?_, hd⟩
  · simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, h1, h2, run_tmr_alloc_Sb, ha,
      registerUpdate_of_isSome h3]
  · exact List.mem_set (registerContent_isSome_iff.1 h3).2 _

/-- A state with a pointer among its registers to a frame, where the PC label and the pointer's
label flow to an observer `l` that the frame's stamp does not flow to, is not well formed. -/
theorem not_well_formed_of_low_root {st : SState} {dfp : mframe} {K' l : Label}
    (hmem : Atm (Vptr (Ptr dfp 0)) K' ∈ st_regs st) (hpc : flows (pc_lab (st_pc st)) l = true)
    (hK' : flows K' l = true) (hst : flows dfp.2 l = false) :
    well_formed st = false := by
  cases hw : well_formed st
  · rfl
  · have hr : Reach l st dfp := Reach.root (Or.inl ⟨hpc, hmem⟩) ⟨0, K', rfl, hK'⟩
    have := well_formed_iff.1 hw _ _ hr
    rw [hst] at this
    cases this

/-- **Bug soundness**: b only selects valid inputs on which SSNI_smart fails under the buggy
table. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member] at hb
  split at hb
  case h_2 => cases hb
  rename_i K K' hops
  simp only [sizeLabelHidden, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨hK, hlow⟩ := hb
  obtain ⟨st1', dfp, hs1, hpc, hmem, hd⟩ := fstep_Sb_alloc hops
  have hwf1 : well_formed st1' = false := by
    refine not_well_formed_of_low_root (l := join (pc_lab (st_pc st1)) K') hmem
      (hpc ▸ flows_join_left _ _) (flows_join_right _ _) ?_
    rw [hd, flows_join, hK, Bool.false_and]
  simp only [Valid, validB] at hv
  unfold P Etna.Holds propSSNI_smart
  simp only [hv, ite_true, hs1, hwf1, Bool.and_false, Bool.false_and]
  by_cases hl : is_low_SState st1 lab = true
  · have hl1 : isLow (pc_lab (st_pc st1)) lab = true := hl
    have hr2 : (allocOperandLabels st2).isSome = true := by
      simpa [hl1] using hlow
    obtain ⟨⟨K2, K2'⟩, hops2⟩ := Option.isSome_iff_exists.1 hr2
    obtain ⟨st2', -, hs2, -⟩ := fstep_Sb_alloc hops2
    simp [hl, hs2]
  · have hl' : is_low_SState st1' lab = false := by
      simpa [is_low_SState, hpc] using hl
    simp [hl, hl']

end IFC.Claims.OpAlloc_3
