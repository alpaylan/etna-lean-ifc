import EtnaLean.IFC.Claims.OpStore_1.Store
/-!
# IFC/OpStore_1: bug soundness

`member x` and `Valid x` force `propSSNI_smart IFC.Sb_OpStore_1.rules x = some false`: in each
disjunct of b the buggy `Store` steps, and the stored atom makes an observable slot differ from
the memory it is compared with, so `indist` of the compared states is `false`.
-/

namespace IFC.Claims.OpStore_1
open IFC Etna IFC.Lib Value Atom Pointer Ptr_atom SState Instr Variation

/-- The high-PC disjunct: the step stays high, and the stored slot differs from the old one. -/
theorem bs_highPc {obs : Label} {st1 st2 : SState}
    (hv : (indist obs st1 st2 && well_formed st1 && well_formed st2) = true)
    (hm : highPcStoreLeak obs st1 = true) :
    propSSNI_smart Sb_OpStore_1.rules (Var obs st1 st2) = some false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st1
  simp only [highPcStoreLeak, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hpc, hm⟩ := hm
  cases ho : storeOperands (St im μ σ r (PAtm j LPC)) with
  | none => rw [ho] at hm; cases hm
  | some pa =>
  obtain ⟨⟨fp, addr⟩, a⟩ := pa
  rw [ho] at hm
  simp only [st_mem, Bool.and_eq_true] at hm
  obtain ⟨hobs, hdiff⟩ := hm
  simp only [slotDiffers] at hdiff
  cases hld : load μ (Ptr fp addr) with
  | none => rw [hld] at hdiff; cases hdiff
  | some old =>
  rw [hld, Bool.not_eq_true'] at hdiff
  simp only [observableSlot, Memory.stamp, Bool.and_eq_true] at hobs
  obtain ⟨hs, hobs⟩ := hobs
  cases hl : mlab μ (Ptr fp addr) with
  | none => rw [hl] at hobs; cases hobs
  | some lf =>
  rw [hl] at hobs
  obtain ⟨μ', hst, hstep⟩ := store_step ho hld
  have hind : indist obs (St im μ σ r (PAtm j LPC)) (St im μ' σ r (PAtm (j + 1) LPC)) = false := by
    cases hi : indist obs (St im μ σ r (PAtm j LPC)) (St im μ' σ r (PAtm (j + 1) LPC)) with
    | false => rfl
    | true =>
      exact absurd (indist_mem_of_indist hi).symm (store_breaks_MemIndist hst hs hl hobs hld hdiff)
  unfold propSSNI_smart
  simp only [hv, ite_true, hstep, is_low_SState, st_pc, pc_lab]
  simp only [is_low_SState, st_pc, pc_lab] at hpc
  simp [hpc, hind]

/-- The low-PC disjunct: both states step, and one of the two stores makes an observable slot
differ between the two results. -/
theorem bs_lowPc {obs : Label} {st1 st2 : SState}
    (hv : (indist obs st1 st2 && well_formed st1 && well_formed st2) = true)
    (hm : lowPcSplitStoreLeak obs st1 st2 = true) :
    propSSNI_smart Sb_OpStore_1.rules (Var obs st1 st2) = some false := by
  obtain ⟨im1, μ1, σ1, r1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, r2, ⟨j2, LPC2⟩⟩ := st2
  simp only [lowPcSplitStoreLeak, Bool.and_eq_true] at hm
  obtain ⟨hpc, hm⟩ := hm
  cases ho1 : storeOperands (St im1 μ1 σ1 r1 (PAtm j1 LPC1)) with
  | none => rw [ho1] at hm; cases hm
  | some pa1 =>
  cases ho2 : storeOperands (St im2 μ2 σ2 r2 (PAtm j2 LPC2)) with
  | none => rw [ho1, ho2] at hm; cases hm
  | some pa2 =>
  obtain ⟨p1, a1⟩ := pa1
  obtain ⟨p2, a2⟩ := pa2
  rw [ho1, ho2] at hm
  simp only [st_mem, Bool.and_eq_true, Option.isSome_iff_exists, bne_iff_ne, ne_eq,
    Bool.or_eq_true] at hm
  obtain ⟨⟨⟨⟨old1, hld1⟩, ⟨old2, hld2⟩⟩, hne⟩, hm⟩ := hm
  obtain ⟨μ1', hst1, hstep1⟩ := store_step ho1 hld1
  obtain ⟨μ2', hst2, hstep2⟩ := store_step ho2 hld2
  have hind : indist obs (St im1 μ1' σ1 r1 (PAtm (j1 + 1) LPC1))
      (St im2 μ2' σ2 r2 (PAtm (j2 + 1) LPC2)) = false := by
    cases hi : indist obs (St im1 μ1' σ1 r1 (PAtm (j1 + 1) LPC1))
      (St im2 μ2' σ2 r2 (PAtm (j2 + 1) LPC2)) with
    | false => rfl
    | true =>
      have hmi := indist_mem_of_indist hi
      simp only [st_mem] at hmi
      rcases hm with ⟨hobs, hdiff⟩ | ⟨hobs, hdiff⟩
      · -- the slot `p1`, observable in the first memory
        obtain ⟨fp, addr⟩ := p1
        simp only [observableSlot, Memory.stamp, Bool.and_eq_true] at hobs
        obtain ⟨hs, hobs⟩ := hobs
        cases hl : mlab μ1 (Ptr fp addr) with
        | none => rw [hl] at hobs; cases hobs
        | some lf =>
        rw [hl] at hobs
        simp only [slotDiffers] at hdiff
        cases hold : load μ2 (Ptr fp addr) with
        | none => rw [hold] at hdiff; cases hdiff
        | some old =>
        rw [hold, Bool.not_eq_true'] at hdiff
        have hold' : load μ2' (Ptr fp addr) = some old := by
          rw [load_store_other hst2 hne, hold]
        exact (store_breaks_MemIndist hst1 hs hl hobs hold' hdiff hmi).elim
      · -- the slot `p2`, observable in the second memory
        obtain ⟨fp, addr⟩ := p2
        simp only [observableSlot, Memory.stamp, Bool.and_eq_true] at hobs
        obtain ⟨hs, hobs⟩ := hobs
        cases hl : mlab μ2 (Ptr fp addr) with
        | none => rw [hl] at hobs; cases hobs
        | some lf =>
        rw [hl] at hobs
        simp only [slotDiffers] at hdiff
        cases hold : load μ1 (Ptr fp addr) with
        | none => rw [hold] at hdiff; cases hdiff
        | some old =>
        rw [hold, Bool.not_eq_true'] at hdiff
        have hold' : load μ1' (Ptr fp addr) = some old := by
          rw [load_store_other hst1 (Ne.symm hne), hold]
        exact (store_breaks_MemIndist hst2 hs hl hobs hold' hdiff hmi.symm).elim
  unfold propSSNI_smart
  simp only [is_low_SState, st_pc, pc_lab] at hpc
  simp [hv, hstep1, hstep2, is_low_SState, st_pc, pc_lab, hpc, hind]

/-- **Bug soundness.** -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨obs, st1, st2⟩ hv hm hP
  apply hP
  simp only [member, Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · exact bs_highPc hv hm
  · exact bs_lowPc hv hm

end IFC.Claims.OpStore_1
