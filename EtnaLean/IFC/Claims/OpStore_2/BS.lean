import EtnaLean.IFC.Claims.OpStore_2.Store
/-!
# IFC/OpStore_2: bug soundness

`member x` and `Valid x` force `propSSNI_smart IFC.Sb_OpStore_2.rules x = some false`: the first
state's PC is high, its instruction is a `Store` whose buggy side condition `lp ⊑ lf` holds, so
the buggy table steps with the PC label unchanged (still high), and SSNI's third branch compares
the first state with its result. The stored atom makes an observable slot differ from the old
contents, so `indist lab st1 st1'` is `false`.
-/

namespace IFC.Claims.OpStore_2
open IFC Etna IFC.Lib Value Atom Pointer Ptr_atom SState Instr Variation

/-- The buggy step of a member: it exists, keeps the PC label, and breaks `indist` with the
state it started from. -/
theorem member_step {obs : Label} {st1 : SState} (hm : highPcObservableStore obs st1 = true) :
    flows (pc_lab (st_pc st1)) obs = false ∧
    ∃ st1', fstep Sb_OpStore_2.rules st1 = some st1' ∧
      pc_lab (st_pc st1') = pc_lab (st_pc st1) ∧ indist obs st1 st1' = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st1
  simp only [highPcObservableStore, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hpc, hm⟩ := hm
  refine ⟨hpc, ?_⟩
  split at hm
  · rename_i r1 r2 hi
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
    split at hm
    · rename_i p lp a h1 h2
      obtain ⟨fp, addr⟩ := p
      simp only [st_regs] at h1 h2
      simp only [st_mem, Bool.and_eq_true] at hm
      obtain ⟨hobs, hdiff⟩ := hm
      cases hl : mlab μ (Ptr fp addr) with
      | none => simp only [observableTarget, hl] at hobs; cases hobs
      | some lf =>
        simp only [observableTarget, hl, Memory.stamp, Bool.and_eq_true] at hobs
        obtain ⟨⟨hflow, hlf⟩, hs⟩ := hobs
        unfold cellDiffers at hdiff
        split at hdiff
        · rename_i old hld
          rw [Bool.not_eq_true'] at hdiff
          obtain ⟨μ', hst⟩ := store_of_load hld a
          refine ⟨_, fstep_Sb_store hi h1 h2 hl hflow hst, rfl, ?_⟩
          cases hind : indist obs (St im μ σ r (PAtm j LPC)) (St im μ' σ r (PAtm (j + 1) LPC)) with
          | false => rfl
          | true =>
            have := load_indist (indist_mem_of_indist hind) hs hl hlf hld (load_store_same hst)
            rw [hdiff] at this
            cases this
        · cases hdiff
    · cases hm
  · cases hm

/-- **Bug soundness.** -/
theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨obs, st1, st2⟩ hv hm hP
  apply hP
  simp only [member] at hm
  obtain ⟨hpc, st1', hstep, hpc', hind⟩ := member_step hm
  unfold Valid validB at hv
  unfold propSSNI_smart
  simp only [hv, ite_true, hstep, is_low_SState, isLow, hpc, hpc', hind]
  rfl

end IFC.Claims.OpStore_2
