import EtnaLean.IFC.Claims.OpAlloc_1.Common
import EtnaLean.IFC.Lib.Reach
/-!
# IFC/OpAlloc_1: bug soundness

Under the buggy table a usable `Alloc r1 r2 r3` steps, keeps the PC label `LPC`, and puts a
pointer labelled `bot` to the new frame, stamped `K ⊔ K' ⊔ LPC`, into `r3` (`fstep_Sb_alloc`).
At the observer `LPC` that register is a root and the pointer is observable, so the frame is
reachable; when `K ⊔ K' ⋢ LPC` its stamp does not flow to `LPC` and the result is not well
formed (`not_well_formed_of_low_root`). Every non-discard branch of `propSSNI_smart` that b
reaches asks for `well_formed st1'`, so it answers `some false` (`bug_soundness`).
-/

namespace IFC.Claims.OpAlloc_1
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- The buggy step of a usable `Alloc`: same PC label, a `bot` pointer to the new frame among
the registers, and a stamp above the PC label when the operands are. -/
theorem fstep_Sb_alloc {st : SState} (h : allocReady st = true) :
    ∃ st' dfp, fstep IFC.Sb_OpAlloc_1.rules st = some st' ∧
      pc_lab (st_pc st') = pc_lab (st_pc st) ∧ Atm (Vptr (Ptr dfp 0)) bot ∈ st_regs st' ∧
      (allocOperandsAbovePc st = true → flows dfp.2 (pc_lab (st_pc st)) = false) := by
  obtain ⟨r1, r2, r3, i, K, Ll, K', hi, h1, hi0, h2, h3⟩ := of_allocReady h
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [st_regs] at h1 h2 h3
  obtain ⟨dfp, μ', ha, hd⟩ :=
    alloc_of_nonneg hi0 Ll (join K (join K' LPC)) (Atm (Vint 0) bot) μ
  refine ⟨St im μ' σ (r.set r3.toNat (Atm (Vptr (Ptr dfp 0)) bot)) (PAtm (j + 1) LPC), dfp,
    ?_, rfl, ?_, ?_⟩
  · simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, h1, h2, run_tmr_alloc_Sb, ha,
      registerUpdate_of_isSome h3]
  · exact List.mem_set (registerContent_isSome_iff.1 h3).2 _
  · intro hab
    simp only [allocOperandsAbovePc, hi, regLabel, st_regs, h1, h2, atom_lab, st_pc, pc_lab,
      Bool.not_eq_true'] at hab
    simp only [hd, st_pc, pc_lab]
    rw [flows_join, flows_join, flows_refl, Bool.and_true, ← flows_join, hab]

/-- A state with an observable `bot` pointer among its registers (a root at its own PC label)
to a frame whose stamp does not flow to the PC label is not well formed. -/
theorem not_well_formed_of_low_root {st : SState} {dfp : mframe}
    (hmem : Atm (Vptr (Ptr dfp 0)) bot ∈ st_regs st) (hst : flows dfp.2 (pc_lab (st_pc st)) = false) :
    well_formed st = false := by
  cases hw : well_formed st
  · rfl
  · have hr : Reach (pc_lab (st_pc st)) st dfp :=
      Reach.root (Or.inl ⟨flows_refl _, hmem⟩) ⟨0, bot, rfl, flows_bot _⟩
    have := well_formed_iff.1 hw _ _ hr
    rw [hst] at this
    cases this

/-- **Bug soundness**: b only selects valid inputs on which SSNI_smart fails under the buggy
table. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨hr1, hab⟩, hlow⟩ := hb
  obtain ⟨st1', dfp, hs1, hpc, hmem, hst⟩ := fstep_Sb_alloc hr1
  have hwf1 : well_formed st1' = false := not_well_formed_of_low_root hmem (hpc ▸ hst hab)
  simp only [Valid, validB] at hv
  unfold P Etna.Holds propSSNI_smart
  simp only [hv, ite_true, hs1, hwf1, Bool.and_false, Bool.false_and]
  by_cases hl : is_low_SState st1 lab = true
  · have hr2 : allocReady st2 = true := by simpa [hl] using hlow
    obtain ⟨st2', -, hs2, -⟩ := fstep_Sb_alloc hr2
    simp [hl, hs2]
  · have hl' : is_low_SState st1' lab = false := by
      simpa [is_low_SState, hpc] using hl
    simp [hl, hl']

end IFC.Claims.OpAlloc_1
