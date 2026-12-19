import EtnaLean.IFC.Claims.OpAlloc_2.Common
import EtnaLean.IFC.Lib.Reach
/-!
# IFC/OpAlloc_2: bug soundness

Under the buggy table an `Alloc r1 r2 r3` with fitting operands steps, keeps the PC label `LPC`,
and puts a pointer labelled `K` (the size register's label) to the new frame, stamped
`K ⊔ K' ⊔ LPC`, into `r3` (`fstep_Sb_alloc`). At the observer `K ⊔ LPC` the PC is observable,
that register is a root and the pointer is observable, so the frame is reachable; when
`K' ⋢ K ⊔ LPC` its stamp does not flow to `K ⊔ LPC` and the result is not well formed
(`not_well_formed_of_root`). Every non-discard branch of `propSSNI_smart` that b reaches asks
for `well_formed st1'`, so it answers `some false` (`bug_soundness`).
-/

namespace IFC.Claims.OpAlloc_2
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- The buggy step of an `Alloc` with fitting operands: same PC label, a pointer labelled `K` to
the new frame among the registers, and the frame stamped `K ⊔ K' ⊔ LPC`. -/
theorem fstep_Sb_alloc {st : SState} {k k' : Label} (h : allocOperandLabels st = some (k, k')) :
    ∃ st' dfp, fstep IFC.Sb_OpAlloc_2.rules st = some st' ∧
      pc_lab (st_pc st') = pc_lab (st_pc st) ∧ Atm (Vptr (Ptr dfp 0)) k ∈ st_regs st' ∧
      dfp.2 = join k (join k' (pc_lab (st_pc st))) := by
  obtain ⟨r1, r2, r3, i, Ll, hi, h1, hi0, h2, h3⟩ := of_allocOperandLabels h
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  simp only [st_regs] at h1 h2 h3
  obtain ⟨dfp, μ', ha, hd⟩ :=
    alloc_of_nonneg hi0 Ll (join k (join k' LPC)) (Atm (Vint 0) bot) μ
  refine ⟨St im μ' σ (r.set r3.toNat (Atm (Vptr (Ptr dfp 0)) k)) (PAtm (j + 1) LPC), dfp,
    ?_, rfl, ?_, hd⟩
  · simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, h1, h2, run_tmr_alloc_Sb, ha,
      registerUpdate_of_isSome h3]
  · exact List.mem_set (registerContent_isSome_iff.1 h3).2 _

/-- A state with a pointer labelled `k` among its registers, to a frame stamped
`k ⊔ k' ⊔ LPC` with `k' ⋢ k ⊔ LPC`, is not well formed (the frame is reachable at `k ⊔ LPC`). -/
theorem not_well_formed_of_root {st : SState} {dfp : mframe} {k k' : Label}
    (hmem : Atm (Vptr (Ptr dfp 0)) k ∈ st_regs st)
    (hd : dfp.2 = join k (join k' (pc_lab (st_pc st))))
    (hk' : flows k' (join k (pc_lab (st_pc st))) = false) :
    well_formed st = false := by
  cases hw : well_formed st
  · rfl
  · have hr : Reach (join k (pc_lab (st_pc st))) st dfp :=
      Reach.root (Or.inl ⟨flows_join_right _ _, hmem⟩) ⟨0, k, rfl, flows_join_left _ _⟩
    have := well_formed_iff.1 hw _ _ hr
    rw [hd, flows_join, flows_join, flows_join_left, flows_join_right, hk'] at this
    cases this

/-- **Bug soundness**: b only selects valid inputs on which SSNI_smart fails under the buggy
table. -/
theorem bug_soundness (x : Input) (hv : Valid x) (hb : member x = true) : ¬ P x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member] at hb
  split at hb
  · rename_i k k' h1
    simp only [labelOperandAboveSizeAndPc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      at hb
    obtain ⟨hk', hlow⟩ := hb
    obtain ⟨st1', dfp, hs1, hpc, hmem, hd⟩ := fstep_Sb_alloc h1
    have hwf1 : well_formed st1' = false :=
      not_well_formed_of_root hmem (hpc ▸ hd) (hpc ▸ hk')
    simp only [Valid, validB] at hv
    unfold P Etna.Holds propSSNI_smart
    simp only [hv, ite_true, hs1, hwf1, Bool.and_false, Bool.false_and]
    by_cases hl : is_low_SState st1 lab = true
    · have hr2 : (allocOperandLabels st2).isSome = true := by simpa [hl] using hlow
      obtain ⟨⟨k2, k2'⟩, h2⟩ := Option.isSome_iff_exists.1 hr2
      obtain ⟨st2', -, hs2, -⟩ := fstep_Sb_alloc h2
      simp [hl, hs2]
    · have hl' : is_low_SState st1' lab = false := by
        simpa [is_low_SState, hpc] using hl
      simp [hl, hl']
  · cases hb

end IFC.Claims.OpAlloc_2
