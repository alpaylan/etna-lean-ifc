import EtnaLean.IFC.Lib.Steps.Low
import EtnaLean.IFC.Lib.Steps.High
import EtnaLean.IFC.Spec
/-!
# IFC correctness: single-step noninterference of the correct table

`ssni_smart_correct`: `propSSNI_smart default_table` (`Spec.prop_SSNI_smart`, the property the
workload tests, with no mutant active) never answers `some false`. Its three branches:
an observable PC (`ssni_low`), a non-observable PC that stays non-observable (`ssni_high_stay`),
and a non-observable PC returning to an observable one in both states (`ssni_high_ret`); the
results are well formed by `Step.wf`.
-/

namespace IFC.Lib
open IFC

theorem ssni_smart_correct (v : Variation SState) : Spec.prop_SSNI_smart v ≠ some false := by
  obtain ⟨lab, st1, st2⟩ := v
  unfold Spec.prop_SSNI_smart propSSNI_smart
  simp only
  split
  · rename_i hpre
    simp only [Bool.and_eq_true] at hpre
    obtain ⟨⟨hind, hw1⟩, hw2⟩ := hpre
    have hW1 := well_formed_iff.1 hw1
    have hW2 := well_formed_iff.1 hw2
    split
    · rename_i st1' hs1
      obtain ⟨i, hi1, h1⟩ := step_of_fstep hs1
      have hw1' := well_formed_iff.2 (h1.wf hW1)
      split
      · rename_i hlow
        split
        · rename_i st2' hs2
          obtain ⟨i', hi2, h2⟩ := step_of_fstep hs2
          have hw2' := well_formed_iff.2 (h2.wf hW2)
          have := ssni_low hind hW1 hlow hi1 hi2 h1 h2
          simp [this, hw1', hw2']
        · simp
      · rename_i hhigh
        have hhigh : flows (pc_lab (st_pc st1)) lab = false := by simpa [is_low_SState] using hhigh
        split
        · rename_i hlow1'
          split
          · rename_i st2' hs2
            obtain ⟨i', hi2, h2⟩ := step_of_fstep hs2
            have hw2' := well_formed_iff.2 (h2.wf hW2)
            split
            · rename_i hlow2'
              have := ssni_high_ret hind hhigh h1 h2 hlow1' hlow2'
              simp [this, hw1', hw2']
            · simp
          · simp
        · rename_i hhigh'
          have hhigh' : flows (pc_lab (st_pc st1')) lab = false := by
            simpa [is_low_SState] using hhigh'
          have := ssni_high_stay h1 hhigh hhigh'
          simp [this, hw1']
    · simp
  · simp

end IFC.Lib
