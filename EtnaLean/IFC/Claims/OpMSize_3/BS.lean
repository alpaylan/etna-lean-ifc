import EtnaLean.IFC.Claims.OpMSize_3.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpMSize_3: bug soundness

On a valid member, st1's PC is observable, so `indist` gives st2 the same PC and instruction
memory, hence the same `MSize ra rb`, and indistinguishable registers. Both buggy steps succeed
(the frames exist, `rb` exists) and keep the observable input PC label. Register `rb` of the two
results holds `Vint n1 @ c1` and `Vint n2 @ c2`, the sizes and labels of the two frames, which b
makes distinguishable (`c1 ≠ c2`, or `c1` observable and `n1 ≠ n2`). So `indist` of the results
fails on the registers.
-/

namespace IFC.Claims.OpMSize_3
open IFC Etna IFC.Lib Instr Value Atom Ptr_atom SState

theorem ptrIn_eq_some {st : SState} {r : regId} {p : Pointer} {k : Label}
    (h : ptrIn st r = some (p, k)) : registerContent (st_regs st) r = some (Atm (Vptr p) k) := by
  unfold ptrIn at h
  split at h
  · cases h; assumption
  · cases h

/-- An existing register can be updated, and then holds the new atom. -/
theorem registerUpdate_of_regExists {st : SState} {rb : regId} (a : Atom)
    (h : regExists st rb = true) :
    ∃ r', registerUpdate (st_regs st) rb a = some r' ∧ registerContent r' rb = some a := by
  have hs : ∃ a', nth_error_Z (st_regs st) rb = some a' := by
    unfold regExists registerContent at h
    exact Option.isSome_iff_exists.1 h
  obtain ⟨h0, hlt⟩ := nth_error_Z_some_iff.1 hs
  have hu : registerUpdate (st_regs st) rb a = some ((st_regs st).set rb.toNat a) := by
    have hin : 0 ≤ rb ∧ rb.toNat < (st_regs st).length := ⟨h0, by omega⟩
    simp only [registerUpdate, update_list_Z_eq, hin, and_self, ite_true]
  refine ⟨_, hu, ?_⟩
  have := nth_error_Z_update hu rb
  simpa only [registerContent, ite_true] using this

/-- The two `MSize` results are distinguishable at `rb` when their frames are. -/
theorem regs_distinct {lab c1 c2 : Label} {n1 n2 : Nat} {r1 r2 : regSet} {rb : regId}
    (hd : (c1 != c2 || (isLow c1 lab && n1 != n2)) = true)
    (h1 : registerContent r1 rb = some (Atm (Vint n1) c1))
    (h2 : registerContent r2 rb = some (Atm (Vint n2) c2)) :
    indist_list indist_atom lab r1 r2 = false := by
  cases h : indist_list indist_atom lab r1 r2
  · rfl
  · obtain ⟨rfl, hv⟩ := indist_atom_iff.1 (indist_list_nth_error_Z_some h h1 h2)
    simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
    obtain ⟨hl, hn⟩ := hd
    have := hv hl
    simp only [Value.Vint.injEq, Int.ofNat_inj] at this
    exact absurd this hn

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, st1, st2⟩ hv hm hP
  have hv' := hv
  simp only [Valid, validB, Bool.and_eq_true] at hv'
  obtain ⟨⟨hind, hw1⟩, hw2⟩ := hv'
  simp only [member, secretPtrMSize] at hm
  split at hm
  · rename_i ra rb hi
    split at hm
    · rename_i p1 k1 p2 k2 hp1 hp2
      simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨⟨⟨hlow, _⟩, hex1⟩, hex2⟩, hfd⟩ := hm
      unfold framesDistinguishable at hfd
      split at hfd
      · rename_i c1 c2 n1 n2 hc1 hc2 hn1 hn2
        have hr1 := ptrIn_eq_some hp1
        have hr2 := ptrIn_eq_some hp2
        obtain ⟨r1', hu1, he1⟩ := registerUpdate_of_regExists (Atm (Vint n1) c1) hex1
        obtain ⟨r2', hu2, he2⟩ := registerUpdate_of_regExists (Atm (Vint n2) c2) hex2
        obtain ⟨im1, μ1, ⟨s1⟩, regs1, ⟨j1, LPC1⟩⟩ := st1
        obtain ⟨im2, μ2, ⟨s2⟩, regs2, ⟨j2, LPC2⟩⟩ := st2
        simp only [st_regs, st_mem] at hr1 hr2 hu1 hu2 hc1 hc2 hn1 hn2
        simp only [is_low_SState, st_pc, pc_lab, isLow] at hlow
        -- `indist` of the inputs: same instruction memory and PC
        obtain ⟨rfl, -, hpc, -, -⟩ := indist_St_low hind hlow
        cases hpc
        have hi2 : SState_instr_lookup (St im1 μ2 (.ST s2) regs2 (PAtm j1 LPC1)) =
            some (MSize ra rb) := hi
        have hst1 := fstep_msize_Sb hi hr1 hc1
        have hst2 := fstep_msize_Sb hi2 hr2 hc2
        simp only [msizeResult, hn1, hu1, Option.bind_some] at hst1
        simp only [msizeResult, hn2, hu2, Option.bind_some] at hst2
        have hres : indist lab (St im1 μ1 (.ST s1) r1' (PAtm (j1 + 1) LPC1))
            (St im1 μ2 (.ST s2) r2' (PAtm (j1 + 1) LPC1)) = false := by
          cases h : indist lab (St im1 μ1 (.ST s1) r1' (PAtm (j1 + 1) LPC1))
            (St im1 μ2 (.ST s2) r2' (PAtm (j1 + 1) LPC1))
          · rfl
          · obtain ⟨-, -, -, -, hr⟩ := indist_St_low h hlow
            rw [regs_distinct hfd he1 he2] at hr
            cases hr
        unfold P Etna.Holds propSSNI_smart at hP
        simp [hind, hw1, hw2, hst1, hst2, is_low_SState, st_pc, pc_lab, hlow, hres] at hP
      · cases hfd
    · cases hm
  · cases hm

end IFC.Claims.OpMSize_3
