import EtnaLean.IFC.Claims.OpLoad_3.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpLoad_3: bug soundness

On a valid member, st1's PC is observable, so `indist` makes the two states share the
instruction memory and the PC (`Lib.indist_St_low`): both execute the same `Load r1 r2`. Both
buggy steps run (`fstep_load_of_loadOperands`), keep the observable PC label `LPC`, and write the
loaded atoms into `r2`. So `propSSNI_smart` takes its "st1 low" branch and answers
`indist lab st1' st2' && …`, and `indist` fails at `r2`, which holds two observably different
atoms (`regs_set_not_indist_at`).
-/

namespace IFC.Claims.OpLoad_3
open IFC Etna Instr Value Atom Ptr_atom SState

theorem indist_atom_of_observablyDiffer {lab : Label} {a1 a2 : Atom}
    (h : atomsObservablyDiffer lab a1 a2 = true) : indist_atom lab a1 a2 = false := by
  obtain ⟨v1, l1⟩ := a1
  obtain ⟨v2, l2⟩ := a2
  revert h
  cases hl : l1 == l2 <;> cases hv : v1 == v2 <;>
    simp_all [atomsObservablyDiffer, indist_atom, indist_value]

/-- Distinguishable atoms written at the same index make the lists distinguishable. -/
theorem regs_set_not_indist_at {obs : Label} {d : Int} {rs1 rs2 rs1' rs2' : List Atom}
    {x1 x2 : Atom} (hx : indist_atom obs x1 x2 = false)
    (h1 : update_list_Z rs1 d x1 = some rs1') (h2 : update_list_Z rs2 d x2 = some rs2') :
    indist_list indist_atom obs rs1' rs2' = false := by
  cases hi : indist_list indist_atom obs rs1' rs2'
  · rfl
  · have e1 : nth_error_Z rs1' d = some x1 := by rw [Lib.nth_error_Z_update h1]; simp
    have e2 : nth_error_Z rs2' d = some x2 := by rw [Lib.nth_error_Z_update h2]; simp
    rw [Lib.indist_list_nth_error_Z_some hi e1 e2] at hx
    cases hx

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ hv hm hP
  have hind : indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
      (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) = true := by
    simp only [Valid, validB, Bool.and_eq_true] at hv
    exact hv.1.1
  simp only [member] at hm
  split at hm
  · rename_i r1 r2 hi
    simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨⟨hlow, hd1⟩, hd2⟩, hm⟩ := hm
    simp only [is_low_SState, st_pc, pc_lab, isLow] at hlow
    split at hm
    · rename_i K1 C1 a1 K2 C2 a2 hs1 hs2
      simp only [Bool.and_eq_true] at hm
      have hx := indist_atom_of_observablyDiffer hm.2
      -- st1's PC is observable: st2 has the same instructions and PC, so runs the same `Load`
      obtain ⟨rfl, -, hpc, -, -⟩ := Lib.indist_St_low hind hlow
      cases hpc
      obtain ⟨rs1', hu1, hb1, -⟩ := fstep_load_of_loadOperands (loadOperands_of_loadSource hi hd1 hs1)
      have hi2 : SState_instr_lookup (St im1 μ2 (.ST s2) rs2 (PAtm j1 LPC1)) = some (Load r1 r2) :=
        hi
      obtain ⟨rs2', hu2, hb2, -⟩ :=
        fstep_load_of_loadOperands (loadOperands_of_loadSource hi2 hd2 hs2)
      -- the results keep the observable PC and differ at `r2`
      have hind' : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1))
          (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) LPC1)) = false := by
        cases h : indist lab _ _
        · rfl
        obtain ⟨_, _, _, _, hrg⟩ := Lib.indist_St_low h hlow
        rw [regs_set_not_indist_at hx hu1 hu2] at hrg
        cases hrg
      apply hP
      have hv' : (indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
          (St im1 μ2 (.ST s2) rs2 (PAtm j1 LPC1)) &&
          well_formed (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) &&
          well_formed (St im1 μ2 (.ST s2) rs2 (PAtm j1 LPC1))) = true := hv
      simp only [propSSNI_smart, hv', ite_true, hb1, hb2, is_low_SState, st_pc, pc_lab, isLow,
        hlow, hind', Bool.false_and]
    · cases hm
  · cases hm

end IFC.Claims.OpLoad_3
