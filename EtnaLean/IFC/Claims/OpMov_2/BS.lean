import EtnaLean.IFC.Claims.OpMov_2.Step
import EtnaLean.IFC.Lib.Indist
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpMov_2: bug soundness

On a valid member, both buggy steps run (`fstep_mov_of_movAt`) and set the PC label to `L`, which
every observer sees. So `propSSNI_smart` takes its "high → low, both low" branch and answers
`indist lab st1' st2' && …`, and `indist` fails on each disjunct of `hiddenPartsDiffer`: the PC
indices differ, the (unchanged) stacks are distinguishable, the register lists have different
lengths (kept by the update), a register other than the destination differs (kept by the update),
or the source registers differ, and their atoms are now the destinations' contents.
-/

namespace IFC.Claims.OpMov_2
open IFC Etna Instr Value Atom Ptr_atom SState

theorem regDiffersAt_spec {lab : Label} {rs1 rs2 : regSet} {k : Int}
    (h : regDiffersAt lab rs1 rs2 k = true) :
    ∃ b1 b2, registerContent rs1 k = some b1 ∧ registerContent rs2 k = some b2 ∧
      indist_atom lab b1 b2 = false := by
  unfold regDiffersAt at h
  split at h
  · rename_i b1 b2 h1 h2
    exact ⟨b1, b2, h1, h2, by simpa using h⟩
  · cases h

/-- Lists with distinguishable atoms at one index are distinguishable. -/
theorem not_indist_of_nth_error {lab : Label} {rs1 rs2 : regSet} {k : Int} {b1 b2 : Atom}
    (h1 : nth_error_Z rs1 k = some b1) (h2 : nth_error_Z rs2 k = some b2)
    (hb : indist_atom lab b1 b2 = false) : indist_list indist_atom lab rs1 rs2 = false := by
  cases hi : indist_list indist_atom lab rs1 rs2
  · rfl
  · rw [Lib.indist_list_nth_error_Z_some hi h1 h2] at hb; cases hb

/-- A `Mov`'s register update makes kept differences (lengths, a register other than `r2`, or
the source `r1`, now copied into `r2`) visible in the results. -/
theorem regs_mov_not_indist {lab : Label} {rs1 rs2 rs1' rs2' : regSet} {r1 r2 : regId}
    {a1 a2 : Atom} (hr1 : registerContent rs1 r1 = some a1)
    (hr2 : registerContent rs2 r1 = some a2)
    (hu1 : update_list_Z rs1 r2 a1 = some rs1') (hu2 : update_list_Z rs2 r2 a2 = some rs2')
    (hd : regsDifferKeptByMov lab rs1 rs2 r1 r2 = true) :
    indist_list indist_atom lab rs1' rs2' = false := by
  simp only [regsDifferKeptByMov, Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    Bool.and_eq_true] at hd
  rcases hd with (hl | hs) | ⟨k, -, hk, hdk⟩
  · cases hi : indist_list indist_atom lab rs1' rs2'
    · rfl
    · have := Lib.indist_list_length hi
      rw [Lib.update_list_Z_length hu1, Lib.update_list_Z_length hu2] at this
      exact absurd this hl
  · obtain ⟨b1, b2, h1, h2, hb⟩ := regDiffersAt_spec hs
    rw [hr1] at h1; rw [hr2] at h2
    cases h1; cases h2
    exact not_indist_of_nth_error (k := r2) (by rw [Lib.nth_error_Z_update hu1]; simp)
      (by rw [Lib.nth_error_Z_update hu2]; simp) hb
  · obtain ⟨b1, b2, h1, h2, hb⟩ := regDiffersAt_spec hdk
    have hk' : (k : Int) ≠ r2 := by simpa using hk
    exact not_indist_of_nth_error (k := k)
      (by rw [Lib.nth_error_Z_update hu1]; simpa [hk', registerContent] using h1)
      (by rw [Lib.nth_error_Z_update hu2]; simpa [hk', registerContent] using h2) hb

/-- b unpacked: both states are at the same enabled `Mov r1 r2`, st1's PC is hidden, and the
states differ in a part a low PC exposes. -/
theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ r1 r2, SState_instr_lookup st1 = some (Mov r1 r2) ∧
      flows (pc_lab (st_pc st1)) lab = false ∧ movAt st1 r1 r2 = true ∧
      movAt st2 r1 r2 = true ∧ hiddenPartsDiffer lab st1 st2 r1 r2 = true := by
  simp only [member] at h
  split at h
  · rename_i r1 r2 hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', is_low_SState, isLow] at h
    exact ⟨r1, r2, hi, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ hv hm hP
  obtain ⟨r1, r2, -, hhigh, hm1, hm2, hdiff⟩ := member_spec hm
  simp only [st_pc, pc_lab] at hhigh
  obtain ⟨a1, rs1', -, hr1, hu1, hs1, -⟩ := fstep_mov_of_movAt hm1
  obtain ⟨a2, rs2', -, hr2, hu2, hs2, -⟩ := fstep_mov_of_movAt hm2
  have hind : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) .L))
      (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) .L)) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨_, _, hpc, hst, hrg⟩ := Lib.indist_St_low h (Lib.flows_L lab)
    simp only [hiddenPartsDiffer, st_pc, st_stack, st_regs, Bool.or_eq_true, bne_iff_ne,
      ne_eq, Bool.not_eq_true'] at hdiff
    injection hpc with hj
    rcases hdiff with (hj' | hs) | hr
    · exact absurd (by omega) hj'
    · rw [Lib.indist_stack_iff, hst] at hs; cases hs
    · rw [regs_mov_not_indist hr1 hr2 hu1 hu2 hr] at hrg; cases hrg
  apply hP
  have hv' : (indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
      (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) &&
      well_formed (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) &&
      well_formed (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2))) = true := hv
  simp only [propSSNI_smart, hv', ite_true, hs1, hs2, is_low_SState, st_pc, pc_lab, isLow,
    hhigh, Lib.flows_L, hind, Bool.false_and, Bool.false_eq_true, ite_false]

end IFC.Claims.OpMov_2
