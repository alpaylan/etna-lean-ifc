import EtnaLean.IFC.Claims.OpMLab_2.Step
/-!
# IFC/OpMLab_2: bug soundness

On a valid member both states run the same `MLab ra rd` with its operands present, from a hidden
first PC. The buggy rule lowers both new PC labels to `L`, which every observer sees, so
`propSSNI_smart` takes its high→low branch with both results low and compares them with the
low-PC `indist`: equal PCs, indistinguishable stacks and registers. The step keeps the stack,
moves the PC address from `j` to `j + 1`, and changes only register `rd`, so the difference b
names (PC address, stack, or a register other than `rd`) survives and `indist` fails.
-/

namespace IFC.Claims.OpMLab_2
open IFC Instr Value Atom Ptr_atom SState

/-- A difference outside `skip` is a difference. -/
theorem regsDifferOutside_indist_false {lab : Label} {skip : Int} :
    ∀ {i : Int} {rs1 rs2 : regSet}, regsDifferOutside lab skip i rs1 rs2 = true →
      indist_list indist_atom lab rs1 rs2 = false
  | _, [], [], h => by simp [regsDifferOutside] at h
  | _, [], _ :: _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | i, a1 :: rs1, a2 :: rs2, h => by
    simp only [regsDifferOutside, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨_, ha⟩ | h
    · simp [Lib.indist_list_cons, ha]
    · simp [Lib.indist_list_cons, regsDifferOutside_indist_false h]

/-- A difference outside `skip` survives writing index `skip` (here `skip = i + n`, `n` relative
to the running index `i`). -/
theorem regsDifferOutside_set {lab : Label} {skip : Int} {b1 b2 : Atom} :
    ∀ {i : Int} {rs1 rs2 : regSet} (n : Nat), skip = i + n →
      regsDifferOutside lab skip i rs1 rs2 = true →
      indist_list indist_atom lab (rs1.set n b1) (rs2.set n b2) = false
  | _, [], [], _, _, h => by simp [regsDifferOutside] at h
  | _, [], _ :: _, n, _, _ => by cases n <;> rfl
  | _, _ :: _, [], n, _, _ => by cases n <;> rfl
  | i, a1 :: rs1, a2 :: rs2, 0, hs, h => by
    simp only [regsDifferOutside, hs, Int.natCast_zero, Int.add_zero, bne_self_eq_false,
      Bool.false_and, Bool.false_or] at h
    simp [Lib.indist_list_cons, regsDifferOutside_indist_false h]
  | i, a1 :: rs1, a2 :: rs2, n + 1, hs, h => by
    have hne : (i != skip) = true := by simp only [bne_iff_ne, ne_eq]; omega
    simp only [regsDifferOutside, hne, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with ha | h
    · simp [Lib.indist_list_cons, ha]
    · have := regsDifferOutside_set (i := i + 1) (rs1 := rs1) (rs2 := rs2) (b1 := b1) (b2 := b2)
        n (by omega) h
      simp [Lib.indist_list_cons, this]

/-- A difference outside the destination `rd` survives `MLab`'s register update. -/
theorem regsDifferOutside_update {lab : Label} {rd : Int} {rs1 rs2 rs1' rs2' : regSet}
    {b1 b2 : Atom} (h : regsDifferOutside lab rd 0 rs1 rs2 = true)
    (hu1 : registerUpdate rs1 rd b1 = some rs1') (hu2 : registerUpdate rs2 rd b2 = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  obtain ⟨h0, _, rfl⟩ := Lib.update_list_Z_some hu1
  obtain ⟨_, _, rfl⟩ := Lib.update_list_Z_some hu2
  exact regsDifferOutside_set rd.toNat (by omega) h

theorem flows_L_any (lab : Label) : isLow .L lab = true := by cases lab <;> rfl

/-- `indist` from a PC labelled `L` is the low-PC conjunction. -/
theorem indist_of_pc_L {lab : Label} {im μ σ r j} {st2 : SState} :
    indist lab (St im μ σ r (PAtm j .L)) st2 =
      (indist_imem lab im (st_imem st2) && indist_mem lab μ (st_mem st2) &&
        (PAtm j .L == st_pc st2 && indist_stack lab σ (st_stack st2) &&
          indist_list indist_atom lab r (st_regs st2))) := by
  simp only [indist, st_pc, pc_lab, flows_L_any, Bool.true_or, ite_true, st_imem, st_mem,
    st_stack, st_regs]

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, st1, st2⟩ hv hm hP
  have hv' : (indist lab st1 st2 && well_formed st1 && well_formed st2) = true := hv
  obtain ⟨im1, μ1, σ1, rs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, σ2, rs2, ⟨j2, LPC2⟩⟩ := st2
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨⟨hhigh, hboth⟩, hdiff⟩ := hm
  unfold bothAtMLab at hboth
  split at hboth
  · rename_i ra rd ra' rd' hi1 hi2
    simp only [Bool.and_eq_true, beq_iff_eq] at hboth
    obtain ⟨⟨⟨rfl, rfl⟩, hp1⟩, hp2⟩ := hboth
    obtain ⟨p1, K1, C1, rs1', hr1, hc1, hu1⟩ := mlabOperandsPresent_some hp1
    obtain ⟨p2, K2, C2, rs2', hr2, hc2, hu2⟩ := mlabOperandsPresent_some hp2
    simp only [st_regs, st_mem] at hr1 hc1 hu1 hr2 hc2 hu2
    simp only [lowViewDiffers, hi1, st_pc, st_stack, st_regs, Bool.or_eq_true] at hdiff
    have hind : indist lab (St im1 μ1 σ1 rs1' (PAtm (j1 + 1) .L))
        (St im2 μ2 σ2 rs2' (PAtm (j2 + 1) .L)) = false := by
      rw [indist_of_pc_L]
      simp only [st_pc, st_stack, st_regs]
      rcases hdiff with (hj | hs) | hr
      · have : j1 + 1 ≠ j2 + 1 := by simp only [bne_iff_ne, ne_eq] at hj; omega
        simp [this]
      · simp only [Bool.not_eq_true'] at hs
        simp [hs]
      · simp [regsDifferOutside_update hr hu1 hu2]
    have hh : isLow LPC1 lab = false := by simpa [st_pc, pc_lab] using hhigh
    apply hP
    simp only [propSSNI_smart, hv', ite_true, fstep_mlab_Sb hi1 hr1 hc1 hu1,
      fstep_mlab_Sb hi2 hr2 hc2 hu2, is_low_SState, st_pc, pc_lab, flows_L_any, hind,
      Bool.false_and]
    simp [hh]
  · cases hboth

end IFC.Claims.OpMLab_2
