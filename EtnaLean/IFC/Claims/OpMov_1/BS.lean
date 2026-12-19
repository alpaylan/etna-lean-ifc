import EtnaLean.IFC.Claims.OpMov_1.Step
import EtnaLean.IFC.Lib.Reach
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpMov_1: bug soundness

On a valid member, the first state's buggy step runs (`fstep_Sb_mov`): it writes the source value
with label `L` into `r2` and keeps the PC label. With an observable PC the second state is at the
same `Mov` (`movRegs_of_indist_low`) and steps too, and `propSSNI_smart` answers
`indist lab st1' st2' && well_formed st1' && well_formed st2'`; with a hidden PC the result stays
hidden and it answers `indist lab st1 st1' && well_formed st1'`.

- (a) `secretSourceDiffers` (observable PC): the two results hold `v1@L` and `v2@L` at `r2`
  with `v1 ≠ v2`, so they are distinguishable.
- (b) `hiddenPointerToHighStamp` on a state: the result holds `ptr(fp)@L` at `r2`, a root at `l`
  (the PC label flows to `l`), so every frame reachable from `fp` alone at `l` is reachable in
  the result (`reach_of_framesReachableFrom`, from `Lib.reachable_from_root_set_sound`), and one
  of them has a stamp that does not flow to `l`: the result is not well formed
  (`wf_Sb_mov_false`, through `Lib.well_formed_iff`).
-/

namespace IFC.Claims.OpMov_1
open IFC Etna Instr Value Atom Pointer Ptr_atom SState

/-- `reachable_from_root_set` reads the state only through its memory. -/
theorem reachable_from_root_set_congr {obs : Label} {st st' : SState}
    (hm : st_mem st = st_mem st') (fuel : Nat) (V W : List mframe) :
    reachable_from_root_set obs st fuel V W = reachable_from_root_set obs st' fuel V W := by
  induction fuel generalizing V W with
  | zero => rfl
  | succ fuel ih =>
    cases W with
    | nil => rfl
    | cons h t => simp only [reachable_from_root_set, hm, ih]

/-- A frame reachable from `fp` alone, in a state with the same memory where `fp` is reachable,
is reachable there. -/
theorem reach_of_framesReachableFrom {l : Label} {st st' : SState} {fp f : mframe}
    (hm : st_mem st = st_mem st') (hfp : Lib.Reach l st' fp)
    (hf : f ∈ framesReachableFrom l st fp) : Lib.Reach l st' f := by
  unfold framesReachableFrom at hf
  rw [reachable_from_root_set_congr hm] at hf
  refine Lib.reachable_from_root_set_sound _ [] [fp] (by simp) (fun b hb => ?_) f hf
  rw [List.mem_singleton] at hb
  subst hb
  exact hfp

/-- (b): the buggy `Mov` relabels the hidden pointer to `L`, making it a root at `l`, and the
result is not well formed. -/
theorem wf_Sb_mov_false {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {st' : SState}
    (hm : movRegs (St im μ σ r (PAtm j LPC)) = some (r1, r2))
    (hh : hiddenPointerToHighStamp (St im μ σ r (PAtm j LPC)) r1 = true)
    (hs : fstep IFC.Sb_OpMov_1.rules (St im μ σ r (PAtm j LPC)) = some st') :
    well_formed st' = false := by
  obtain ⟨v, K, r', hr, hu, hs'⟩ := fstep_Sb_mov hm
  rw [hs'] at hs
  injection hs with hs
  subst hs
  obtain ⟨fp, i, k, l, f, hr', hpc, -, hf, hstamp⟩ := hiddenPointerToHighStamp_spec hh
  simp only [st_regs, st_pc] at hr' hpc
  rw [hr] at hr'
  simp only [Option.some.injEq, Atom.Atm.injEq] at hr'
  obtain ⟨rfl, -⟩ := hr'
  have hroot : Lib.Reach l (St im μ σ r' (PAtm (j + 1) LPC)) fp :=
    Lib.Reach.root (a := Atm (Vptr (Ptr fp i)) .L)
      (Or.inl ⟨hpc, Lib.mem_of_nth_error_Z (l := r') (n := r2)
        (by rw [Lib.nth_error_Z_update hu]; simp)⟩)
      ⟨i, .L, rfl, Lib.flows_L l⟩
  cases hw : well_formed (St im μ σ r' (PAtm (j + 1) LPC))
  · rfl
  · have := Lib.well_formed_iff.1 hw l f
      (reach_of_framesReachableFrom (st := St im μ σ r (PAtm j LPC)) rfl hroot hf)
    unfold Memory.stamp at hstamp
    rw [this] at hstamp
    cases hstamp

/-- Lists with distinguishable atoms at one index are distinguishable. -/
theorem not_indist_of_nth_error {lab : Label} {rs1 rs2 : regSet} {k : Int} {b1 b2 : Atom}
    (h1 : nth_error_Z rs1 k = some b1) (h2 : nth_error_Z rs2 k = some b2)
    (hb : indist_atom lab b1 b2 = false) : indist_list indist_atom lab rs1 rs2 = false := by
  cases hi : indist_list indist_atom lab rs1 rs2
  · rfl
  · rw [Lib.indist_list_nth_error_Z_some hi h1 h2] at hb; cases hb

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ hv hm hP
  obtain ⟨r1, r2, hm1, hcase⟩ := member_spec hm
  have hv' : (indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
      (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) &&
      well_formed (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) &&
      well_formed (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2))) = true := hv
  have hind := (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hv').1).1
  obtain ⟨v1, K1, rs1', hr1, hu1, hs1⟩ := fstep_Sb_mov hm1
  apply hP
  cases hl : flows LPC1 lab
  · -- hidden PC: only (b) on the first state applies, and the result stays hidden
    have hb : hiddenPointerToHighStamp (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) r1 = true := by
      rcases hcase with h | h | ⟨h, -⟩
      · obtain ⟨-, -, -, -, hpc, -⟩ := secretSourceDiffers_spec h
        simp only [st_pc, pc_lab, hl] at hpc; cases hpc
      · exact h
      · simp only [is_low_SState, st_pc, pc_lab, isLow, hl] at h; cases h
    simp only [propSSNI_smart, hv', ite_true, hs1, is_low_SState, st_pc, pc_lab, isLow, hl,
      wf_Sb_mov_false hm1 hb hs1, Bool.and_false, Bool.false_eq_true, ite_false]
  · -- observable PC: both states step
    have hm2 := movRegs_of_indist_low hind hl hm1
    obtain ⟨v2, K2, rs2', hr2, hu2, hs2⟩ := fstep_Sb_mov hm2
    suffices h : (indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1))
        (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) LPC2)) &&
        well_formed (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1)) &&
        well_formed (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) LPC2))) = false by
      simp only [propSSNI_smart, hv', ite_true, hs1, hs2, is_low_SState, st_pc, pc_lab, isLow,
        hl, h]
    rcases hcase with h | h | ⟨-, h⟩
    · -- (a): the results differ at `r2`
      obtain ⟨w1, k, w2, k2, -, h1, h2, -, hne⟩ := secretSourceDiffers_spec h
      simp only [st_regs] at h1 h2
      rw [hr1] at h1; rw [hr2] at h2
      simp only [Option.some.injEq, Atom.Atm.injEq] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      have hi : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1))
          (St im2 μ2 (.ST s2) rs2' (PAtm (j2 + 1) LPC2)) = false := by
        cases hi : indist lab _ _
        · rfl
        obtain ⟨-, -, -, -, hrg⟩ := Lib.indist_St_low hi hl
        have hat : indist_atom lab (Atm v1 .L) (Atm v2 .L) = false := by
          simp [indist_atom, indist_value, Lib.flows_L, hne]
        rw [not_indist_of_nth_error (k := r2) (by rw [Lib.nth_error_Z_update hu1]; simp)
          (by rw [Lib.nth_error_Z_update hu2]; simp) hat] at hrg
        cases hrg
      rw [hi]; rfl
    · -- (b) on the first state
      rw [wf_Sb_mov_false hm1 h hs1]; simp
    · -- (b) on the second state
      rw [wf_Sb_mov_false hm2 h hs2]; simp

end IFC.Claims.OpMov_1
