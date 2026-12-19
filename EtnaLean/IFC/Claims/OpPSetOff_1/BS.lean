import EtnaLean.IFC.Claims.OpPSetOff_1.Step
import EtnaLean.IFC.Lib.Reach
/-!
# IFC/OpPSetOff_1: bug soundness

On a member, the buggy step of st1 runs, and writes `Ptr fp1 n1 @ L` into `r3`. Then either
- the PC is observable, both states run the same `PSetOff` (`indist`), and the two new pointers
  `Ptr fp1 n1 @ L` and `Ptr fp2 n2 @ L` differ, so the registers are distinguishable at `r3`
  (`regs_not_indist`); or
- in one of the states (st1 or, at an observable PC, st2) the frame `fp` reaches, at some label
  `l` above the PC label, a frame whose stamp does not flow to `l`. The new `L`-labelled pointer
  is a root at `l`, so that frame is reachable in the result, which is not well formed
  (`not_wf_of_frameReachesHighStamp`).

Either way `propSSNI_smart` answers `some false`. The step keeps the PC label, so a step from a
non-observable PC stays there, and `propSSNI_smart` reads `well_formed st1'`.
-/

namespace IFC.Claims.OpPSetOff_1
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-! ## Registers -/

/-- Writing a register that exists succeeds. -/
theorem registerUpdate_of_registerContent {r : regSet} {i : regId} {a : Atom} (b : Atom)
    (h : registerContent r i = some a) : ∃ r', registerUpdate r i b = some r' := by
  obtain ⟨h0, hlt⟩ := Lib.nth_error_Z_some_iff.1 ⟨a, h⟩
  simp only [registerUpdate, Lib.update_list_Z_eq]
  have hc : 0 ≤ i ∧ i.toNat < r.length := ⟨h0, (Int.toNat_lt h0).2 hlt⟩
  simp only [hc, and_self, ite_true, Option.some.injEq, exists_eq']

/-- Writing two different values, both labelled `L`, into the same register makes the register
lists distinguishable. -/
theorem regs_not_indist {lab : Label} {rs1 rs2 rs1' rs2' : regSet} {i : regId} {v v' : Value}
    (hne : v ≠ v') (h1 : registerUpdate rs1 i (Atm v bot) = some rs1')
    (h2 : registerUpdate rs2 i (Atm v' bot) = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  cases hi : indist_list indist_atom lab rs1' rs2'
  · rfl
  have e1 := Lib.nth_error_Z_update h1 i
  have e2 := Lib.nth_error_Z_update h2 i
  simp only [ite_true] at e1 e2
  have := Lib.indist_list_nth_error_Z_some hi e1 e2
  simp [indist_atom, indist_value, bot, Lib.flows_L, hne] at this

/-! ## The operands -/

theorem psetoffOperands_spec {st : SState} {fp : mframe} {n : Int}
    (h : psetoffOperands st = some (fp, n)) :
    ∃ r1 r2 r3 off K1 K2 a3, SState_instr_lookup st = some (PSetOff r1 r2 r3) ∧
      registerContent (st_regs st) r1 = some (Atm (Vptr (Ptr fp off)) K1) ∧
      registerContent (st_regs st) r2 = some (Atm (Vint n) K2) ∧
      registerContent (st_regs st) r3 = some a3 := by
  unfold psetoffOperands at h
  split at h
  · rename_i r1 r2 r3 hi
    split at h
    · rename_i fp' off K1 n' K2 a3 c1 c2 c3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨r1, r2, r3, off, K1, K2, a3, hi, c1, c2, c3⟩
    · cases h
  · cases h

/-- On a state with `PSetOff` operands `(fp, n)`, the buggy step runs and writes `Ptr fp n @ L`
into `r3`, keeping the PC label. -/
theorem buggy_step {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {fp : mframe} {n : Int} (h : psetoffOperands (St im μ σ r (PAtm j LPC)) = some (fp, n)) :
    ∃ r1 r2 r3 r', nth_error_Z im j = some (PSetOff r1 r2 r3) ∧
      registerUpdate r r3 (Atm (Vptr (Ptr fp n)) bot) = some r' ∧
      fstep IFC.Sb_OpPSetOff_1.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) LPC)) := by
  obtain ⟨r1, r2, r3, off, K1, K2, a3, hi, c1, c2, c3⟩ := psetoffOperands_spec h
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  simp only [st_regs] at c1 c2 c3
  obtain ⟨r', u⟩ := registerUpdate_of_registerContent (Atm (Vptr (Ptr fp n)) bot) c3
  refine ⟨r1, r2, r3, r', hi, u, ?_⟩
  simp only [fstep_pSetOff_Sb hi, pSetOffStep, pSetOffRegs, c1, c2, bugLab, u, Option.map_some]

/-! ## Reachability from one frame -/

/-- `reachable_from_root_set` reads the state only through its memory. -/
theorem reachable_from_root_set_congr (obs : Label) {st st' : SState}
    (h : st_mem st = st_mem st') (fuel : Nat) (V W : List mframe) :
    reachable_from_root_set obs st fuel V W = reachable_from_root_set obs st' fuel V W := by
  induction fuel generalizing V W with
  | zero => rfl
  | succ fuel ih =>
    cases W with
    | nil => rfl
    | cons b t => simp only [reachable_from_root_set, h, ih]

/-- A frame reachable from `fp` (`reachableFromFrame`) is reachable in any state with the same
memory in which `fp` is reachable. -/
theorem reach_of_mem_reachableFromFrame {l : Label} {st st' : SState} {fp mf : mframe}
    (hmem : st_mem st = st_mem st') (hfp : Lib.Reach l st' fp)
    (h : mf ∈ reachableFromFrame l st fp) : Lib.Reach l st' mf := by
  unfold reachableFromFrame at h
  rw [reachable_from_root_set_congr l hmem] at h
  exact Lib.reachable_from_root_set_sound _ [] [fp] (by simp)
    (fun b hb => by rw [List.mem_singleton.1 hb]; exact hfp) mf h

theorem frameReachesHighStamp_spec {st : SState} {fp : mframe}
    (h : frameReachesHighStamp st fp = true) :
    ∃ l mf, flows (pc_lab (st_pc st)) l = true ∧ mf ∈ reachableFromFrame l st fp ∧
      flows mf.2 l = false := by
  simp only [frameReachesHighStamp, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Memory.stamp, isLow] at h
  obtain ⟨l, -, hl, mf, hmf, hs⟩ := h
  exact ⟨l, mf, hl, hmf, hs⟩

/-- If `fp` reaches a frame stamped too high, a state with the same memory and PC label that
holds an `L`-labelled pointer into `fp` in a register is not well formed. -/
theorem not_wf_of_frameReachesHighStamp {im im' : imem} {μ : memory} {σ σ' : Stack}
    {r r' : regSet} {j j' : Int} {LPC : Label} {fp : mframe} {n : Int}
    (hh : frameReachesHighStamp (St im μ σ r (PAtm j LPC)) fp = true)
    (ha : Atm (Vptr (Ptr fp n)) bot ∈ r') :
    well_formed (St im' μ σ' r' (PAtm j' LPC)) = false := by
  obtain ⟨l, mf, hl, hmf, hs⟩ := frameReachesHighStamp_spec hh
  cases hwf : well_formed (St im' μ σ' r' (PAtm j' LPC))
  · rfl
  have hfp : Lib.Reach l (St im' μ σ' r' (PAtm j' LPC)) fp :=
    Lib.Reach.root (Or.inl ⟨hl, ha⟩) ⟨n, bot, rfl, Lib.flows_bot l⟩
  have := Lib.well_formed_iff.1 hwf l mf 
    (reach_of_mem_reachableFromFrame (st := St im μ σ r (PAtm j LPC)) rfl hfp hmf)
  rw [hs] at this; cases this

theorem mem_of_registerUpdate_self {r r' : regSet} {i : regId} {a : Atom}
    (h : registerUpdate r i a = some r') : a ∈ r' := by
  have e := Lib.nth_error_Z_update h i
  simp only [ite_true] at e
  exact Lib.mem_of_nth_error_Z e

/-! ## The blind predicate, unpacked -/

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ fp1 n1, psetoffOperands st1 = some (fp1, n1) ∧
      (flows (pc_lab (st_pc st1)) lab = true → ∃ fp2 n2, psetoffOperands st2 = some (fp2, n2) ∧
        ((fp1 ≠ fp2 ∨ n1 ≠ n2) ∨ frameReachesHighStamp st1 fp1 = true ∨
          frameReachesHighStamp st2 fp2 = true)) ∧
      (flows (pc_lab (st_pc st1)) lab = false → frameReachesHighStamp st1 fp1 = true) := by
  simp only [member] at h
  cases h1 : psetoffOperands st1 with
  | none => rw [h1] at h; cases h
  | some p =>
    obtain ⟨fp1, n1⟩ := p
    rw [h1] at h
    refine ⟨fp1, n1, rfl, fun hl => ?_, fun hl => ?_⟩
    · simp only [isLow, hl, ite_true] at h
      cases h2 : psetoffOperands st2 with
      | none => rw [h2] at h; cases h
      | some p2 =>
        obtain ⟨fp2, n2⟩ := p2
        rw [h2] at h
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h
        refine ⟨fp2, n2, rfl, ?_⟩
        rcases h with ((h | h) | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · simpa only [isLow, hl, Bool.false_eq_true, ite_false] using h

/-! ## BS -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨fp1, n1, ho1, hlowCase, hhighCase⟩ := member_spec hm
  obtain ⟨r1, r2, r3, rs1', hi1, u1, hs1⟩ := buggy_step ho1
  apply hP
  simp only [st_pc, pc_lab] at hlowCase hhighCase
  cases hl : flows LPC1 lab
  · -- st1's PC is not observable: the result is not well formed.
    have hwf1' := not_wf_of_frameReachesHighStamp (hhighCase hl) (mem_of_registerUpdate_self u1)
      (im' := im1) (σ' := .ST s1) (j' := j1 + 1)
    simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, is_low_SState, st_pc, pc_lab, isLow, hl,
      hwf1', Bool.and_self, Bool.and_false, ite_true, Bool.false_eq_true, ite_false]
  · obtain ⟨fp2, n2, ho2, hcase⟩ := hlowCase hl
    obtain ⟨rfl, -, hpc, -, -⟩ := Lib.indist_St_low hind hl
    cases hpc
    obtain ⟨r1', r2', r3', rs2', hi2, u2, hs2⟩ := buggy_step ho2
    rw [hi1] at hi2
    cases hi2
    have hres : (indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1))
        (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) LPC1)) &&
        well_formed (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1)) &&
        well_formed (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) LPC1))) = false := by
      rcases hcase with hne | hh1 | hh2
      · have hv : Vptr (Ptr fp1 n1) ≠ Vptr (Ptr fp2 n2) := by
          intro he
          simp only [Value.Vptr.injEq, Pointer.Ptr.injEq] at he
          rcases hne with hne | hne
          · exact hne he.1
          · exact hne he.2
        have hregs := regs_not_indist (lab := lab) hv u1 u2
        cases hi : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1))
            (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) LPC1))
        · simp
        · obtain ⟨-, -, -, -, hr⟩ := Lib.indist_St_low hi hl
          rw [hregs] at hr; cases hr
      · rw [not_wf_of_frameReachesHighStamp hh1 (mem_of_registerUpdate_self u1)]
        simp
      · rw [not_wf_of_frameReachesHighStamp hh2 (mem_of_registerUpdate_self u2)]
        simp
    simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, is_low_SState, st_pc, pc_lab, isLow,
      hl, hres, Bool.and_self, ite_true]

end IFC.Claims.OpPSetOff_1
