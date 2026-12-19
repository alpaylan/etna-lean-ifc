import EtnaLean.IFC.Claims.OpPSetOff_3.Step
import EtnaLean.IFC.Lib.Indist
import EtnaLean.IFC.Lib.Reach
/-!
# IFC/OpPSetOff_3: bug soundness

On a member, st1 (and st2 when its step is read) runs a `PSetOff r1 r2 r3`. The buggy table
writes `Ptr fp n @ K2` to `r3`, with `K2` the offset's label, and keeps the PC label. Two ways
this fails:
- (a) the PC is observable, `K2 ⊑ lab`, and the two frames differ: register `r3` of the two
  results is distinguishable, so `indist` fails;
- (b) some `l` with `pc ⊑ l` and `K2 ⊑ l` does not see the stamp of `fp`: the new pointer is an
  `l`-root of the result (`not_wf_of_reg`), so the result is not well formed.
Under a hidden PC the result's PC stays hidden, so `propSSNI_smart` checks `well_formed st1'`;
under an observable PC it checks `indist` and both results' well-formedness.
-/

namespace IFC.Claims.OpPSetOff_3
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-! ## Registers -/

/-- Writing an existing register succeeds. -/
theorem registerUpdate_some_of_content {r : regSet} {i : regId} {a : Atom} (x : Atom)
    (h : registerContent r i = some a) : ∃ r', registerUpdate r i x = some r' := by
  obtain ⟨h0, hlt⟩ := Lib.nth_error_Z_some_iff.1 ⟨a, h⟩
  simp only [registerUpdate, Lib.update_list_Z_eq]
  have hc : 0 ≤ i ∧ i.toNat < r.length := ⟨h0, (Int.toNat_lt h0).2 hlt⟩
  simp only [hc, and_self, ite_true, Option.some.injEq, exists_eq']

/-! ## The blind predicate, unpacked -/

theorem psetoffOperands_some {st : SState} {fp : mframe} {k1 k2 : Label}
    (h : psetoffOperands st = some (fp, k1, k2)) :
    ∃ r1 r2 r3 off n a, SState_instr_lookup st = some (PSetOff r1 r2 r3) ∧
      registerContent (st_regs st) r1 = some (Atm (Vptr (Ptr fp off)) k1) ∧
      registerContent (st_regs st) r2 = some (Atm (Vint n) k2) ∧
      registerContent (st_regs st) r3 = some a := by
  unfold psetoffOperands at h
  split at h
  · rename_i r1 r2 r3 hi
    split at h
    · rename_i fp' off k1' n k2' a h1 h2 h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨r1, r2, r3, off, n, a, hi, h1, h2, h3⟩
    · cases h
  · cases h

theorem stampHidden_spec {pc : Label} {fp : mframe} {k2 : Label}
    (h : stampHiddenFromOffsetLevel pc fp k2 = true) :
    ∃ l, flows pc l = true ∧ flows k2 l = true ∧ flows (Memory.stamp fp) l = false := by
  simp only [stampHiddenFromOffsetLevel, List.any_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨l, -, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨l, h1, h2, h3⟩

/-! ## The buggy step -/

/-- On the operands of b, the buggy step runs: it writes `Ptr fp n @ K2` to `r3` and keeps the
PC label. -/
theorem step_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {fp : mframe} {k1 k2 : Label}
    (h : psetoffOperands (St im μ σ r (PAtm j LPC)) = some (fp, k1, k2)) :
    ∃ r1 r2 r3 n r', nth_error_Z im j = some (PSetOff r1 r2 r3) ∧
      fstep IFC.Sb_OpPSetOff_3.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ σ r' (PAtm (j + 1) LPC)) ∧
      registerContent r' r3 = some (Atm (Vptr (Ptr fp n)) k2) := by
  obtain ⟨r1, r2, r3, off, n, a, hi, h1, h2, h3⟩ := psetoffOperands_some h
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi h1 h2 h3
  obtain ⟨r', hu⟩ := registerUpdate_some_of_content (Atm (Vptr (Ptr fp n)) (bugLab k1 k2)) h3
  refine ⟨r1, r2, r3, n, r', hi, ?_, ?_⟩
  · simp only [fstep_pSetOff_Sb hi, pSetOffStep, pSetOffRegs, h1, h2, hu, Option.map_some]
  · have := Lib.nth_error_Z_update hu r3
    simpa [registerContent, bugLab] using this

/-- A register pointer into `fp`, observable at `l` under a PC observable at `l`, makes `fp` an
`l`-root; if `l` does not see `fp`'s stamp, the state is not well formed. -/
theorem not_wf_of_reg {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {i : regId} {fp : mframe} {n : Int} {K l : Label}
    (hc : registerContent r i = some (Atm (Vptr (Ptr fp n)) K)) (hpc : flows LPC l = true)
    (hK : flows K l = true) (hs : flows (Memory.stamp fp) l = false) :
    well_formed (St im μ σ r (PAtm j LPC)) = false := by
  cases h : well_formed (St im μ σ r (PAtm j LPC))
  · rfl
  · have hr : Lib.Reach l (St im μ σ r (PAtm j LPC)) fp :=
      Lib.Reach.root (Or.inl ⟨hpc, Lib.mem_of_nth_error_Z hc⟩) ⟨n, K, rfl, hK⟩
    have := Lib.well_formed_iff.1 h l fp hr
    simp only [Memory.stamp] at hs
    rw [hs] at this
    cases this

/-! ## BS -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, pc1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, pc2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  cases ho1 : psetoffOperands (St im1 μ1 (.ST s1) rs1 (PAtm j1 pc1)) with
  | none => simp [member, ho1] at hm
  | some o1 =>
  obtain ⟨fp1, k1, k2⟩ := o1
  obtain ⟨_, _, r3, _, rs1', hi1, hs1, hc1⟩ := step_Sb ho1
  apply hP
  cases hlow : flows pc1 lab
  · -- (b) under a hidden PC: `well_formed st1'` fails.
    have hh : stampHiddenFromOffsetLevel pc1 fp1 k2 = true := by
      cases ho2 : psetoffOperands (St im2 μ2 (.ST s2) rs2 (PAtm j2 pc2)) <;>
        simpa [member, ho1, ho2, hlow, st_pc, pc_lab] using hm
    obtain ⟨l, hpl, hkl, hsl⟩ := stampHidden_spec hh
    have hwf1' := not_wf_of_reg (im := im1) (μ := μ1) (σ := .ST s1) (j := j1 + 1) hc1 hpl hkl hsl
    simp [propSSNI_smart, hind, hwf1, hwf2, hs1, is_low_SState, st_pc, pc_lab, hlow, hwf1']
  · -- an observable PC: both states run the same `PSetOff`.
    obtain ⟨rfl, _, hpc, _, _⟩ := Lib.indist_St_low hind hlow
    cases hpc
    cases ho2 : psetoffOperands (St im1 μ2 (.ST s2) rs2 (PAtm j1 pc1)) with
    | none => simp [member, ho1, ho2, hlow, st_pc, pc_lab] at hm
    | some o2 =>
    obtain ⟨fp2, k1', k2'⟩ := o2
    obtain ⟨_, _, r3', _, rs2', hi2, hs2, hc2⟩ := step_Sb ho2
    rw [hi1, Option.some.injEq, PSetOff.injEq] at hi2
    obtain ⟨-, -, rfl⟩ := hi2
    have hm' : (secretFrameLowOffset lab fp1 fp2 k2 || stampHiddenFromOffsetLevel pc1 fp1 k2 ||
        stampHiddenFromOffsetLevel pc1 fp2 k2') = true := by
      simpa [member, ho1, ho2, hlow, st_pc, pc_lab] using hm
    simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, is_low_SState, st_pc, pc_lab, hlow,
      Bool.and_self, ite_true]
    rcases Bool.or_eq_true _ _ ▸ hm' with hm' | hh2
    · rcases Bool.or_eq_true _ _ ▸ hm' with hsec | hh1
      · -- (a) different frames under an observable `K2`: register `r3` is distinguishable.
        simp only [secretFrameLowOffset, Bool.and_eq_true, bne_iff_ne, ne_eq] at hsec
        obtain ⟨hne, hk2⟩ := hsec
        have hind' : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) pc1))
            (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) pc1)) = false := by
          cases h : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) pc1))
              (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) pc1))
          · rfl
          · obtain ⟨_, _, _, _, hr⟩ := Lib.indist_St_low h hlow
            have ha := Lib.indist_list_nth_error_Z_some hr hc1 hc2
            obtain ⟨rfl, hv⟩ := Lib.indist_atom_iff.1 ha
            have := hv hk2
            simp only [Value.Vptr.injEq, Pointer.Ptr.injEq] at this
            exact absurd this.1 hne
        simp [hind']
      · -- (b) for st1.
        obtain ⟨l, hpl, hkl, hsl⟩ := stampHidden_spec hh1
        simp [not_wf_of_reg (im := im1) (μ := μ1) (σ := .ST s1) (j := j1 + 1) hc1 hpl hkl hsl]
    · -- (b) for st2.
      obtain ⟨l, hpl, hkl, hsl⟩ := stampHidden_spec hh2
      simp [not_wf_of_reg (im := im1) (μ := μ2) (σ := .ST s2) (j := j1 + 1) hc2 hpl hkl hsl]

end IFC.Claims.OpPSetOff_3
