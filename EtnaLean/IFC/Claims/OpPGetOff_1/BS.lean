import EtnaLean.IFC.Claims.OpPGetOff_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpPGetOff_1: bug soundness

On a member, both states are at the same `PGetOff r1 r2` from the same observable PC (`indist`),
and `r1` holds pointers with offsets `o1 ≠ o2`. The buggy table labels both offsets `L`, so
register `r2` of the two results is distinguishable (`regs_not_indist`), and `propSSNI_smart`
answers `some false`.
-/

namespace IFC.Claims.OpPGetOff_1
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-! ## Registers -/

theorem registerContent_of_ptrOffsetAt {st : SState} {r : regId} {o : Int}
    (h : ptrOffsetAt st r = some o) :
    ∃ fp K, registerContent (st_regs st) r = some (Atm (Vptr (Ptr fp o)) K) := by
  unfold ptrOffsetAt at h
  split at h
  · rename_i fp _ K hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨fp, K, hc⟩
  · cases h

/-- Writing a register in range succeeds. -/
theorem registerUpdate_some {r : regSet} {i : regId} (a : Atom) (h0 : 0 ≤ i)
    (hlt : i < r.length) : ∃ r', registerUpdate r i a = some r' := by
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

/-! ## The blind predicate, unpacked -/

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ r1 r2 o1 o2, SState_instr_lookup st1 = some (.PGetOff r1 r2) ∧
      is_low_SState st1 lab = true ∧ 0 ≤ r2 ∧ r2 < (st_regs st1).length ∧
      ptrOffsetAt st1 r1 = some o1 ∧ ptrOffsetAt st2 r1 = some o2 ∧ o1 ≠ o2 := by
  simp only [member, lowPGetOffSecretOffset] at h
  cases hi : SState_instr_lookup st1 with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    cases i
    case PGetOff r1 r2 =>
      simp only [regInRange, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hl, h0, hlt⟩, ho⟩ := h
      cases ho1 : ptrOffsetAt st1 r1 with
      | none => rw [ho1] at ho; cases ho
      | some o1 =>
        cases ho2 : ptrOffsetAt st2 r1 with
        | none => rw [ho1, ho2] at ho; cases ho
        | some o2 =>
          rw [ho1, ho2] at ho
          simp only [bne_iff_ne, ne_eq] at ho
          exact ⟨r1, r2, o1, o2, rfl, hl, h0, hlt, ho1, ho2, ho⟩
    all_goals cases h

/-! ## BS -/

/-- On a member, both buggy steps run, to states at the same observable PC whose register `r2`
holds the two different offsets labelled `L`. -/
theorem member_steps {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory} {s1 s2 : List StackFrame}
    {rs1 rs2 : regSet} {pc1 pc2 : Ptr_atom}
    (hm : member (.Var lab (St im1 μ1 (.ST s1) rs1 pc1) (St im2 μ2 (.ST s2) rs2 pc2)) = true)
    (hind : indist lab (St im1 μ1 (.ST s1) rs1 pc1) (St im2 μ2 (.ST s2) rs2 pc2) = true) :
    ∃ st1' st2', fstep IFC.Sb_OpPGetOff_1.rules (St im1 μ1 (.ST s1) rs1 pc1) = some st1' ∧
      fstep IFC.Sb_OpPGetOff_1.rules (St im2 μ2 (.ST s2) rs2 pc2) = some st2' ∧
      is_low_SState st1' lab = true ∧
      indist_list indist_atom lab (st_regs st1') (st_regs st2') = false := by
  obtain ⟨r1, r2, o1, o2, hi, hlow, h0, hlt, ho1, ho2, hne⟩ := member_spec hm
  obtain ⟨j, LPC⟩ := pc1
  obtain ⟨rfl, _, rfl, _, hregs⟩ := Lib.indist_St_low hind hlow
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  obtain ⟨fp1, K1, c1⟩ := registerContent_of_ptrOffsetAt ho1
  obtain ⟨fp2, K2, c2⟩ := registerContent_of_ptrOffsetAt ho2
  simp only [st_regs] at c1 c2 hlt
  have hlt2 : r2 < rs2.length := by rw [← Lib.indist_list_length hregs]; exact hlt
  obtain ⟨rs1', u1⟩ := registerUpdate_some (Atm (Vint o1) bot) h0 hlt
  obtain ⟨rs2', u2⟩ := registerUpdate_some (Atm (Vint o2) bot) h0 hlt2
  have hne' : Vint o1 ≠ Vint o2 := fun h => hne (Value.Vint.inj h)
  refine ⟨St im1 μ1 (.ST s1) rs1' (PAtm (j + 1) LPC), St im1 μ2 (.ST s2) rs2' (PAtm (j + 1) LPC),
    ?_, ?_, hlow, regs_not_indist hne' u1 u2⟩
  · simp only [fstep_pGetOff_Sb hi, pGetOffStep, pGetOffRegs, c1, bugLab, u1, Option.map_some]
  · simp only [fstep_pGetOff_Sb hi, pGetOffStep, pGetOffRegs, c2, bugLab, u2, Option.map_some]

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, pc1⟩, ⟨im2, μ2, ⟨s2⟩, rs2, pc2⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨_, _, _, _, _, hlow, _⟩ := member_spec hm
  obtain ⟨⟨im1', μ1', ⟨s1'⟩, rs1', pc1'⟩, ⟨im2', μ2', ⟨s2'⟩, rs2', pc2'⟩, hs1, hs2, hlow', hregs⟩ :=
    member_steps hm hind
  have hind' : indist lab (St im1' μ1' (.ST s1') rs1' pc1') (St im2' μ2' (.ST s2') rs2' pc2') =
      false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨_, _, _, _, hr⟩ := Lib.indist_St_low h hlow'
    simp only [st_regs] at hregs
    rw [hregs] at hr; cases hr
  apply hP
  simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, hlow, hind', Bool.and_self, ite_true,
    Bool.false_and]

end IFC.Claims.OpPGetOff_1
