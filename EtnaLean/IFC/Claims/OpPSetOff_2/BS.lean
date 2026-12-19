import EtnaLean.IFC.Claims.OpPSetOff_2.Step
/-!
# IFC/OpPSetOff_2: bug soundness

On a member, both states are at `PSetOff r1 r2 r3` from an observable PC, `r1` holds pointers
with observable labels `K1`, `K1'`, and `r2` holds integers `n1 ≠ n2`. The buggy table labels
the new pointers `K1` and `K1'`, so register `r3` of the two results holds observable atoms with
different values (`regs_not_indist`). The PCs stay observable, so `indist` compares the
registers, and `propSSNI_smart` answers `some false`. No indistinguishability of the inputs is
used beyond the precondition of `propSSNI_smart`.
-/

namespace IFC.Claims.OpPSetOff_2
open IFC Etna Instr Value Atom Ptr_atom Pointer StackFrame Stack SState

/-! ## Registers -/

theorem registerContent_of_lowPointerReg {lab : Label} {rs : regSet} {r : regId}
    (h : lowPointerReg lab rs r = true) :
    ∃ fp o K, registerContent rs r = some (Atm (Vptr (Ptr fp o)) K) ∧ flows K lab = true := by
  unfold lowPointerReg at h
  split at h
  · rename_i p K hc
    obtain ⟨fp, o⟩ := p
    exact ⟨fp, o, K, hc, h⟩
  · cases h

theorem registerContent_of_intReg {rs : regSet} {r : regId} {n : Int}
    (h : intReg rs r = some n) : ∃ K, registerContent rs r = some (Atm (Vint n) K) := by
  unfold intReg at h
  split at h
  · rename_i K hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨K, hc⟩
  · cases h

/-- Writing an existing register succeeds. -/
theorem registerUpdate_some {rs : regSet} {i : regId} (a : Atom) (h : regExists rs i = true) :
    ∃ rs', registerUpdate rs i a = some rs' := by
  simp only [regExists, registerContent, Option.isSome_iff_exists] at h
  obtain ⟨h0, hlt⟩ := Lib.nth_error_Z_some_iff.1 h
  simp only [registerUpdate, Lib.update_list_Z_eq]
  have hc : 0 ≤ i ∧ i.toNat < rs.length := ⟨h0, (Int.toNat_lt h0).2 hlt⟩
  simp only [hc, and_self, ite_true, Option.some.injEq, exists_eq']

/-- Writing two different values, the first with an observable label, into the same register
makes the register lists distinguishable. -/
theorem regs_not_indist {lab K K' : Label} {rs1 rs2 rs1' rs2' : regSet} {i : regId}
    {v v' : Value} (hne : v ≠ v') (hK : flows K lab = true)
    (h1 : registerUpdate rs1 i (Atm v K) = some rs1')
    (h2 : registerUpdate rs2 i (Atm v' K') = some rs2') :
    indist_list indist_atom lab rs1' rs2' = false := by
  cases hi : indist_list indist_atom lab rs1' rs2'
  · rfl
  have e1 := Lib.nth_error_Z_update h1 i
  have e2 := Lib.nth_error_Z_update h2 i
  simp only [ite_true] at e1 e2
  have := Lib.indist_list_nth_error_Z_some hi e1 e2
  simp [indist_atom, indist_value, hK, hne] at this

/-! ## The blind predicate, unpacked -/

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ r1 r2 r3 n1 n2, SState_instr_lookup st1 = some (.PSetOff r1 r2 r3) ∧
      SState_instr_lookup st2 = some (.PSetOff r1 r2 r3) ∧
      is_low_SState st1 lab = true ∧ is_low_SState st2 lab = true ∧
      lowPointerReg lab (st_regs st1) r1 = true ∧ lowPointerReg lab (st_regs st2) r1 = true ∧
      regExists (st_regs st1) r3 = true ∧ regExists (st_regs st2) r3 = true ∧
      intReg (st_regs st1) r2 = some n1 ∧ intReg (st_regs st2) r2 = some n2 ∧ n1 ≠ n2 := by
  simp only [member, psetoffSecretOffset] at h
  cases hi1 : SState_instr_lookup st1 with
  | none => rw [hi1] at h; cases h
  | some i1 =>
    cases hi2 : SState_instr_lookup st2 with
    | none => rw [hi1, hi2] at h; cases i1 <;> cases h
    | some i2 =>
      rw [hi1, hi2] at h
      cases i1 <;> cases i2 <;> try cases h
      rename_i r1 r2 r3 r1' r2' r3'
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hl1⟩, hl2⟩, hp1⟩, hp2⟩, he1⟩, he2⟩, hn⟩ := h
      cases hn1 : intReg (st_regs st1) r2 with
      | none => rw [hn1] at hn; cases hn
      | some n1 =>
        cases hn2 : intReg (st_regs st2) r2 with
        | none => rw [hn1, hn2] at hn; cases hn
        | some n2 =>
          rw [hn1, hn2] at hn
          simp only [bne_iff_ne, ne_eq] at hn
          exact ⟨r1, r2, r3, n1, n2, rfl, rfl, hl1, hl2, hp1, hp2, he1, he2, hn1, hn2, hn⟩

/-! ## BS -/

/-- One buggy step on a member's state: it runs, to a state at an observable PC whose register
`r3` holds the pointer `Ptr fp n` labelled with `r1`'s observable label. -/
theorem member_step {lab : Label} {st : SState} {r1 r2 r3 : regId} {n : Int}
    (hi : SState_instr_lookup st = some (.PSetOff r1 r2 r3)) (hl : is_low_SState st lab = true)
    (hp : lowPointerReg lab (st_regs st) r1 = true) (he : regExists (st_regs st) r3 = true)
    (hn : intReg (st_regs st) r2 = some n) :
    ∃ fp K st', flows K lab = true ∧
      registerUpdate (st_regs st) r3 (Atm (Vptr (Ptr fp n)) K) = some (st_regs st') ∧
      fstep IFC.Sb_OpPSetOff_2.rules st = some st' ∧ is_low_SState st' lab = true := by
  obtain ⟨im, μ, σ, rs, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  simp only [st_regs] at hp he hn
  obtain ⟨fp, o, K, c1, hK⟩ := registerContent_of_lowPointerReg hp
  obtain ⟨K2, c2⟩ := registerContent_of_intReg hn
  obtain ⟨rs', u⟩ := registerUpdate_some (Atm (Vptr (Ptr fp n)) K) he
  refine ⟨fp, K, St im μ σ rs' (PAtm (j + 1) LPC), hK, u, ?_, hl⟩
  simp only [fstep_pSetOff_Sb hi, pSetOffStep, pSetOffRegs, c1, c2, bugLab, u, Option.map_some]

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm hP
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  obtain ⟨r1, r2, r3, n1, n2, hi1, hi2, hl1, hl2, hp1, hp2, he1, he2, hn1, hn2, hne⟩ :=
    member_spec hm
  obtain ⟨fp1, K1, st1', hK1, u1, hs1, hl1'⟩ := member_step hi1 hl1 hp1 he1 hn1
  obtain ⟨fp2, K2, st2', -, u2, hs2, -⟩ := member_step hi2 hl2 hp2 he2 hn2
  have hne' : Vptr (Ptr fp1 n1) ≠ Vptr (Ptr fp2 n2) := fun h => hne (by cases h; rfl)
  have hregs := regs_not_indist hne' hK1 u1 u2
  have hind' : indist lab st1' st2' = false := by
    simp only [is_low_SState] at hl1'
    simp only [indist, hl1', Bool.true_or, ite_true, hregs, Bool.and_false]
  apply hP
  simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, hl1, hind', Bool.and_self, ite_true,
    Bool.false_and]

end IFC.Claims.OpPSetOff_2
