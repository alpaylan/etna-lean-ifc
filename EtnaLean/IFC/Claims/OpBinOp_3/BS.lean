import EtnaLean.IFC.Claims.OpBinOp_3.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpBinOp_3: bug soundness

On a member, the PC is observable, so `indist` makes the two states' PCs, instructions and register
labels equal, and the public second operand's value equal too. Both buggy steps run and write
`r3` with the public label `L2`, but with different values (`separates_spec`), so the results are
distinguishable at `r3` and the low-PC branch of `propSSNI_smart` answers `some false`.
-/

namespace IFC.Claims.OpBinOp_3
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- `val_eq` is the derived equality test. -/
theorem val_eq_beq (v w : Value) : val_eq v w = (v == w) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  cases v <;> cases w <;> simp [val_eq]
  case Vptr.Vptr p q =>
    obtain ⟨mf1, i1⟩ := p
    obtain ⟨mf2, i2⟩ := q
    simp

/-- A separating operator gives two defined, different results. -/
theorem separates_spec {o : BinOpT} {a1 a2 b : Value}
    (h : operatorSeparatesFirstOperand o a1 a2 b = true) :
    ∃ v1 v2, eval_binop o a1 b = some v1 ∧ eval_binop o a2 b = some v2 ∧ v1 ≠ v2 := by
  unfold operatorSeparatesFirstOperand at h
  split at h
  · rename_i x1 x2 y
    refine ⟨_, _, rfl, rfl, fun e => ?_⟩
    simp only [Value.Vint.injEq] at e
    simp only [bne_iff_ne, ne_eq] at h
    omega
  · rename_i x1 x2 y
    refine ⟨_, _, rfl, rfl, fun e => ?_⟩
    simp only [Value.Vint.injEq] at e
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.2 (Int.eq_of_mul_eq_mul_right h.1 e)
  · rename_i l1 l2 m
    refine ⟨_, _, rfl, rfl, fun e => ?_⟩
    simp only [Value.Vint.injEq, flows_to] at e
    cases h1 : flows l1 m <;> cases h2 : flows l2 m <;> simp_all
  · rename_i l1 l2 m
    refine ⟨_, _, rfl, rfl, fun e => ?_⟩
    simp only [Value.Vlab.injEq] at e
    simp [e] at h
  · refine ⟨_, _, rfl, rfl, fun e => ?_⟩
    revert h e
    simp only [val_eq_val, Value.Vint.injEq, val_eq_beq]
    cases a1 == b <;> cases a2 == b <;> simp
  · cases h

/-- The blind predicate, unpacked. -/
theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    flows (pc_lab (st_pc st1)) lab = true ∧
    ∃ o r1 r2 r3 a1 l1 b1 l2 a2 l1' b2 l2',
      SState_instr_lookup st1 = some (.BinOp o r1 r2 r3) ∧
      registerContent (st_regs st1) r1 = some (Atm a1 l1) ∧
      registerContent (st_regs st1) r2 = some (Atm b1 l2) ∧
      registerContent (st_regs st2) r1 = some (Atm a2 l1') ∧
      registerContent (st_regs st2) r2 = some (Atm b2 l2') ∧
      flows l1 lab = false ∧ flows l2 lab = true ∧ registerExists (st_regs st1) r3 = true ∧
      operatorSeparatesFirstOperand o a1 a2 b1 = true := by
  simp only [member, secretFirstOperandLeaks, Bool.and_eq_true] at h
  obtain ⟨hpc, h⟩ := h
  refine ⟨hpc, ?_⟩
  split at h
  · rename_i o r1 r2 r3 hi
    split at h
    · rename_i a1 l1 b1 l2 a2 l1' b2 l2' h11 h12 h21 h22
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hl1, hl2⟩, hr3⟩, hsep⟩ := h
      exact ⟨o, r1, r2, r3, a1, l1, b1, l2, a2, l1', b2, l2', hi, h11, h12, h21, h22,
        hl1, hl2, hr3, hsep⟩
    · cases h
  · cases h

/-- Two register sets that hold, at `r3`, atoms with the same observable label and different
values are distinguishable. -/
theorem regs_not_indist {lab : Label} {rs1 rs2 : regSet} {r3 : regId} {v1 v2 : Value} {l : Label}
    (h1 : nth_error_Z rs1 r3 = some (Atm v1 l)) (h2 : nth_error_Z rs2 r3 = some (Atm v2 l))
    (hl : flows l lab = true) (hne : v1 ≠ v2) : indist_list indist_atom lab rs1 rs2 = false := by
  cases h : indist_list indist_atom lab rs1 rs2
  · rfl
  · have ha := Lib.indist_list_nth_error_Z_some h h1 h2
    exact absurd ((Lib.indist_atom_iff.1 ha).2 hl) hne

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨hpc, o, r1, r2, r3, a1, l1, b1, l2, a2, l1', b2, l2', hi, hc11, hc12, hc21, hc22, hl1,
    hl2, hr3, hsep⟩ := member_spec hm
  obtain ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩ := st2
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, hwf1⟩, hwf2⟩ := hv
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs] at hi hc11 hc12 hc21 hc22 hr3 hpc
  -- `indist` at an observable PC: same code and PC, related registers
  obtain ⟨rfl, -, hpceq, -, hregs⟩ := Lib.indist_St_low hind hpc
  simp only [PAtm.injEq] at hpceq
  obtain ⟨rfl, rfl⟩ := hpceq
  -- the second operand is public, so its atom is the same in both states
  obtain ⟨rfl, hb⟩ := Lib.indist_atom_iff.1 (Lib.indist_list_nth_error_Z_some hregs hc12 hc22)
  obtain rfl := hb hl2
  obtain ⟨v1, v2, he1, he2, hne⟩ := separates_spec hsep
  -- both destinations exist
  have hlen := Lib.indist_list_length hregs
  have hr3' : registerExists rs2 r3 = true := by
    simp only [registerExists, Bool.and_eq_true, decide_eq_true_eq] at hr3 ⊢; omega
  obtain ⟨rs1', hu1⟩ := Option.isSome_iff_exists.1
    ((registerUpdate_isSome rs1 r3 (Atm v1 l2)).trans hr3)
  obtain ⟨rs2', hu2⟩ := Option.isSome_iff_exists.1
    ((registerUpdate_isSome rs2 r3 (Atm v2 l2)).trans hr3')
  have hs1 : fstep IFC.Sb_OpBinOp_3.rules (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) =
      some (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1)) := by
    rw [fstep_binOp_Sb hi]
    simp [binOpStep, binOpRegs, hc11, hc12, he1, bugLab, hu1]
  have hs2 : fstep IFC.Sb_OpBinOp_3.rules (St im1 μ2 (.ST s2) rs2 (PAtm j1 LPC1)) =
      some (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) LPC1)) := by
    rw [fstep_binOp_Sb hi]
    simp [binOpStep, binOpRegs, hc21, hc22, he2, bugLab, hu2]
  -- the results differ observably at `r3`
  have hnot : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) LPC1))
      (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) LPC1)) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨-, -, -, -, hr⟩ := Lib.indist_St_low h hpc
    have hn1 := Lib.nth_error_Z_update hu1 r3
    have hn2 := Lib.nth_error_Z_update hu2 r3
    simp only [ite_true] at hn1 hn2
    rw [regs_not_indist hn1 hn2 hl2 hne] at hr
    cases hr
  intro hP
  apply hP
  have hlow : is_low_SState (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) lab = true := hpc
  simp only [propSSNI_smart, hind, hwf1, hwf2, hs1, hs2, hlow, hnot, Bool.and_self, ite_true,
    Bool.false_and]

end IFC.Claims.OpBinOp_3
