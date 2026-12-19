import EtnaLean.IFC.Claims.OpBinOp_2.Step
/-!
# IFC/OpBinOp_2: the blind predicate, unpacked

`member_spec` reads `member` as a list of hypotheses on the two states; `eval_binop_differ` says
that `operandsDiffer o v1 a b` makes `o` defined on `(v1, a)` and `(v1, b)` with different
results. Shared by BS and FS.
-/

namespace IFC.Claims.OpBinOp_2
open IFC Instr Value Atom Pointer Ptr_atom SState

theorem val_eq_iff (v w : Value) : val_eq v w = true ↔ v = w := by
  cases v <;> cases w <;> simp [val_eq]
  rename_i p q
  cases p; cases q
  simp

/-- `operandsDiffer` makes `o` defined on both operand pairs, with different results. -/
theorem eval_binop_differ {o : BinOpT} {v1 a b : Value} (h : operandsDiffer o v1 a b = true) :
    ∃ c d, eval_binop o v1 a = some c ∧ eval_binop o v1 b = some d ∧ c ≠ d := by
  cases o
  case BEq =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [operandsDiffer, bne_iff_ne, ne_eq] at h
    have hva : val_eq v1 a = (v1 == a) := Bool.eq_iff_iff.2 (by simp [val_eq_iff])
    have hvb : val_eq v1 b = (v1 == b) := Bool.eq_iff_iff.2 (by simp [val_eq_iff])
    simp only [val_eq_val, hva, hvb, ne_eq, Value.Vint.injEq]
    revert h
    cases (v1 == a) <;> cases (v1 == b) <;> simp
  all_goals
    cases v1 <;> cases a <;> cases b <;> simp only [operandsDiffer, reduceCtorEq] at h <;>
      refine ⟨_, _, rfl, rfl, ?_⟩
  case BAdd.Vint.Vint.Vint z x y =>
    simp only [bne_iff_ne, ne_eq] at h
    simp only [ne_eq, Value.Vint.injEq]
    omega
  case BMult.Vint.Vint.Vint z x y =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [ne_eq, Value.Vint.injEq]
    exact fun e => h.2 (Int.eq_of_mul_eq_mul_left h.1 e)
  case BFlowsTo.Vlab.Vlab.Vlab l x y =>
    simp only [bne_iff_ne, ne_eq] at h
    simp only [ne_eq, Value.Vint.injEq, flows_to]
    revert h
    cases flows l x <;> cases flows l y <;> simp
  case BJoin.Vlab.Vlab.Vlab l x y =>
    simp only [ne_eq, Value.Vlab.injEq]
    revert h
    cases l <;> cases x <;> cases y <;> decide

/-- `member`, read off: st1's PC is observable, it is at `BinOp o r1 r2 r3` with `r3` existing,
`r1` holds an observable atom, `r2` an unobservable one in st1 and some atom in st2, and the two
second operands differ in a way `o` does not absorb. -/
theorem member_spec {lab : Label} {im1 im2 : imem} {μ1 μ2 : memory} {σ1 σ2 : Stack}
    {rs1 rs2 : regSet} {pc1 pc2 : Ptr_atom}
    (h : member (.Var lab (St im1 μ1 σ1 rs1 pc1) (St im2 μ2 σ2 rs2 pc2)) = true) :
    flows (pc_lab pc1) lab = true ∧
      ∃ o r1 r2 r3 v1 l1 a l2 b l2', instr_lookup im1 pc1 = some (BinOp o r1 r2 r3) ∧
        (registerContent rs1 r3).isSome = true ∧
        registerContent rs1 r1 = some (Atm v1 l1) ∧ registerContent rs1 r2 = some (Atm a l2) ∧
        registerContent rs2 r2 = some (Atm b l2') ∧
        flows l1 lab = true ∧ flows l2 lab = false ∧ operandsDiffer o v1 a b = true := by
  simp only [member, lowPcBinOpHighSecondOperand, SState_instr_lookup, st_imem, st_pc, st_regs,
    Bool.and_eq_true] at h
  obtain ⟨hpc, h⟩ := h
  refine ⟨hpc, ?_⟩
  split at h
  · rename_i o r1 r2 r3 hi
    simp only [Bool.and_eq_true] at h
    obtain ⟨h3, h⟩ := h
    split at h
    · rename_i v1 l1 a l2 b l2' e1 e2 e3
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨hl1, hl2⟩, hd⟩ := h
      exact ⟨o, r1, r2, r3, v1, l1, a, l2, b, l2', hi, h3, e1, e2, e3, hl1, hl2, hd⟩
    · cases h
  · cases h

end IFC.Claims.OpBinOp_2
