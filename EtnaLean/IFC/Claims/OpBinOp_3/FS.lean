import EtnaLean.IFC.Claims.OpBinOp_3.BS
/-!
# IFC/OpBinOp_3: fix soundness and its footprint

FS as written is false: a `BinOp` whose first operand's label does not flow to the second's
writes the label `L2` under the buggy table and `join L1 L2` under the base table, also when the
input is not a member (`fix_soundness_refuted`). The exact footprint is `stepChanged`: some
state is at a `BinOp` that runs and whose first operand's label does not flow to the second's.
It is a pure input condition (the instruction at the PC and the labels and values of its operand
registers).
-/

namespace IFC.Claims.OpBinOp_3
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- The state is at a `BinOp` that runs (both operands exist, the operation is defined, the
destination exists) whose first operand's label does not flow to the second's: exactly where the
result labels `L2` (buggy) and `join L1 L2` (base) differ. -/
def binOpChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BinOp o r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm v1 L1), some (Atm v2 L2) =>
      (eval_binop o v1 v2).isSome && registerExists (st_regs st) r3 && !flows L1 L2
    | _, _ => false
  | _ => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `BinOp` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => binOpChanges st1 || binOpChanges st2

/-- The base result label `join L1 L2` is the buggy one `L2` exactly when `L1` flows to `L2`. -/
theorem eq_join_iff (L1 L2 : Label) : L2 = join L1 L2 ↔ flows L1 L2 = true := by
  cases L1 <;> cases L2 <;> decide

/-- Two updates of the same register, mapped through an injective function, agree exactly when
the register does not exist or the atoms are equal. -/
theorem map_registerUpdate_eq_iff {g : regSet → SState} (hg : ∀ x y, g x = g y → x = y)
    (r : regSet) (r3 : regId) (a a' : Atom) :
    (registerUpdate r r3 a).map g = (registerUpdate r r3 a').map g ↔
      registerExists r r3 = false ∨ a = a' := by
  rw [Option.map_inj_right hg, ← Bool.not_eq_true, ← registerUpdate_isSome r r3 a]
  unfold registerUpdate
  rw [Lib.update_list_Z_eq, Lib.update_list_Z_eq]
  by_cases hr : 0 ≤ r3 ∧ r3.toNat < r.length
  · simp only [hr, and_self, ite_true, Option.some.injEq, Option.isSome_some, not_true_eq_false,
      false_or]
    constructor
    · intro h
      have := congrArg (·[r3.toNat]?) h
      simpa [List.getElem?_set_self hr.2] using this
    · intro h; rw [h]
  · simp [hr]

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpBinOp_3.rules st = fstep IFC.Sf.rules st ↔ binOpChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none =>
    simp [fstep, binOpChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case BinOp o r1 r2 r3 =>
      rw [fstep_binOp_Sb hi, fstep_binOp_Sf hi]
      simp only [binOpChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, hi,
        binOpStep, binOpRegs]
      cases registerContent r r1 with
      | none => simp
      | some a1 =>
        cases registerContent r r2 with
        | none => cases a1; simp
        | some a2 =>
          obtain ⟨v1, L1⟩ := a1
          obtain ⟨v2, L2⟩ := a2
          simp only
          cases eval_binop o v1 v2 with
          | none => simp
          | some v =>
            simp only [Option.isSome_some, Bool.true_and]
            rw [map_registerUpdate_eq_iff (fun _ _ h => by injection h)]
            simp only [bugLab, Atom.Atm.injEq, true_and, eq_join_iff]
            cases registerExists r r3 <;> cases flows L1 L2 <;> simp
    all_goals
      simp only [binOpChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, iff_true]
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

theorem footprint_eq (x : Input) (h : stepChanged x = false) : Sb x = Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_false_iff] at h
  simp only [Sb, Sf, (fstep_eq_iff st1).2 h.1, (fstep_eq_iff st2).2 h.2]

theorem footprint_ne (x : Input) (h : stepChanged x = true) : Sb x ≠ Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_true] at h
  intro he
  simp only [Sb, Sf, Prod.mk.injEq] at he
  rcases h with h | h
  · rw [(fstep_eq_iff st1).1 he.1] at h; cases h
  · rw [(fstep_eq_iff st2).1 he.2] at h; cases h

/-- FS under the footprint hypothesis. -/
theorem fix_soundness_footprint :
    ∀ x, Valid x → member x = false → stepChanged x = false → Sb x = Sf x :=
  fun x _ _ h => footprint_eq x h

/-- b ⊆ ¬r: every member is at a changed step (the first state's secret first operand cannot
flow to its public second operand). -/
theorem member_stepChanged (x : Input) (h : member x = true) : stepChanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨_, o, r1, r2, r3, a1, l1, b1, l2, _, _, _, _, hi, hc11, hc12, _, _, hl1, hl2, hr3,
    hsep⟩ := member_spec h
  obtain ⟨v1, _, he1, _, _⟩ := separates_spec hsep
  have hf : flows l1 l2 = false := by
    cases h12 : flows l1 l2
    · rfl
    · rw [Lib.flows_trans h12 hl2] at hl1; cases hl1
  simp [stepChanged, binOpChanges, hi, hc11, hc12, he1, hr3, hf]

/-! ## Witnesses -/

/-- Registers `[Vint 0 @ H, Vint 0 @ L]`, `BinOp BAdd 0 1 0` at PC `0` with label `L`. -/
def wState : SState :=
  St [BinOp .BAdd 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .H, Atm (Vint 0) .L]
    (PAtm 0 .L)

/-- FS refuted: two equal states, observer `L`. Not a member (the secret operands are equal), but
the result label is `L` under the buggy table and `H` under the base table. -/
def fsWitness : Input := .Var .L wState wState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

end IFC.Claims.OpBinOp_3
