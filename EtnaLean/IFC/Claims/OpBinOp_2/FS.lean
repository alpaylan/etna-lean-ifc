import EtnaLean.IFC.Claims.OpBinOp_2.Member
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpBinOp_2: fix soundness

- FS is REFUTED (`fix_soundness_refuted`, `fix_soundness_false`): two equal states at a `BinOp`
  whose second operand is high and first is low are not members, and the result labels differ
  (`L` against `H`).
- Quantified by an exact footprint, a pure input condition: `changed x` (some state is at a
  `BinOp` that runs and whose second operand's label does not flow to the first's, so
  `L1 ≠ L1 ⊔ L2`). `Sb x = Sf x ↔ changed x = false` (`Sb_eq_Sf_iff`, no `Valid` needed).
  b ⊆ changed (`member_changed`). P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`).
  `changed ∖ member` contains collateral change (`collateral_witness`).
-/

namespace IFC.Claims.OpBinOp_2
open IFC Etna Instr Value Atom Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `BinOp BAdd 0 1 0` at PC `0@L`, register 0 = `0@L`, register 1 = `0@H`. -/
def fsWitnessState : SState :=
  St [BinOp .BAdd 0 1 0] (Memory.empty Atom) (ST []) [Atm (Vint 0) .L, Atm (Vint 0) .H]
    (PAtm 0 .L)

/-- Two equal states, observer `L`: not a member (the second operands are equal), but the
buggy step writes `0@L` and the base step `0@H`. -/
def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-! ## The footprint -/

/-- The operand values have the type operator `o` is defined on. -/
def operandsFit : BinOpT → Value → Value → Bool
  | .BAdd, .Vint _, .Vint _ => true
  | .BMult, .Vint _, .Vint _ => true
  | .BJoin, .Vlab _, .Vlab _ => true
  | .BFlowsTo, .Vlab _, .Vlab _ => true
  | .BEq, _, _ => true
  | _, _, _ => false

theorem eval_binop_isSome (o : BinOpT) (v1 v2 : Value) :
    (eval_binop o v1 v2).isSome = operandsFit o v1 v2 := by
  cases o <;> cases v1 <;> cases v2 <;> rfl

/-- The state is at a `BinOp o r1 r2 r3` that runs (both operands exist and fit `o`, `r3`
exists) and whose second operand's label `L2` does not flow to the first's `L1`: exactly where
the result labels `L1` (buggy) and `L1 ⊔ L2` (base) differ. -/
def binOpChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BinOp o r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm v1 L1), some (.Atm v2 L2) =>
      operandsFit o v1 v2 && (registerContent (st_regs st) r3).isSome && !flows L2 L1
    | _, _ => false
  | _ => false

/-- ¬r: some state of the input is at a changed `BinOp`. -/
def changed : Input → Bool
  | .Var _ st1 st2 => binOpChanges st1 || binOpChanges st2

theorem join_eq_left_iff (a b : Label) : join a b = a ↔ flows b a = true := by
  cases a <;> cases b <;> decide

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpBinOp_2.rules st = fstep IFC.Sf.rules st ↔ binOpChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none => simp [fstep, binOpChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case BinOp o r1 r2 r3 =>
      rw [fstep_binOp (run_tmr_binOp_Sb · · LPC) hi, fstep_binOp (run_tmr_binOp_Sf · · LPC) hi]
      simp only [binOpChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, hi,
        binOpRegs]
      rcases h1 : registerContent r r1 with _ | ⟨v1, L1⟩ <;>
        rcases h2 : registerContent r r2 with _ | ⟨v2, L2⟩ <;> simp only
      rw [← eval_binop_isSome]
      cases eval_binop o v1 v2 with
      | none => simp
      | some v =>
        cases h3 : registerContent r r3 with
        | none => simp [registerUpdate_none _ h3]
        | some b =>
          obtain ⟨rb, hb⟩ := registerUpdate_some (Atm v (buggyLabel L1 L2)) h3
          obtain ⟨rf, hf⟩ := registerUpdate_some (Atm v (join L1 L2)) h3
          simp only [hb, hf, Option.map_some, Option.some.injEq, St.injEq, true_and, and_true,
            Option.isSome_some, Bool.true_and, Bool.not_eq_false']
          constructor
          · intro e
            have hc := registerContent_update hb
            rw [e, registerContent_update hf, Option.some.injEq, Atom.Atm.injEq] at hc
            exact (join_eq_left_iff L1 L2).1 hc.2
          · intro hfl
            rw [(join_eq_left_iff L1 L2).2 hfl] at hf
            simp only [buggyLabel] at hb
            rw [hb] at hf
            exact Option.some.inj hf
    all_goals
      simp only [binOpChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, iff_true]
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

/-- The exact footprint: the outputs agree iff no state is at a changed `BinOp`. -/
theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, Bool.or_eq_false_iff, fstep_eq_iff]

theorem fs_footprint_same (x : Input) (_ : Valid x) (h : changed x = false) : Sb x = Sf x :=
  (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed (x : Input) (_ : Valid x) (h : ¬ changed x = false) : Sb x ≠ Sf x :=
  fun e => h ((Sb_eq_Sf_iff x).1 e)

/-- FS restricted to the footprint. -/
theorem fix_soundness_footprint :
    ∀ x, Valid x → member x = false → changed x = false → Sb x = Sf x :=
  fun x _ _ h => (Sb_eq_Sf_iff x).2 h

/-- b ⊆ ¬r: on a member, st1's `BinOp` runs and its high second operand's label does not flow to
its low first operand's. -/
theorem member_changed (x : Input) (h : member x = true) : changed x = true := by
  obtain ⟨lab, ⟨im1, μ1, σ1, rs1, pc1⟩, st2⟩ := x
  obtain ⟨im2, μ2, σ2, rs2, pc2⟩ := st2
  obtain ⟨_, o, r1, r2, r3, v1, l1, a, l2, b, l2', hi, h3, hr1, hr2, _, hl1, hl2, hod⟩ :=
    member_spec h
  obtain ⟨c, _, hc, _, _⟩ := eval_binop_differ hod
  have hfit : operandsFit o v1 a = true := by rw [← eval_binop_isSome, hc]; rfl
  have hfl : flows l2 l1 = false := by
    cases e : flows l2 l1
    · rfl
    · rw [Lib.flows_trans e hl1] at hl2; cases hl2
  simp [changed, binOpChanges, SState_instr_lookup, st_imem, st_pc, st_regs, hi, hr1, hr2, h3,
    hfit, hfl]

/-! ## Factoring: P reads the table only through S -/

theorem propSSNI_smart_eq_of_steps_eq {t t' : table} {lab : Label} {st1 st2 : SState}
    (h1 : fstep t st1 = fstep t' st1) (h2 : fstep t st2 = fstep t' st2) :
    propSSNI_smart t (.Var lab st1 st2) = propSSNI_smart t' (.Var lab st1 st2) := by
  simp only [propSSNI_smart, h1, h2]

theorem P_iff_Pf_of_Sb_eq_Sf (x : Input) (h : Sb x = Sf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart_eq_of_steps_eq h.1 h.2]

/-! ## Inside `changed ∖ member` -/

/-- Collateral change: `fsWitness` is valid, not a member, changed, and P holds there. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ changed fsWitness = true ∧
      propSSNI_smart IFC.Sb_OpBinOp_2.rules fsWitness = some true := by
  unfold Valid; decide

end IFC.Claims.OpBinOp_2
