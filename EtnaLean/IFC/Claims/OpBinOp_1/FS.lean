import EtnaLean.IFC.Claims.OpBinOp_1.BS
/-!
# IFC/OpBinOp_1: the footprint of the fix

The two tables' steps differ exactly on a `BinOp` that runs (operands of the right types,
destination register present) and whose operand labels join to something other than `L`: the
buggy result is labelled `L`, the base result `L1 ⊔ L2` (`fstep_eq_iff`). `binOpChanges` is that
condition, a pure input condition on the instruction at the PC and the registers it reads.
-/

namespace IFC.Claims.OpBinOp_1
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-- The state is at a `BinOp o r1 r2 r3` that runs (`eval_binop` is defined on the operands and
`r3` exists) and whose operand labels join to a label other than `L`. -/
def binOpChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BinOp o r1 r2 r3) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm v1 L1), some (Atm v2 L2) =>
      (eval_binop o v1 v2).isSome && (registerContent (st_regs st) r3).isSome &&
        join L1 L2 != bot
    | _, _ => false
  | _ => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `BinOp` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => binOpChanges st1 || binOpChanges st2

/-- Writing `a` or `b` to register `i` gives the same result iff `i` is absent or `a = b`. -/
theorem registerUpdate_eq_iff (r : regSet) (i : regId) (a b : Atom) :
    registerUpdate r i a = registerUpdate r i b ↔
      ((registerContent r i).isSome && a != b) = false := by
  simp only [registerUpdate, registerContent, Lib.update_list_Z_eq, Lib.nth_error_Z_eq]
  by_cases hc : 0 ≤ i ∧ i.toNat < r.length
  · have hlt := hc.2
    simp only [hc, and_self, ite_true, Option.some.injEq, List.getElem?_eq_getElem hlt,
      Option.isSome_some, Bool.true_and, bne_eq_false_iff_eq]
    constructor
    · intro h
      have := congrArg (fun l => l[i.toNat]?) h
      simpa [List.getElem?_set, hlt] using this
    · intro h; rw [h]
  · simp only [hc, ite_false, true_iff]
    by_cases h0 : 0 ≤ i
    · have : ¬ i.toNat < r.length := fun h => hc ⟨h0, h⟩
      simp [h0, List.getElem?_eq_none (Nat.le_of_not_lt this)]
    · simp [h0]

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpBinOp_1.rules st = fstep IFC.Sf.rules st ↔ binOpChanges st = false := by
  by_cases hb : ∃ o r1 r2 r3, SState_instr_lookup st = some (BinOp o r1 r2 r3)
  · obtain ⟨o, r1, r2, r3, hi⟩ := hb
    obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
    simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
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
        cases he : eval_binop o v1 v2 with
        | none => simp [he]
        | some v =>
          have hf : ∀ a b : Option regSet, (a.map fun r' => St im μ σ r' (PAtm (j + 1) LPC)) =
              (b.map fun r' => St im μ σ r' (PAtm (j + 1) LPC)) ↔ a = b := by
            intro a b; cases a <;> cases b <;> simp
          have hl : (Atm v (bugLab L1 L2) != Atm v (join L1 L2)) = (join L1 L2 != bot) := by
            rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, Atom.Atm.injEq, bugLab]
            exact ⟨fun h e => h ⟨rfl, e.symm⟩, fun h e => h e.2.symm⟩
          simp only [he, Option.isSome_some, Bool.true_and]
          rw [hf, registerUpdate_eq_iff, hl]
  · have hb' : ∀ o r1 r2 r3, SState_instr_lookup st ≠ some (BinOp o r1 r2 r3) :=
      fun o r1 r2 r3 h => hb ⟨o, r1, r2, r3, h⟩
    rw [fstep_eq_of_not_binOp hb', iff_true_left rfl]
    unfold binOpChanges
    split
    · rename_i o r1 r2 r3 h; exact absurd h (hb' o r1 r2 r3)
    · rfl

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

/-- A hidden operand label makes the joined label differ from `L`. -/
theorem join_ne_bot_of_hidden {L1 L2 lab : Label} (h : (isHigh L1 lab || isHigh L2 lab) = true) :
    (join L1 L2 != bot) = true := by
  revert h; cases L1 <;> cases L2 <;> cases lab <;> decide

/-- b ⊆ ¬r: every member is at a changed step (already in its first state). -/
theorem member_stepChanged (x : Input) (h : member x = true) : stepChanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨o, r1, r2, r3, hi, _, hex, hh, hsep⟩ := member_spec h
  have hs : (r1 == r2) = true → regValue st1 r1 = regValue st1 r2 ∧
      regValue st2 r1 = regValue st2 r2 := by
    intro h; rw [beq_iff_eq.1 h]; exact ⟨rfl, rfl⟩
  obtain ⟨v, _, w, _, res, _, hv, _, hw, _, he, _, _⟩ := operandsSeparate_results hsep hs
  obtain ⟨L1, c1⟩ := registerContent_of_regValue hv
  obtain ⟨L2, c2⟩ := registerContent_of_regValue hw
  simp only [regHidden, c1, c2, atom_lab] at hh
  simp only [regExists] at hex
  simp [stepChanged, binOpChanges, hi, c1, c2, he, hex, join_ne_bot_of_hidden hh]

end IFC.Claims.OpBinOp_1
