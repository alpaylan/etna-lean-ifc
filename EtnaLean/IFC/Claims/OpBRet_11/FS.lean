import EtnaLean.IFC.Claims.OpBRet_11.BS
/-!
# IFC/OpBRet_11: fix soundness, refuted, and its exact footprint

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): a `BRet` that returns to a
non-observable address from a state paired with itself is outside b (nothing differs), but the
buggy step returns at PC label `bot` and the base step at the return address's label.

The exact footprint is a pure input condition on each state (`bretChanged`, no replay of the
machine): the state is at a `BRet` with a top frame `SF (PAtm _ LPC') saved r B`, the result
register `r` holds `Atm _ R` in the current registers and exists in `saved`, the side condition
`R ⊔ LPC ⊑ B ⊔ LPC'` holds, and `LPC' ≠ bot`. Then `Sb x = Sf x ↔ unchanged x`
(`step_eq_iff_unchanged`), with no hypothesis. Both tables step on the same inputs, so the change
is always "same step, different PC label".

Against b: `b ⊆ ¬ unchanged` (`member_changed`, no hypothesis). `¬ unchanged ∖ b` is not empty,
and contains both collateral change (`wCollateral`: P holds) and predicate incompleteness
(`wIncomplete`: a valid input outside b where P fails because only the result registers differ).
-/

namespace IFC.Claims.OpBRet_11
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BRet` that steps (the top frame
`SF (PAtm _ LPC') saved r B` names a result register `r` that holds `Atm _ R` in the current
registers and exists in `saved`, and `R ⊔ LPC ⊑ B ⊔ LPC'`), and the return label `LPC'` is not
`bot`. -/
def bretChanged (st : SState) : Bool :=
  match SState_instr_lookup st, unStack (st_stack st) with
  | some .BRet, SF (PAtm _ LPC') saved r B :: _ =>
    match registerContent (st_regs st) r with
    | some (Atm _ R) =>
      flows (join R (pc_lab (st_pc st))) (join B LPC') && (registerContent saved r).isSome &&
        LPC' != bot
    | none => false
  | _, _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bretChanged st1 && !bretChanged st2

theorem fstep_eq_iff_not_bretChanged (st : SState) :
    fstep IFC.Sb_OpBRet_11.rules st = fstep IFC.Sf.rules st ↔ bretChanged st = false := by
  obtain ⟨im, μ, ⟨s⟩, regs, ⟨j, LPC⟩⟩ := st
  by_cases hb : nth_error_Z im j = some BRet
  · cases s with
    | nil =>
      simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hb, bretChanged, st_stack,
        unStack]
    | cons sf s =>
      obtain ⟨⟨jp, LPC'⟩, saved, rr, B⟩ := sf
      simp only [bretChanged, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_stack, st_regs,
        unStack, pc_lab, hb]
      cases hc : registerContent regs rr with
      | none => simp [fstep_BRet _ hb, hc]
      | some a =>
        obtain ⟨a, R⟩ := a
        rw [fstep_Sb_BRet hb hc, fstep_Sf_BRet hb hc, ← registerUpdate_isSome saved rr (Atm a B)]
        by_cases hf : flows (join R LPC) (join B LPC') = true
        · cases hu : registerUpdate saved rr (Atm a B) with
          | none => simp [hf]
          | some r' =>
            simp only [hf, ite_true, Option.map_some, Option.some.injEq, SState.St.injEq,
              Ptr_atom.PAtm.injEq, Option.isSome_some, Bool.true_and, true_and, bne_eq_false_iff_eq]
            exact eq_comm
        · simp [hf]
  · have hne : SState_instr_lookup (St im μ (.ST s) regs (PAtm j LPC)) ≠ some BRet := by
      simpa [SState_instr_lookup, instr_lookup, st_imem, st_pc] using hb
    simp only [fstep_eq_of_not_BRet hne, true_iff]
    unfold bretChanged
    split
    · rename_i h _; exact absurd h hne
    · rfl

/-- **Exact footprint** (a pure input condition, for every input): the outputs agree exactly
when neither state's step is changed. -/
theorem step_eq_iff_unchanged (x : Input) : Sb x = Sf x ↔ unchanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, unchanged, Prod.mk.injEq, fstep_eq_iff_not_bretChanged, Bool.and_eq_true,
    Bool.not_eq_true']

theorem fs_footprint_eq (x : Input) (_ : Valid x) (h : unchanged x = true) : Sb x = Sf x :=
  (step_eq_iff_unchanged x).2 h

theorem fs_footprint_ne (x : Input) (_ : Valid x) (h : ¬ unchanged x = true) : Sb x ≠ Sf x :=
  fun he => h ((step_eq_iff_unchanged x).1 he)

/-! ## The footprint against b -/

/-- b is inside the footprint's complement (no hypothesis): the first state can return, to an
address whose label is not observable, so not `bot`. -/
theorem member_changed (x : Input) (hm : member x = true) : unchanged x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨ha1, -⟩, hc1⟩, -⟩, hh⟩, -⟩ := hm
  obtain ⟨im, μ, ⟨s⟩, regs, ⟨j, LPC⟩⟩ := st1
  obtain _ | ⟨⟨⟨jp, LPC'⟩, saved, rr, B⟩, below⟩ := s
  · simp [highReturn, topFrame, st_stack, unStack] at hh
  have hi := atBRet_true ha1
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  simp only [highReturn, topFrame, st_stack, unStack, List.head?_cons, pc_lab] at hh
  have hne : LPC' ≠ bot := by
    rintro rfl
    simp [flows_bot] at hh
  simp only [canReturn, topFrame, st_stack, st_regs, st_pc, unStack, List.head?_cons,
    pc_lab] at hc1
  split at hc1
  · rename_i a _ hr hs
    obtain ⟨v, R⟩ := a
    have hch : bretChanged (St im μ (.ST (SF (PAtm jp LPC') saved rr B :: below)) regs
        (PAtm j LPC)) = true := by
      simp only [atom_lab] at hc1
      simp [bretChanged, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_stack, st_regs,
        unStack, pc_lab, hi, hr, hs, hc1, hne]
    simp [unchanged, hch]
  · cases hc1

/-! ## P reads the table only through S -/

theorem propSSNI_smart_eq_of_steps_eq {t1 t2 : table} {lab : Label} {st1 st2 : SState}
    (h1 : fstep t1 st1 = fstep t2 st1) (h2 : fstep t1 st2 = fstep t2 st2) :
    propSSNI_smart t1 (.Var lab st1 st2) = propSSNI_smart t2 (.Var lab st1 st2) := by
  simp only [propSSNI_smart, h1, h2]

/-- **Factoring**: where the outputs agree, P and Pf agree. -/
theorem P_iff_Pf_of_Sb_eq_Sf (x : Input) (h : Sb x = Sf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart_eq_of_steps_eq h.1 h.2]

/-! ## Witnesses -/

/-- A `BRet` at the observable PC `0 @ L`, returning to `0 @ M1` with result register `0`
(result label `L`, saved registers `[0 @ L]`), current registers `[0 @ L]`. -/
def stHighReturn : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .M1) [Atm (Vint 0) .L] 0 .L])
    [Atm (Vint 0) .L] (PAtm 0 .L)

/-- The FS witness, and the collateral change in `¬ unchanged ∖ b`: the state against itself at
observer `L`. Outside b (the frames do not differ); the buggy step returns to `0 @ L`, the base
step to `0 @ M1`; P holds (both results are the same state). -/
def wCollateral : Input := .Var .L stHighReturn stHighReturn

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- A `BRet` at the non-observable PC `0 @ H` returning to `0 @ H` with result register `0`
(result label `L`, saved registers `[0 @ L]`); the current register `0` holds `Vint n @ L`. -/
def stReturnValue (n : Int) : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .H) [Atm (Vint 0) .L] 0 .L])
    [Atm (Vint n) .L] (PAtm 0 .H)

/-- Predicate incompleteness in `¬ unchanged ∖ b` (OUTCOME.md's gap (1)): at observer `L`, two
states that differ only in the returned register (indistinguishable at the high PC). The frames
agree everywhere, so b is false; the buggy returns land at `0 @ L` with the result registers
`0 @ L` and `1 @ L`, so the results are distinguishable and P fails. -/
def wIncomplete : Input := .Var .L (stReturnValue 0) (stReturnValue 1)

theorem wIncomplete_incomplete :
    Valid wIncomplete ∧ member wIncomplete = false ∧ unchanged wIncomplete = false ∧
      ¬ P wIncomplete := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBRet_11
