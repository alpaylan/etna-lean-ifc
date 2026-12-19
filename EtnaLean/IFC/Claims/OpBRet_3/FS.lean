import EtnaLean.IFC.Claims.OpBRet_3.BS
/-!
# IFC/OpBRet_3: fix soundness, refuted, and its exact footprint

`Sb x` / `Sf x`: one step of both states under the buggy / base table (what `propSSNI_smart`
reads).

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): a `BRet` at a non-observable PC
returning an observable register to an observable frame, with equal values in the two states, is
outside b, but the base table refuses it (`L ⊔ H ⋢ L ⊔ L`) and the buggy one does not (`L ⊑ L`).

The exact footprint is a pure input condition on each state (`bretChanged`, no replay of the
machine): the state is at a `BRet` with a top frame, the result register exists in the current
and in the saved registers, and the two side conditions disagree,
`(R ⊑ LPC') ≠ (R ⊔ LPC ⊑ B ⊔ LPC')`. Then `Sb x = Sf x ↔ unchanged x`
(`step_eq_iff_unchanged`), with no hypothesis.

Against b: on valid inputs `b ⊆ ¬ unchanged` (`member_changed`). `¬ unchanged ∖ b` is not
empty, and contains both collateral changes (`wCollateral`: the buggy step succeeds where the base
one is stuck, and P holds; `wBaseOnly`: the base step succeeds where the buggy one is stuck, a
discard) and predicate incompleteness (`wIncomplete`: a valid input outside b where P fails,
through `well_formed` rather than `indist`).
-/

namespace IFC.Claims.OpBRet_3
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBRet_3.rules st1, fstep IFC.Sb_OpBRet_3.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BRet` whose top frame
`SF (PAtm _ LPC') saved r1 B` names a result register `r1` that holds `Atm _ R` in the current
registers and exists in `saved`, and the buggy side condition `R ⊑ LPC'` and the base one
`R ⊔ LPC ⊑ B ⊔ LPC'` disagree. -/
def bretChanged (st : SState) : Bool :=
  match SState_instr_lookup st, unStack (st_stack st) with
  | some .BRet, SF (PAtm _ LPC') saved r1 B :: _ =>
    match registerContent (st_regs st) r1 with
    | some (Atm _ R) =>
      (flows R LPC' != flows (join R (pc_lab (st_pc st))) (join B LPC')) &&
        (registerContent saved r1).isSome
    | none => false
  | _, _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bretChanged st1 && !bretChanged st2

theorem fstep_eq_iff_not_bretChanged (st : SState) :
    fstep IFC.Sb_OpBRet_3.rules st = fstep IFC.Sf.rules st ↔ bretChanged st = false := by
  obtain ⟨im, μ, ⟨s⟩, regs, ⟨j, LPC⟩⟩ := st
  by_cases hb : nth_error_Z im j = some BRet
  · cases s with
    | nil =>
      simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hb, bretChanged, st_stack,
        unStack]
    | cons sf s =>
      obtain ⟨⟨jp, LPC'⟩, saved, rr, B⟩ := sf
      rw [fstep_BRet _ hb, fstep_BRet _ hb]
      simp only [bretChanged, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_stack, st_regs,
        unStack, pc_lab, hb]
      cases registerContent regs rr with
      | none => simp
      | some a =>
        obtain ⟨a, R⟩ := a
        simp only [run_tmr_Sb_BRet, run_tmr_Sf_BRet]
        rw [← registerUpdate_isSome saved rr (Atm a B)]
        cases flows R LPC' <;> cases flows (join R LPC) (join B LPC') <;> simp <;>
          cases registerUpdate saved rr (Atm a B) <;> simp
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

/-- b is inside the footprint's complement (this does not even need `Valid`): the first state's
step changes, because the buggy side condition holds (`R ⊑ LPC'`) and the base one fails (it
would give `LPC ⊑ B ⊔ LPC' ⊑ lab`, but the PC is not observable). -/
theorem member_changed (x : Input) (_ : Valid x) (hm : member x = true) :
    unchanged x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨jp, LPC', saved1, saved2, rr, B, rest1, rest2, v1, R1, v2, R2, hs1, -, hi1, -,
    hhigh, hLPC', hB, hsv1, -, hc1, -, hf1, -, -⟩ := member_true hm
  have hbase : flows (join R1 (pc_lab (st_pc st1))) (join B LPC') = false := by
    cases h : flows (join R1 (pc_lab (st_pc st1))) (join B LPC')
    · rfl
    · have := flows_trans (flows_of_join_right h) (flows_join_of hB hLPC')
      rw [hhigh] at this
      cases this
  have hch : bretChanged st1 = true := by
    simp [bretChanged, hi1, hs1, hc1, hf1, hbase, hsv1]
  simp [unchanged, hch]

/-! ## Witnesses -/

/-- A `BRet` at the non-observable PC `H`, returning to an observable frame with result label
`L`, a register holding `0` at `L` (the same in both states). -/
def stHighPCEqual : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .L])
    [Atm (Vint 0) .L] (PAtm 0 .H)

/-- The FS witness, and the collateral change in `¬ unchanged ∖ b`: outside b (the values are
equal), the buggy step returns the register at `L`, the base step is stuck (`L ⊔ H ⋢ L`), and P
holds. -/
def wCollateral : Input := .Var .L stHighPCEqual stHighPCEqual

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- The same `BRet`, the register holding a pointer to a frame stamped `H` at label `L`. -/
def stHighPCPointer : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .L])
    [Atm (Vptr (Ptr (0, .H) 0)) .L] (PAtm 0 .H)

/-- Predicate incompleteness in `¬ unchanged ∖ b`: outside b, yet P fails. The buggy step returns
the pointer at `L` to an observable PC, so at `L` it reaches a frame stamped `H` and the result
is not well formed (before the step the registers are not a root at `L`, the PC being `H`). -/
def wIncomplete : Input := .Var .L stHighPCPointer stHighPCPointer

theorem wIncomplete_incomplete :
    Valid wIncomplete ∧ member wIncomplete = false ∧ unchanged wIncomplete = false ∧
      ¬ P wIncomplete := by
  unfold Valid P Etna.Holds; decide

/-- A `BRet` at the observable PC `L` to an observable return address, result label `M1`, a
register at `M1`: the base side condition holds (`M1 ⊔ L ⊑ M1 ⊔ L`), the buggy one fails
(`M1 ⋢ L`). -/
def stRaisedResult : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .M1])
    [Atm (Vint 0) .M1] (PAtm 0 .L)

/-- The change in the other direction, also collateral: the buggy step is stuck where the base
one is not, so P is a discard. -/
def wBaseOnly : Input := .Var .L stRaisedResult stRaisedResult

theorem wBaseOnly_collateral :
    Valid wBaseOnly ∧ member wBaseOnly = false ∧ unchanged wBaseOnly = false ∧
      (Sb wBaseOnly).1 = none ∧ (Sf wBaseOnly).1 ≠ none ∧ P wBaseOnly := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBRet_3
