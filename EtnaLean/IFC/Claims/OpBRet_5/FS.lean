import EtnaLean.IFC.Claims.OpBRet_5.BS
/-!
# IFC/OpBRet_5: fix soundness, refuted, and its exact footprint

`Sb x` / `Sf x`: one step of both states under the buggy / base table (what `propSSNI_smart`
reads).

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): a `BRet` at an observable PC
returning a secret register whose two values are equal is outside b, but the base table refuses
it (`H ⊔ L ⋢ L ⊔ L`) and the buggy one (`L ⊑ L`) does not.

The exact footprint is a pure input condition on each state (`bretChanged`, no replay of the
machine): the state is at a `BRet` with a top frame, the result register exists in the current
and in the saved registers, and the two side conditions disagree,
`(LPC ⊑ B) ≠ (R ⊔ LPC ⊑ B ⊔ LPC')`. Then `Sb x = Sf x ↔ unchanged x`
(`step_eq_iff_unchanged`), with no hypothesis.

Against b: `b ⊆ ¬ unchanged` on every input (`member_changed`). `¬ unchanged ∖ b` is not empty:
it contains collateral changes in both directions (`wCollateral`: the buggy step succeeds where
the base one is stuck, and P holds; `wBaseOnly`: the base step succeeds where the buggy one is
stuck, a discard).
-/

namespace IFC.Claims.OpBRet_5
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBRet_5.rules st1, fstep IFC.Sb_OpBRet_5.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BRet` whose top frame
`SF (PAtm _ LPC') saved r1 B` names a result register `r1` that holds `Atm _ R` in the current
registers and exists in `saved`, and the buggy side condition `LPC ⊑ B` and the base one
`R ⊔ LPC ⊑ B ⊔ LPC'` disagree. -/
def bretChanged (st : SState) : Bool :=
  match SState_instr_lookup st, unStack (st_stack st) with
  | some .BRet, SF (PAtm _ LPC') saved r1 B :: _ =>
    match registerContent (st_regs st) r1 with
    | some (Atm _ R) =>
      (flows (pc_lab (st_pc st)) B != flows (join R (pc_lab (st_pc st))) (join B LPC')) &&
        (registerContent saved r1).isSome
    | none => false
  | _, _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bretChanged st1 && !bretChanged st2

theorem fstep_eq_iff_not_bretChanged (st : SState) :
    fstep IFC.Sb_OpBRet_5.rules st = fstep IFC.Sf.rules st ↔ bretChanged st = false := by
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
        cases flows LPC B <;> cases flows (join R LPC) (join B LPC') <;> simp <;>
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

/-- An enabled `BRet` (buggy condition `LPC ⊑ B`) whose returned register's label `R` is not
below `B ⊔ LPC'` (`returnedAboveFrame`) fails the base condition: its step is changed. -/
theorem changed_of_returnedAboveFrame {st : SState} (he : bretEnabled st = true)
    (ha : returnedAboveFrame st = true) : bretChanged st = true := by
  obtain ⟨jp, LPC', saved, r, B, v, R, hf, hc, hpc, hsv⟩ := bretEnabled_true he
  have hR : flows R (join B LPC') = false := by
    simpa [returnedAboveFrame, returnedAtom, hf, hc, atom_lab] using ha
  have hbase : flows (join R (pc_lab (st_pc st))) (join B LPC') = false := by
    rw [flows_join, hR, Bool.false_and]
  obtain ⟨hi, rest, hs⟩ := bretFrame_some hf
  obtain ⟨im, μ, ⟨s⟩, regs, pc⟩ := st
  simp only [st_stack, st_regs, st_pc, unStack] at hs hc hpc hbase hi
  subst hs
  simp [bretChanged, hi, st_stack, st_regs, st_pc, unStack, hc, hpc, hbase, hsv]

/-- b is inside the footprint's complement, on every input (Valid is not needed): every
disjunct of b has some compared state at an enabled `BRet` with `returnedAboveFrame`. -/
theorem member_changed (x : Input) (hm : member x = true) : unchanged x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  unfold member at hm
  simp only [Bool.and_eq_true] at hm
  obtain ⟨he1, hm⟩ := hm
  have key : bretChanged st1 = true ∨ bretChanged st2 = true := by
    split at hm
    · simp only [exposesUnstamped, Bool.and_eq_true, Bool.or_eq_true] at hm
      obtain ⟨he2, (⟨⟨ha, -⟩, -⟩ | ⟨ha, -⟩) | ⟨ha, -⟩⟩ := hm
      · exact Or.inl (changed_of_returnedAboveFrame he1 ha)
      · exact Or.inl (changed_of_returnedAboveFrame he1 ha)
      · exact Or.inr (changed_of_returnedAboveFrame he2 ha)
    · split at hm
      · simp only [exposesUnstamped, Bool.and_eq_true, Bool.or_eq_true] at hm
        obtain ⟨⟨he2, -⟩, ⟨ha, -⟩ | ⟨ha, -⟩⟩ := hm
        · exact Or.inl (changed_of_returnedAboveFrame he1 ha)
        · exact Or.inr (changed_of_returnedAboveFrame he2 ha)
      · simp only [exposesUnstamped, Bool.and_eq_true] at hm
        exact Or.inl (changed_of_returnedAboveFrame he1 hm.1)
  rcases key with h | h <;> simp [unchanged, h]

/-! ## Witnesses -/

/-- A `BRet` at an observable PC, returning to an observable frame with result label `L`, a
register holding `0` at `H` (the same in both states). -/
def stSecretEqual : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .L])
    [Atm (Vint 0) .H] (PAtm 0 .L)

/-- The FS witness, and a collateral change in `¬ unchanged ∖ b`: outside b, the buggy step
returns the register at `L` (`L ⊑ L`), the base step is stuck (`H ⊔ L ⋢ L ⊔ L`), and P holds
(the two values are equal). -/
def wCollateral : Input := .Var .L stSecretEqual stSecretEqual

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- A `BRet` at the non-observable PC `M1`, returning to an observable frame with result label `L`,
a register at `L`: the base side condition holds (`L ⊔ M1 ⊑ L ⊔ M1`), the buggy one fails
(`M1 ⋢ L`). -/
def stPCAboveResult : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .M1) [Atm (Vint 0) .L] 0 .L])
    [Atm (Vint 0) .L] (PAtm 0 .M1)

/-- The change in the other direction, also collateral: the buggy step is stuck where the base
one is not, so P is a discard. -/
def wBaseOnly : Input := .Var .L stPCAboveResult stPCAboveResult

theorem wBaseOnly_collateral :
    Valid wBaseOnly ∧ member wBaseOnly = false ∧ unchanged wBaseOnly = false ∧
      (Sb wBaseOnly).1 = none ∧ (Sf wBaseOnly).1 ≠ none ∧ P wBaseOnly := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBRet_5
