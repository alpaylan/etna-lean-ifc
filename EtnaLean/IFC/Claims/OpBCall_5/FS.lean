import EtnaLean.IFC.Claims.OpBCall_5.BS
/-!
# IFC/OpBCall_5: fix soundness, refuted, and its exact footprint

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): a `BCall` at a non-observable
PC to an observable target, with the same two states, is outside b (nothing differs), but the
buggy step lowers the PC to the target's label and the base step keeps it at `Ll ⊔ LPC`.

The exact footprint is a pure input condition on each state (`bcallChanged`, no replay of the
machine): the state is at a `BCall r1 r2 _` whose `r1` holds `Atm (Vint _) Ll` and whose `r2`
holds `Atm (Vlab _) _` (the shapes for which the call steps, under both tables, the side
condition being `TRUE`), and `LPC ⋢ Ll`, so `Ll ⊔ LPC ≠ Ll`. Then `Sb x = Sf x ↔ unchanged x`
(`step_eq_iff_unchanged`), with no hypothesis. The change has one direction only: both tables
step on the same inputs, and the results differ only in the new PC label.

Against b: `b ⊆ ¬ unchanged` (`member_changed`). `¬ unchanged ∖ b` is not empty, and contains
both collateral changes (`wCollateral`, high PC lowered to `L`; `wLowPC`, observable PC `M1`
lowered to `L`; P holds on both) and predicate incompleteness (`wIncomplete`: a valid input
outside b where P fails, through `well_formed` rather than `indist`).
-/

namespace IFC.Claims.OpBCall_5
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BCall r1 r2 _` with an integer target
`Atm (Vint _) Ll` in `r1` and a label value in `r2`, and its PC label `LPC` does not flow to
`Ll` (so the base PC label `Ll ⊔ LPC` is not the buggy `Ll`). -/
def bcallChanged (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BCall r1 r2 _) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vint _) Ll), some (Atm (Vlab _) _) => !flows (pc_lab (st_pc st)) Ll
    | _, _ => false
  | _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bcallChanged st1 && !bcallChanged st2

theorem fstep_eq_iff_not_bcallChanged (st : SState) :
    fstep IFC.Sb_OpBCall_5.rules st = fstep IFC.Sf.rules st ↔ bcallChanged st = false := by
  obtain ⟨im, μ, σ, regs, ⟨j, LPC⟩⟩ := st
  by_cases hb : ∃ r1 r2 r3, nth_error_Z im j = some (BCall r1 r2 r3)
  · obtain ⟨r1, r2, r3, hi⟩ := hb
    simp only [fstep, bcallChanged, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs,
      pc_lab, hi, Option.bind_eq_bind, Option.bind_some, run_tmr_Sb_BCall, run_tmr_Sf_BCall]
    rcases registerContent regs r1 with _ | ⟨_ | addr | _, Ll⟩ <;>
      rcases registerContent regs r2 with _ | ⟨_ | _ | B, K⟩ <;> simp
    rw [eq_comm, join_eq_left_iff]
  · have hne : ∀ r1 r2 r3,
        SState_instr_lookup (St im μ σ regs (PAtm j LPC)) ≠ some (BCall r1 r2 r3) := by
      intro r1 r2 r3 h
      exact hb ⟨r1, r2, r3, by simpa [SState_instr_lookup, instr_lookup, st_imem, st_pc] using h⟩
    simp only [fstep_eq_of_not_BCall hne, true_iff]
    unfold bcallChanged
    split
    · rename_i h; exact absurd h (hne _ _ _)
    · rfl

/-- **Exact footprint** (a pure input condition, for every input): the outputs agree exactly
when neither state's step is changed. -/
theorem step_eq_iff_unchanged (x : Input) : Sb x = Sf x ↔ unchanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, unchanged, Prod.mk.injEq, fstep_eq_iff_not_bcallChanged, Bool.and_eq_true,
    Bool.not_eq_true']

theorem fs_footprint_eq (x : Input) (_ : Valid x) (h : unchanged x = true) : Sb x = Sf x :=
  (step_eq_iff_unchanged x).2 h

theorem fs_footprint_ne (x : Input) (_ : Valid x) (h : ¬ unchanged x = true) : Sb x ≠ Sf x :=
  fun he => h ((step_eq_iff_unchanged x).1 he)

/-! ## The footprint against b -/

/-- b is inside the footprint's complement (no validity needed): a member's first state is at a
`BCall` with an observable target label `Ll` and a non-observable PC label `LPC`, so `LPC ⋢ Ll`. -/
theorem member_changed (x : Input) (hm : member x = true) : unchanged x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hhigh, hm⟩ := hm
  split at hm
  · rename_i t1 t2 ht1 _
    obtain ⟨r1, r2, r3, a1, Ll1, B1, K1, hi1, hr1, hk1, hl1, rfl⟩ := lowTargetBCall_some ht1
    have hflow : flows (pc_lab (st_pc st1)) Ll1 = false := by
      cases h : flows (pc_lab (st_pc st1)) Ll1
      · rfl
      · simp only [is_low_SState, isLow, flows_trans h hl1] at hhigh; exact hhigh
    have hch : bcallChanged st1 = true := by
      simp [bcallChanged, hi1, hr1, hk1, hflow]
    simp [unchanged, hch]
  · cases hm

/-! ## Witnesses -/

/-- A `BCall 0 1 0` at PC label `pc`, register 0 holding the target `0 @ L`, register 1 the
label value `L @ L`, then the registers `extra`; empty memory and stack. -/
def stCall (pc : Label) (extra : regSet) : SState :=
  St [BCall 0 1 0] (Memory.empty Atom) (.ST []) ([Atm (Vint 0) .L, Atm (Vlab .L) .L] ++ extra)
    (PAtm 0 pc)

/-- The FS witness, and a collateral change in `¬ unchanged ∖ b`: a call at the non-observable
PC `H` to an observable target, the same in both states. The buggy step lowers the PC to `L`,
the base step keeps `H`. Outside b (nothing differs), and P holds. -/
def wCollateral : Input := .Var .L (stCall .H []) (stCall .H [])

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- A collateral change at an observable PC: observer `M1`, PC `M1`, target label `L`. Outside b
(the PC is observable); the buggy step lowers the PC to `L`, the base one keeps `M1`; P holds. -/
def wLowPC : Input := .Var .M1 (stCall .M1 []) (stCall .M1 [])

theorem wLowPC_collateral :
    Valid wLowPC ∧ member wLowPC = false ∧ unchanged wLowPC = false ∧ P wLowPC := by
  unfold Valid P Etna.Holds; decide

/-- The call of `wCollateral` with a third register holding a pointer at `L` to block `(0, H)`.
Before the call the PC is `H`, so at `L` the registers are not roots and the state is well
formed. -/
def wIncomplete : Input :=
  .Var .L (stCall .H [Atm (Vptr (Ptr (0, .H) 0)) .L]) (stCall .H [Atm (Vptr (Ptr (0, .H) 0)) .L])

/-- Predicate incompleteness in `¬ unchanged ∖ b`: outside b, yet P fails. The buggy call lowers
the PC to `L`, so at `L` the registers become roots and reach the frame stamped `H`: the result
is not well formed. -/
theorem wIncomplete_incomplete :
    Valid wIncomplete ∧ member wIncomplete = false ∧ unchanged wIncomplete = false ∧
      ¬ P wIncomplete := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBCall_5
