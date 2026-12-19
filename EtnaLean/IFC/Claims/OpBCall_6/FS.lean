import EtnaLean.IFC.Claims.OpBCall_6.BS
/-!
# IFC/OpBCall_6: fix soundness, refuted, and its exact footprint

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): a `BCall` at the observable PC
`L` to a target labelled `H`, with the same two states, is outside b (the targets do not
differ), but the buggy step keeps the PC label `L` and the base step raises it to `H ⊔ L = H`.

The exact footprint is a pure input condition on each state (`bcallChanged`, no replay of the
machine): the state is at a `BCall r1 r2 _` whose `r1` holds `Atm (Vint _) Ll` and whose `r2`
holds `Atm (Vlab _) _` (the shapes for which the call steps, under both tables, the side
condition being `TRUE`), and `Ll ⋢ LPC`, so `Ll ⊔ LPC ≠ LPC`. Then `Sb x = Sf x ↔ unchanged x`
(`step_eq_iff_unchanged`), with no hypothesis. Both tables step on the same inputs, and the
results differ only in the new PC label.

Against b: `b ⊆ ¬ unchanged` (`member_changed`). `¬ unchanged ∖ b` is not empty; the witnesses
found there are collateral changes (`wCollateral`: observable PC, equal targets; `wHighPC`:
non-observable PC `M1` with target `H`; P holds on both).
-/

namespace IFC.Claims.OpBCall_6
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BCall r1 r2 _` with an integer target
`Atm (Vint _) Ll` in `r1` and a label value in `r2`, and `Ll` does not flow to its PC label
`LPC` (so the base PC label `Ll ⊔ LPC` is not the buggy `LPC`). -/
def bcallChanged (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BCall r1 r2 _) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vint _) Ll), some (Atm (Vlab _) _) => !flows Ll (pc_lab (st_pc st))
    | _, _ => false
  | _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bcallChanged st1 && !bcallChanged st2

theorem fstep_eq_iff_not_bcallChanged (st : SState) :
    fstep IFC.Sb_OpBCall_6.rules st = fstep IFC.Sf.rules st ↔ bcallChanged st = false := by
  obtain ⟨im, μ, σ, regs, ⟨j, LPC⟩⟩ := st
  by_cases hb : ∃ r1 r2 r3, nth_error_Z im j = some (BCall r1 r2 r3)
  · obtain ⟨r1, r2, r3, hi⟩ := hb
    simp only [fstep, bcallChanged, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs,
      pc_lab, hi, Option.bind_eq_bind, Option.bind_some, run_tmr_Sb_BCall, run_tmr_Sf_BCall]
    rcases registerContent regs r1 with _ | ⟨_ | addr | _, Ll⟩ <;>
      rcases registerContent regs r2 with _ | ⟨_ | _ | B, K⟩ <;> simp
    rw [eq_comm, join_eq_right_iff]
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
`BCall` with a non-observable target label `Ll` and an observable PC label `LPC`, so
`Ll ⋢ LPC`. -/
theorem member_changed (x : Input) (hm : member x = true) : unchanged x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨hlow, hm⟩ := hm
  obtain ⟨r1, r2, r3, _, a1, _, l1, _, B1, K1, _, _, hi1, _, hr1, _, hk1, _, _, hhigh⟩ :=
    highCallTargetsDiffer_true hm
  have hflow : flows l1 (pc_lab (st_pc st1)) = false := by
    cases h : flows l1 (pc_lab (st_pc st1))
    · rfl
    · simp only [is_low_SState, isLow] at hlow
      rw [flows_trans h hlow] at hhigh; exact hhigh
  have hch : bcallChanged st1 = true := by
    simp [bcallChanged, hi1, hr1, hk1, hflow]
  simp [unchanged, hch]

/-! ## Witnesses -/

/-- A `BCall 0 1 0` at PC label `pc`, register 0 holding the target `0 @ tgt`, register 1 the
label value `L @ L`; empty memory and stack. -/
def stCall (pc tgt : Label) : SState :=
  St [BCall 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) tgt, Atm (Vlab .L) .L] (PAtm 0 pc)

/-- The FS witness, and a collateral change in `¬ unchanged ∖ b`: a call at the observable PC
`L` to a target labelled `H`, the same in both states. The buggy step keeps the PC at `L`, the
base step raises it to `H`. Outside b (the targets are equal), and P holds. -/
def wCollateral : Input := .Var .L (stCall .L .H) (stCall .L .H)

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- A collateral change at a non-observable PC: observer `L`, PC `M1`, target label `H`. Outside
b (the PC is not observable); the buggy step keeps `M1`, the base one raises it to `H`; P holds. -/
def wHighPC : Input := .Var .L (stCall .M1 .H) (stCall .M1 .H)

theorem wHighPC_collateral :
    Valid wHighPC ∧ member wHighPC = false ∧ unchanged wHighPC = false ∧ P wHighPC := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBCall_6
