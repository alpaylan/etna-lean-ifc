import EtnaLean.IFC.Claims.OpBCall_2.BS
/-!
# IFC/OpBCall_2: fix soundness, refuted, and its exact footprint

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): a `BCall` at the
non-observable PC `H` whose label argument has the label `M1`, not observable at `L`, is outside
b, but the buggy step pushes a frame with return label `M1` and the base step one with `M1 ⊔ H = H`.

The exact footprint is a pure input condition on each state (`bcallChanged`, no replay of the
machine): the state is at a `BCall r1 r2 _` whose `r1` holds `Atm (Vint _) _` and whose `r2`
holds `Atm (Vlab _) K` (the shapes for which the call steps, under both tables, the side
condition being `TRUE`), and `LPC ⋢ K`, so `K ⊔ LPC ≠ K`. Then `Sb x = Sf x ↔ unchanged x`
(`step_eq_iff_unchanged`), with no hypothesis. Both tables step on the same inputs, and the
results differ only in the pushed frame's return label.

Against b: `b ⊆ ¬ unchanged` (`member_changed`). `¬ unchanged ∖ b` is not empty, and contains
both collateral changes (`wCollateral`, high PC; `wLowPC`, observable PC; P holds on both) and
predicate incompleteness (`wIncomplete`, high PC, and `wIncompleteLow`, observable PC: valid
inputs outside b where P fails through `well_formed` of the result rather than `indist`).
-/

namespace IFC.Claims.OpBCall_2
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BCall r1 r2 _` with an integer target
in `r1` and a label value `Atm (Vlab _) K` in `r2`, and its PC label `LPC` does not flow to `K`
(so the base return label `K ⊔ LPC` is not the buggy `K`). -/
def bcallChanged (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BCall r1 r2 _) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vint _) _), some (Atm (Vlab _) K) => !flows (pc_lab (st_pc st)) K
    | _, _ => false
  | _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bcallChanged st1 && !bcallChanged st2

theorem fstep_eq_iff_not_bcallChanged (st : SState) :
    fstep IFC.Sb_OpBCall_2.rules st = fstep IFC.Sf.rules st ↔ bcallChanged st = false := by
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
`BCall` with an observable argument label `K` and a non-observable PC label `LPC`, so `LPC ⋢ K`. -/
theorem member_changed (x : Input) (hm : member x = true) : unchanged x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member, highPcCallWithLowArgLabel, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hhigh, hm⟩ := hm
  split at hm
  · rename_i K hK1
    obtain ⟨r1, r2, r3, addr, Ll, B, hi, hr1, hr2⟩ := bcallArgLabel_some hK1
    have hflow : flows (pc_lab (st_pc st1)) K = false := by
      cases h : flows (pc_lab (st_pc st1)) K
      · rfl
      · simp only [is_low_SState, isLow, flows_trans h hm] at hhigh; exact hhigh
    have hch : bcallChanged st1 = true := by
      simp [bcallChanged, hi, hr1, hr2, hflow]
    simp [unchanged, hch]
  · cases hm

/-! ## Witnesses -/

/-- A `BCall 0 1 0` at PC label `pc` with memory `μ`, register 0 holding the target `0 @ L`,
register 1 the label value `L @ K`, then the registers `extra`; empty stack. -/
def stCall (μ : memory) (pc K : Label) (extra : regSet) : SState :=
  St [BCall 0 1 0] μ (.ST []) ([Atm (Vint 0) .L, Atm (Vlab .L) K] ++ extra) (PAtm 0 pc)

/-- The FS witness, and a collateral change in `¬ unchanged ∖ b`: observer `L`, a call at the
non-observable PC `H` with argument label `M1`, the same in both states. The buggy frame returns
at `M1`, the base frame at `H`. Outside b (`M1 ⋢ L`), and P holds (`cropTop` at `L` drops the new
frame either way). -/
def wCollateral : Input := .Var .L (stCall (Memory.empty Atom) .H .M1 [])
  (stCall (Memory.empty Atom) .H .M1 [])

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- A collateral change at an observable PC: observer `M1`, PC `M1`, argument label `L`. Outside
b (the PC is observable); the buggy frame returns at `L`, the base one at `M1`; P holds. -/
def wLowPC : Input := .Var .M1 (stCall (Memory.empty Atom) .M1 .L [])
  (stCall (Memory.empty Atom) .M1 .L [])

theorem wLowPC_collateral :
    Valid wLowPC ∧ member wLowPC = false ∧ unchanged wLowPC = false ∧ P wLowPC := by
  unfold Valid P Etna.Holds; decide

/-- One empty frame stamped `H` (block `(0, H)`). -/
def memH : memory := ⟨[(.H, [.Fr .L []])]⟩

/-- The call at PC `M2` with argument label `M1`, and a third register holding a pointer at `M1`
to block `(0, H)` (OUTCOME.md's input). Before the call, at `M1` neither the registers (PC `M2`)
nor any frame are roots, so the state is well formed. -/
def stIncomplete : SState := stCall memH .M2 .M1 [Atm (Vptr (Ptr (0, .H) 0)) .M1]

/-- Predicate incompleteness in `¬ unchanged ∖ b`, high PC: observer `L`, outside b (`M1 ⋢ L`),
yet P fails. The buggy frame returns at `M1`, so at `M1` its saved registers become roots and
reach the frame stamped `H`: the result is not well formed. -/
def wIncomplete : Input := .Var .L stIncomplete stIncomplete

theorem wIncomplete_incomplete :
    Valid wIncomplete ∧ member wIncomplete = false ∧ unchanged wIncomplete = false ∧
      ¬ P wIncomplete := by
  unfold Valid P Etna.Holds; decide

/-- The same, observable PC: observer `M2`, outside b (the PC `M2` is observable), P fails. -/
def wIncompleteLow : Input := .Var .M2 stIncomplete stIncomplete

theorem wIncompleteLow_incomplete :
    Valid wIncompleteLow ∧ member wIncompleteLow = false ∧ unchanged wIncompleteLow = false ∧
      ¬ P wIncompleteLow := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBCall_2
