import EtnaLean.IFC.Claims.OpBCall_3.BS
/-!
# IFC/OpBCall_3: fix soundness, refuted, and its exact footprint

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): a `BCall` at an observable PC
`L` whose label register is labelled `H`, the same in both states, is outside b (the label values
do not differ), but the buggy step pushes a frame returning at `L` and the base step one
returning at `H ⊔ L = H`.

The exact footprint is a pure input condition on each state (`bcallChanged`, no replay of the
machine): the state is at a `BCall r1 r2 _` whose `r1` holds `Atm (Vint _) _` and whose `r2`
holds `Atm (Vlab _) K` (the shapes for which the call steps, under both tables, the side
condition being `TRUE`), and `K ⋢ LPC`, so `K ⊔ LPC ≠ LPC`. Then `Sb x = Sf x ↔ unchanged x`
(`step_eq_iff_unchanged`), with no hypothesis. Both tables step on the same inputs, and the
results differ only in the pushed frame's return label.

Against b: under Valid, `b ⊆ ¬ unchanged` (`member_changed`; Valid is needed,
`member_changed_needs_valid`). `¬ unchanged ∖ b` is not empty; the witnesses found there are
collateral changes (`wCollateral`, `wHighPC`: P holds).
-/

namespace IFC.Claims.OpBCall_3
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BCall r1 r2 _` with an integer in `r1`
and a label value `Atm (Vlab _) K` in `r2`, and `K` does not flow to its PC label `LPC` (so the
base return label `K ⊔ LPC` is not the buggy `LPC`). -/
def bcallChanged (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BCall r1 r2 _) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vint _) _), some (Atm (Vlab _) K) => !flows K (pc_lab (st_pc st))
    | _, _ => false
  | _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bcallChanged st1 && !bcallChanged st2

theorem fstep_eq_iff_not_bcallChanged (st : SState) :
    fstep IFC.Sb_OpBCall_3.rules st = fstep IFC.Sf.rules st ↔ bcallChanged st = false := by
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

/-- Under Valid, b is inside the footprint's complement. A member's first state has an
observable PC `LPC`, so the registers are indistinguishable; the label registers hold different
values, so their common label `K` is not observable, and `K ⋢ LPC`. -/
theorem member_changed (x : Input) (hv : Valid x) (hm : member x = true) : unchanged x = false := by
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, regs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, regs2, ⟨j2, LPC2⟩⟩⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨hlow, hm⟩ := hm
  have hl : flows LPC1 lab = true := by simpa [is_low_SState, st_pc, pc_lab] using hlow
  obtain ⟨-, -, -, -, hregs⟩ := indist_St_low hv.1.1 hl
  split at hm
  · rename_i r1 r2 r3 hi
    simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨hint1, -⟩, hdiff⟩ := hm
    obtain ⟨a1, Ll1, hr1⟩ := regIsInt_some hint1
    obtain ⟨B1, K1, B2, K2, hr2, hq2, hB⟩ := labValuesDiffer_some hdiff
    simp only [st_regs] at hr1 hr2 hq2
    have ha := indist_atom_iff.1 (indist_list_nth_error_Z_some hregs hr2 hq2)
    have hK : flows K1 lab = false := by
      cases h : flows K1 lab
      · rfl
      · exact absurd (by simpa using ha.2 h) hB
    have hflow : flows K1 LPC1 = false := by
      cases h : flows K1 LPC1
      · rfl
      · rw [flows_trans h hl] at hK; exact hK
    have hch : bcallChanged (St im1 μ1 (.ST s1) regs1 (PAtm j1 LPC1)) = true := by
      simp [bcallChanged, hi, st_regs, hr1, hr2, st_pc, pc_lab, hflow]
    simp [unchanged, hch]
  · cases hm

/-! ## Witnesses -/

/-- A `BCall 0 1 0` at PC `0 @ pc`, register 0 holding the target `0 @ L`, register 1 the label
value `B @ K`; empty memory and stack. -/
def stCall (pc B K : Label) : SState :=
  St [BCall 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .L, Atm (Vlab B) K] (PAtm 0 pc)

/-- `member_changed` needs Valid: a member (the label values `L` and `H` differ) whose label
registers are labelled `L ⊑ LPC`, so neither step is changed. The registers are not
indistinguishable, so it is not Valid. -/
theorem member_changed_needs_valid :
    let w : Input := .Var .L (stCall .L .L .L) (stCall .L .H .L)
    ¬ Valid w ∧ member w = true ∧ unchanged w = true := by
  unfold Valid; decide

/-- The FS witness, and a collateral change in `¬ unchanged ∖ b`: a call at the observable PC
`L` whose label register is labelled `H`, the same in both states. The buggy frame returns at
`L`, the base frame at `H`. Outside b (the label values are equal), and P holds. -/
def wCollateral : Input := .Var .L (stCall .L .L .H) (stCall .L .L .H)

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- A collateral change at a non-observable PC: observer `L`, PC `M1`, label register labelled
`M2 ⋢ M1`, and different label values `L`, `H` (b's difference, but outside b because the PC is
not observable). The buggy frame returns at `M1`, the base frame at `H`; both are dropped by
`cropTop`, and P holds. -/
def wHighPC : Input := .Var .L (stCall .M1 .L .M2) (stCall .M1 .H .M2)

theorem wHighPC_collateral :
    Valid wHighPC ∧ member wHighPC = false ∧ unchanged wHighPC = false ∧ P wHighPC := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBCall_3
