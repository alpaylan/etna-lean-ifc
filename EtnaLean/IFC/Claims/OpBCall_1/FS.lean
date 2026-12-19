import EtnaLean.IFC.Claims.OpBCall_1.BS
/-!
# IFC/OpBCall_1: fix soundness, refuted, and its exact footprint

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): a `BCall` at an observable PC
whose label register has a secret label, the same in both states, is outside b (the label values
do not differ), but the buggy step pushes a frame with return label `L` and the base step one
with return label `K ⊔ LPC = H`.

The exact footprint is a pure input condition on each state (`bcallChanged`, no replay of the
machine): the state is at a `BCall r1 r2 _` whose `r1` holds `Atm (Vint _) _` and whose `r2`
holds `Atm (Vlab _) K` (the shapes for which the call steps, under both tables, the side
condition being `TRUE`), and `K ≠ L` or `LPC ≠ L`, so `K ⊔ LPC ≠ L`. Then
`Sb x = Sf x ↔ unchanged x` (`step_eq_iff_unchanged`), with no hypothesis. Both tables step on
the same inputs, and the results differ only in the pushed frame's return label.

Against b: `b ⊆ ¬ unchanged` on valid inputs (`member_changed`). `¬ unchanged ∖ b` is not
empty, and contains both a collateral change (`wCollateral`, P holds) and predicate
incompleteness (`wIncomplete`: a valid input outside b where P fails, through `well_formed`).
-/

namespace IFC.Claims.OpBCall_1
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BCall r1 r2 _` with an integer in `r1`
and a label value `Atm (Vlab _) K` in `r2`, and `K` or the PC label `LPC` is not `L` (so the base
return label `K ⊔ LPC` is not the buggy `L`). -/
def bcallChanged (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BCall r1 r2 _) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vint _) _), some (Atm (Vlab _) K) => K != .L || pc_lab (st_pc st) != .L
    | _, _ => false
  | _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bcallChanged st1 && !bcallChanged st2

theorem fstep_eq_iff_not_bcallChanged (st : SState) :
    fstep IFC.Sb_OpBCall_1.rules st = fstep IFC.Sf.rules st ↔ bcallChanged st = false := by
  obtain ⟨im, μ, σ, regs, ⟨j, LPC⟩⟩ := st
  by_cases hb : ∃ r1 r2 r3, nth_error_Z im j = some (BCall r1 r2 r3)
  · obtain ⟨r1, r2, r3, hi⟩ := hb
    simp only [fstep, bcallChanged, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs,
      pc_lab, hi, Option.bind_eq_bind, Option.bind_some, run_tmr_Sb_BCall, run_tmr_Sf_BCall]
    rcases registerContent regs r1 with _ | ⟨_ | addr | _, Ll⟩ <;>
      rcases registerContent regs r2 with _ | ⟨_ | _ | B, K⟩ <;> simp
    rw [eq_comm, join_eq_L_iff]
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

/-- b is inside the footprint's complement, on valid inputs. A member's first state is at a
well-typed `BCall`, and (a) its PC label does not flow to `lab`, so it is not `L`, or (b) its PC
is observable and the label values in `r2` differ, which validity (related registers) allows only
when `r2`'s label `K` is secret, so `K` is not `L`. -/
theorem member_changed (x : Input) (hv : Valid x) (hm : member x = true) : unchanged x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [member] at hm
  split at hm
  · rename_i r1 r2 hr
    obtain ⟨r3, a1, Ll1, B1, K1, hi1, hr1, hk1⟩ := bcallReady_some hr
    suffices hK : K1 ≠ .L ∨ pc_lab (st_pc st1) ≠ .L by
      have hch : bcallChanged st1 = true := by
        simp only [bcallChanged, hi1, hr1, hk1, Bool.or_eq_true, bne_iff_ne, ne_eq]
        exact hK
      simp [unchanged, hch]
    cases hlow : is_low_SState st1 lab
    · -- (a) a non-observable PC is not `L`
      right
      intro hL
      simp [is_low_SState, hL, flows_L] at hlow
    · -- (b) different label values in `r2` need a secret `K`
      left
      simp only [hlow, Bool.not_true, Bool.false_or] at hm
      obtain ⟨-, B1', K1', B2, K2, hk1', hk2, hB⟩ := calleeLabelsDiffer_true hm
      simp only [hk1, Option.some.injEq, Atom.Atm.injEq, Value.Vlab.injEq] at hk1'
      obtain ⟨rfl, rfl⟩ := hk1'
      obtain ⟨im1, μ1, ⟨s1⟩, regs1, pc1⟩ := st1
      obtain ⟨im2, μ2, ⟨s2⟩, regs2, pc2⟩ := st2
      simp only [Valid, validB, Bool.and_eq_true] at hv
      simp only [is_low_SState] at hlow
      obtain ⟨-, -, -, -, hregs⟩ := indist_St_low hv.1.1 hlow
      have hatom := indist_list_nth_error_Z_some hregs hk1 hk2
      rw [indist_atom_iff] at hatom
      intro hL
      exact hB (by simpa using hatom.2 (by rw [hL]; exact flows_L lab))
  · cases hm

/-! ## Witnesses -/

/-- A `BCall 0 1 0` at PC label `pc`, register 0 holding the target `0 @ L`, register 1 the
label value `L @ k`, then the registers `extra`; empty memory and stack. -/
def stCall (pc k : Label) (extra : regSet) : SState :=
  St [BCall 0 1 0] (Memory.empty Atom) (.ST []) ([Atm (Vint 0) .L, Atm (Vlab .L) k] ++ extra)
    (PAtm 0 pc)

/-- The FS witness, and a collateral change in `¬ unchanged ∖ b`: observer `L`, a call at the
observable PC `L` whose label register is labelled `H`, the same in both states. The buggy frame
returns at `L`, the base frame at `H`. Outside b (the label values are equal), and P holds. -/
def wCollateral : Input := .Var .L (stCall .L .H []) (stCall .L .H [])

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- OUTCOME.md's predicted miss: observer `M1`, a call at the observable PC `M1` (label register
labelled `L`), with a third register holding a pointer at `L` to block `(0, M1)`. Before the
call, the registers are roots only at labels above `M1`, and the state is well formed. -/
def wIncomplete : Input :=
  .Var .M1 (stCall .M1 .L [Atm (Vptr (Ptr (0, .M1) 0)) .L])
    (stCall .M1 .L [Atm (Vptr (Ptr (0, .M1) 0)) .L])

/-- Predicate incompleteness in `¬ unchanged ∖ b`: outside b, yet P fails. The buggy frame
returns at `L`, so its saved registers are roots at `L` and reach the block stamped `M1`: the
result is not well formed. (The base frame returns at `M1`, not observable at `L`.) -/
theorem wIncomplete_incomplete :
    Valid wIncomplete ∧ member wIncomplete = false ∧ unchanged wIncomplete = false ∧
      ¬ P wIncomplete := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBCall_1
