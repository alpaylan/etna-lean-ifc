import EtnaLean.IFC.Claims.OpBRet_7.BS
import EtnaLean.IFC.Lib.Refine
/-!
# IFC/OpBRet_7: fix soundness, refuted, and its exact footprint

`Sb x` / `Sf x`: one step of both states under the buggy / base table (what `propSSNI_smart`
reads).

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): a `BRet` from an observable PC
to an observable frame, returning a register labelled `H` that holds the same value in both
states, is outside b, but the base table refuses it (`H ⋢ L`) and the buggy one does not.

The exact footprint is a pure input condition on each state (`bretChanged`, no replay of the
machine): the state is at a `BRet` with a top frame `SF (PAtm _ LPC') saved r1 B`, the result
register holds `Atm _ R` in the current registers and exists in `saved`, the buggy side condition
`LPC ⊑ B ⊔ LPC'` holds, and the returned label does not flow to `B ⊔ LPC'` (so the base
condition `R ⊔ LPC ⊑ B ⊔ LPC'` fails). Then `Sb x = Sf x ↔ unchanged x`
(`step_eq_iff_unchanged`), for every input. The change runs in one direction only: the base
table refines the buggy one (`sf_refines_sb`), so a base step is a buggy step (`fstep_Sb_of_Sf`),
and the mutation only adds steps.

Against b: `b ⊆ ¬ unchanged` on valid inputs (`member_changed`). `¬ unchanged ∖ b` is not empty,
and contains both a collateral change (`wCollateral`: the buggy step succeeds where the base one
is stuck, and P holds) and predicate incompleteness (`wIncomplete`: a valid input outside b where
P fails, through `well_formed` rather than `indist`).
-/

namespace IFC.Claims.OpBRet_7
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBRet_7.rules st1, fstep IFC.Sb_OpBRet_7.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## The direction of the change -/

/-- The base table strengthens the buggy table's `BRet` side condition (by `R`) and keeps its
result labels. -/
theorem sf_refines_sb : TableRefines IFC.Sf.rules IFC.Sb_OpBRet_7.rules := by
  intro op
  cases op
  case OpBRet =>
    refine ⟨rfl, rfl, fun ev h => ?_⟩
    change flows (join _ _) _ = true at h
    exact flows_of_join_right h
  all_goals exact RuleRefines.refl _

/-- Every base step is a buggy step: the mutation only adds steps. -/
theorem fstep_Sb_of_Sf {st st' : SState} (h : fstep IFC.Sf.rules st = some st') :
    fstep IFC.Sb_OpBRet_7.rules st = some st' :=
  fstep_refine sf_refines_sb h

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BRet` whose top frame
`SF (PAtm _ LPC') saved r1 B` names a result register `r1` that holds `Atm _ R` in the current
registers and exists in `saved`, the buggy side condition `LPC ⊑ B ⊔ LPC'` holds, and the
returned label `R` does not flow to `B ⊔ LPC'`. -/
def bretChanged (st : SState) : Bool :=
  match SState_instr_lookup st, unStack (st_stack st) with
  | some .BRet, SF (PAtm _ LPC') saved r1 B :: _ =>
    match registerContent (st_regs st) r1 with
    | some (Atm _ R) =>
      !flows R (join B LPC') && flows (pc_lab (st_pc st)) (join B LPC') &&
        (registerContent saved r1).isSome
    | none => false
  | _, _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bretChanged st1 && !bretChanged st2

theorem fstep_eq_iff_not_bretChanged (st : SState) :
    fstep IFC.Sb_OpBRet_7.rules st = fstep IFC.Sf.rules st ↔ bretChanged st = false := by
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
        cases flows R (join B LPC') <;> cases flows LPC (join B LPC') <;> simp <;>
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

/-- b is inside the footprint's complement on valid inputs: the first state's step changes. The
returned register holds different values in the two indistinguishable states, so its label `R`
is secret, while `B ⊔ LPC'` is observable; hence `R ⋢ B ⊔ LPC'`. -/
theorem member_changed (x : Input) (hv : Valid x) (hm : member x = true) :
    unchanged x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨jp, LPC', saved, rr, B, rest, v1, v2, hs1, hi, hlow, hLPC', hB, hflow, hsaved,
    hv1, hv2, hne⟩ := member_true hm
  obtain ⟨R1, hc1⟩ := regValue_some hv1
  obtain ⟨R2, hc2⟩ := regValue_some hv2
  have hR : flows R1 (join B LPC') = false := by
    obtain ⟨im1, μ1, ⟨s1⟩, regs1, pc1⟩ := st1
    obtain ⟨im2, μ2, ⟨s2⟩, regs2, pc2⟩ := st2
    obtain ⟨-, -, -, -, hregs⟩ := indist_St_low hv.1.1 hlow
    have := indist_atom_iff.1 (indist_list_nth_error_Z_some hregs hc1 hc2)
    cases h : flows R1 (join B LPC')
    · rfl
    · exact absurd (this.2 (flows_trans h (flows_join_of hB hLPC'))) hne
  have hch : bretChanged st1 = true := by
    simp [bretChanged, hi, hs1, hc1, hR, hflow, hsaved]
  simp [unchanged, hch]

/-! ## Witnesses -/

/-- A `BRet` at the observable PC `L` to an observable frame with result label `L`, the result
register holding `0` at `H`. -/
def stSecretEqual : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .L])
    [Atm (Vint 0) .H] (PAtm 0 .L)

/-- The FS witness, and the collateral change in `¬ unchanged ∖ b`: outside b (the two returned
values are equal), the buggy step returns to `L`, the base step is stuck (`H ⋢ L`), and P
holds. -/
def wCollateral : Input := .Var .L stSecretEqual stSecretEqual

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- The same `BRet`, the result register holding a pointer to a frame stamped `H`, at `H`. -/
def stSecretPointer : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .L])
    [Atm (Vptr (Ptr (0, .H) 0)) .H] (PAtm 0 .L)

/-- Predicate incompleteness in `¬ unchanged ∖ b`: outside b (the two states are equal), yet P
fails. Labelled `H`, the pointer is not a root at `L`; the buggy step returns it at `B = L`, so
at `L` it reaches a frame stamped `H` and the result is not well formed. -/
def wIncomplete : Input := .Var .L stSecretPointer stSecretPointer

theorem wIncomplete_incomplete :
    Valid wIncomplete ∧ member wIncomplete = false ∧ unchanged wIncomplete = false ∧
      ¬ P wIncomplete := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBRet_7
