import EtnaLean.IFC.Claims.OpBRet_10.BS
/-!
# IFC/OpBRet_10: fix soundness, refuted, and its exact footprint

`Sb x` / `Sf x`: one step of both states under the buggy / base table (what `propSSNI_smart`
reads).

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`): an enabled `BRet` whose frame
has result label `H` and whose returned values are equal is outside b, but the buggy step
returns the atom at `L` and the base step at `H`.

The two tables have the same side condition and PC label, so the mutation never changes whether
a step succeeds, only the label of the returned atom. The exact footprint is a pure input
condition on each state (`bretChanged`, no replay of the machine): the state is at an enabled
`BRet` (top frame present, result register in the current and the saved registers, side condition
`R ⊔ LPC ⊑ B ⊔ LPC'`) whose frame's result label `B` is not `bot`. Then
`Sb x = Sf x ↔ unchanged x` (`step_eq_iff_unchanged`), with no hypothesis.

Against b: on valid inputs `b ⊆ ¬ unchanged` (`member_changed`). `¬ unchanged ∖ b` is not empty
and contains both a collateral change (`wCollateral`: equal returned values, P holds) and
predicate incompleteness (`wIncomplete`: a returned pointer relabelled `L` makes the result ill
formed, so P fails outside b).
-/

namespace IFC.Claims.OpBRet_10
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpBRet_10.rules st1, fstep IFC.Sb_OpBRet_10.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## The footprint -/

/-- The mutation changes the step of `st`: `st` is at a `BRet` whose top frame
`SF (PAtm _ LPC') saved r1 B` names a result register `r1` that holds `Atm _ R` in the current
registers and exists in `saved`, the side condition `R ⊔ LPC ⊑ B ⊔ LPC'` holds, and `B ≠ bot`
(the buggy result label `bot` differs from the base one `B`). -/
def bretChanged (st : SState) : Bool :=
  match SState_instr_lookup st, unStack (st_stack st) with
  | some .BRet, SF (PAtm _ LPC') saved r1 B :: _ =>
    match registerContent (st_regs st) r1 with
    | some (Atm _ R) =>
      flows (join R (pc_lab (st_pc st))) (join B LPC') && (registerContent saved r1).isSome &&
        (B != bot)
    | none => false
  | _, _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bretChanged st1 && !bretChanged st2

/-- With the result register present in `saved`, updating it with `Atm a l1` and `Atm a l2`
gives the same registers exactly when `l1 = l2`. -/
theorem registerUpdate_label_eq_iff {saved r1' r2' : regSet} {rr : regId} {a : Value}
    {l1 l2 : Label} (hu1 : registerUpdate saved rr (Atm a l1) = some r1')
    (hu2 : registerUpdate saved rr (Atm a l2) = some r2') : r1' = r2' ↔ l1 = l2 := by
  constructor
  · intro h
    have e := registerContent_update hu1
    rw [h, registerContent_update hu2] at e
    simp only [Option.some.injEq, Atom.Atm.injEq, true_and] at e
    exact e.symm
  · rintro rfl
    rw [hu1] at hu2
    exact Option.some.inj hu2

theorem fstep_eq_iff_not_bretChanged (st : SState) :
    fstep IFC.Sb_OpBRet_10.rules st = fstep IFC.Sf.rules st ↔ bretChanged st = false := by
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
        cases flows (join R LPC) (join B LPC') with
        | false => simp
        | true =>
          cases hsv : registerContent saved rr with
          | none =>
            have h1 := registerUpdate_isSome saved rr (Atm a bot)
            have h2 := registerUpdate_isSome saved rr (Atm a B)
            rw [hsv, Option.isSome_none, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
              at h1 h2
            simp [h1, h2]
          | some sa =>
            obtain ⟨r1', hu1⟩ := exists_registerUpdate (rs := saved) (r := rr) (Atm a bot)
              (by simp [hsv])
            obtain ⟨r2', hu2⟩ := exists_registerUpdate (rs := saved) (r := rr) (Atm a B)
              (by simp [hsv])
            simp only [ite_true, hu1, hu2, Option.map_some, Option.some.injEq, St.injEq,
              true_and, and_true, Option.isSome_some, Bool.true_and,
              registerUpdate_label_eq_iff hu1 hu2, bne_eq_false_iff_eq]
            exact eq_comm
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

/-- On valid inputs, b is inside the footprint's complement: the first state's frame has a
result label other than `bot`. Otherwise the side condition gives `R ⊔ LPC ⊑ LPC' ⊑ lab`, so the
PC and the returned register are observable and indistinguishability makes the values equal. -/
theorem member_changed (x : Input) (hv : Valid x) (hm : member x = true) :
    unchanged x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Valid, validB, Bool.and_eq_true] at hv
  obtain ⟨⟨hind, -⟩, -⟩ := hv
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨⟨⟨⟨hat1, -⟩, hen1⟩, hen2⟩, hob1⟩, hob2⟩, hdiff⟩ := hm
  have hi1 := atBRet_true hat1
  obtain ⟨jp1, L1, saved1, rr1, B1, rest1, a1, R1, sa1, hs1, hc1, hsv1, hf1⟩ :=
    returnEnabled_true hen1
  obtain ⟨jp2, L2, saved2, rr2, B2, rest2, a2, R2, sa2, hs2, hc2, -, -⟩ :=
    returnEnabled_true hen2
  obtain ⟨im1, μ1, s1, regs1, ⟨j1, LPC1⟩⟩ := st1
  obtain ⟨im2, μ2, s2, regs2, pc2⟩ := st2
  simp only [st_stack, st_regs, st_pc, pc_lab, SState_instr_lookup, instr_lookup, st_imem]
    at hs1 hc1 hi1 hf1 hs2 hc2
  subst hs1 hs2
  simp only [returnsObservable, st_stack] at hob1 hob2
  simp only [returnedValuesDiffer, returnedAtom, st_stack, st_regs, hc1, hc2, bne_iff_ne,
    ne_eq] at hdiff
  obtain ⟨-, rfl⟩ := top_frames_eq hind hob1 hob2
  have hB : (B1 != bot) = true := by
    cases h : (B1 != bot)
    · simp only [bne_eq_false_iff_eq] at h
      subst h
      rw [join_bot_left] at hf1
      have hpc : flows LPC1 lab = true := flows_trans (flows_of_join_right hf1) hob1
      have hR : flows R1 lab = true := flows_trans (flows_of_join_left hf1) hob1
      obtain ⟨-, -, -, -, hregs⟩ := indist_St_low hind hpc
      have hatom := indist_atom_iff.1 (indist_list_nth_error_Z_some hregs hc1 hc2)
      exact absurd (hatom.2 hR) hdiff
    · rfl
  have hch : bretChanged (St im1 μ1 (.ST (SF (PAtm jp1 L1) saved1 rr1 B1 :: rest1)) regs1
      (PAtm j1 LPC1)) = true := by
    simp only [bretChanged, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_stack, st_regs,
      unStack, pc_lab, hi1, hc1, hf1, hsv1, hB, Option.isSome_some, Bool.and_self]
  simp [unchanged, hch]

/-! ## Witnesses -/

/-- An enabled `BRet` at an observable PC, returning to an observable frame with result label
`H`, the returned register holding `0` at `L` (the same in both states). -/
def stEqualReturn : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .H])
    [Atm (Vint 0) .L] (PAtm 0 .L)

/-- The FS witness, and the collateral change in `¬ unchanged ∖ b`: outside b (the returned
values are equal), the buggy step returns the register at `L`, the base step at `H`, and P
holds. -/
def wCollateral : Input := .Var .L stEqualReturn stEqualReturn

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- The same `BRet`, the register holding a pointer to a frame stamped `H` at label `H`. -/
def stSecretPointer : SState :=
  St [BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .H])
    [Atm (Vptr (Ptr (0, .H) 0)) .H] (PAtm 0 .L)

/-- Predicate incompleteness in `¬ unchanged ∖ b`: outside b, yet P fails. The buggy step
returns the pointer at `L` to an observable PC, so at `L` it reaches a frame stamped `H` and the
result is not well formed. -/
def wIncomplete : Input := .Var .L stSecretPointer stSecretPointer

theorem wIncomplete_incomplete :
    Valid wIncomplete ∧ member wIncomplete = false ∧ unchanged wIncomplete = false ∧
      ¬ P wIncomplete := by
  unfold Valid P Etna.Holds; decide

end IFC.Claims.OpBRet_10
