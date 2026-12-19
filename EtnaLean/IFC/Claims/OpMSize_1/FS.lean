import EtnaLean.IFC.Claims.OpMSize_1.Step
/-!
# IFC/OpMSize_1: fix soundness

- FS as stated is REFUTED (`fix_soundness_refuted`): an `MSize` at an observable PC through an
  observable pointer into a frame labelled `H`, the state against itself, is not a member, but
  the buggy step labels the size `L` and the base step labels it `H`.
- Quantified by an exact footprint, a pure input condition: `changed x` (some state is at an
  enabled `MSize r1 r2`, i.e. `r1` holds a pointer, the frame it points to exists with label
  `C`, `r2` exists, and `C ≠ bot`). `Sb x = Sf x ↔ changed x = false` (`Sb_eq_Sf_iff`, no
  `Valid` needed). P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`).
  `changed ∖ member` has collateral change (`collateral_witness`).
-/

namespace IFC.Claims.OpMSize_1
open IFC Etna Instr Value Atom Pointer Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `MSize 0 0` at PC `0 @ L` through register `0 = ptr((0, L), 0) @ L` into an empty frame
labelled `H` (stamped `L`): the buggy step writes `Vint 0 @ L`, the base step `Vint 0 @ H`. -/
def fsWitnessState : SState :=
  St [MSize 0 0] ⟨[(.L, [.Fr .H []])]⟩ (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L] (PAtm 0 .L)

/-- Observer `L`, the state against itself: not a member (the frame sizes agree). -/
def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-! ## FS quantified: the exact footprint -/

/-- The state is at an enabled `MSize r1 r2` (a pointer in `r1`, an existing frame of label `C`
at it, an existing `r2`) and `C ≠ bot`: the buggy result label `bot` differs from the base one
`C`. -/
def msizeChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.MSize r1 r2) =>
    match registerContent (st_regs st) r1 with
    | some (.Atm (.Vptr p) _) =>
      match mlab (st_mem st) p with
      | some C => C != bot && hasRegister st r2
      | none => false
    | _ => false
  | _ => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => msizeChanges st1 || msizeChanges st2

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpMSize_1.rules st = fstep IFC.Sf.rules st ↔ msizeChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none =>
    simp [msizeChanges, fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some instr =>
    cases instr
    case MSize r1 r2 =>
      cases hr : registerContent r r1 with
      | none =>
        simp [msizeChanges, fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs,
          hi, hr]
      | some a1 =>
        obtain ⟨v1, K⟩ := a1
        cases v1
        case Vptr p =>
          cases hc : mlab μ p with
          | none =>
            simp [msizeChanges, fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc,
              st_regs, st_mem, hi, hr, hc]
          | some C =>
            obtain ⟨n, hn⟩ := msize_of_mlab hc
            rw [fstep_msize_Sb hi hr hc hn, fstep_msize_Sf hi hr hc hn]
            simp only [msizeChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs,
              st_mem, hasRegister, hi, hr, hc]
            cases hd : registerContent r r2 with
            | none => simp [registerUpdate_none _ hd]
            | some b =>
              obtain ⟨h0, hlt⟩ := IFC.Lib.nth_error_Z_some_iff.1 ⟨b, hd⟩
              have hu : ∀ x, registerUpdate r r2 x = some (r.set r2.toNat x) := fun x => by
                unfold registerUpdate
                rw [IFC.Lib.update_list_Z_eq, ite_eq_left ⟨h0, by omega⟩]
              simp only [hu, Option.map_some, Option.some.injEq, SState.St.injEq, true_and,
                and_true, Option.isSome_some, Bool.and_true, bne_eq_false_iff_eq]
              constructor
              · intro h
                have := congrArg (·[r2.toNat]?) h
                simp only [List.getElem?_set_self (by omega : r2.toNat < r.length),
                  Option.some.injEq, Atom.Atm.injEq, true_and] at this
                exact this.symm
              · rintro rfl; rfl
        all_goals simp [msizeChanges, fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc,
          st_regs, hi, hr]
    all_goals
      exact iff_of_true (fstep_Sb_eq_Sf_of_instr hi (by intro _ _ h; cases h))
        (by simp only [msizeChanges, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi])

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → changed x = true → Sb x ≠ Sf x :=
  fun x _ h he => by rw [(Sb_eq_Sf_iff x).1 he] at h; cases h

/-- FS restricted to the footprint. -/
theorem fix_soundness_footprint :
    ∀ x, Valid x → member x = false → changed x = false → Sb x = Sf x :=
  fun x hv _ h => fs_footprint_same x hv h

/-! ## Factoring: P reads the table only through S -/

theorem propSSNI_smart_eq_of_steps_eq {t t' : table} {lab : Label} {st1 st2 : SState}
    (h1 : fstep t st1 = fstep t' st1) (h2 : fstep t st2 = fstep t' st2) :
    propSSNI_smart t (.Var lab st1 st2) = propSSNI_smart t' (.Var lab st1 st2) := by
  simp only [propSSNI_smart, h1, h2]

theorem P_iff_Pf_of_Sb_eq_Sf (x : Input) (h : Sb x = Sf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart_eq_of_steps_eq h.1 h.2]

/-! ## Inside `changed ∖ member` -/

/-- Collateral change: `fsWitness` changes the output, and P holds there (both buggy results are
the same state). -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ changed fsWitness = true ∧
      propSSNI_smart IFC.Sb_OpMSize_1.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

end IFC.Claims.OpMSize_1
