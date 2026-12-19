import EtnaLean.IFC.Claims.OpPGetOff_2.BS
/-!
# IFC/OpPGetOff_2: fix soundness, quantified by its exact footprint

The two tables step the same way except at a `PGetOff r1 r2` that runs (`r1` holds a pointer,
`r2` exists) from a PC whose label is not `L`: there the buggy step's PC label is `L` and the
base step's is `LPC`. `pgetoffChanges` is that pure input condition (instruction at the PC, the
type of `r1`, the register count, the PC label), and `stepChanged` lifts it to the two states.
-/

namespace IFC.Claims.OpPGetOff_2
open IFC Etna Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- The state is at a `PGetOff r1 r2` that runs (a pointer in `r1`, an existing `r2`) from a PC
whose label is not `L`: exactly where the two tables' steps differ. -/
def pgetoffChanges (st : SState) : Bool :=
  match pgetoffAt st with
  | some (r1, r2) =>
    (ptrOffsetIn (st_regs st) r1).isSome && regInRange (st_regs st) r2 &&
      pc_lab (st_pc st) != bot
  | none => false

/-- The footprint r is `stepChanged = false`: neither state is at a changed `PGetOff` step. -/
def stepChanged : Input → Bool
  | .Var _ st1 st2 => pgetoffChanges st1 || pgetoffChanges st2

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpPGetOff_2.rules st = fstep IFC.Sf.rules st ↔ pgetoffChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none =>
    simp [fstep, pgetoffChanges, pgetoffAt, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
    cases i
    case PGetOff r1 r2 =>
      rw [fstep_pgetoff_Sb hi, fstep_pgetoff_Sf hi]
      simp only [pgetoffChanges, pgetoffAt, ptrOffsetIn, SState_instr_lookup, instr_lookup,
        st_imem, st_pc, st_regs, pc_lab, hi, pgetoffStep]
      cases registerContent r r1 with
      | none => simp
      | some a =>
        obtain ⟨v, K⟩ := a
        cases v with
        | Vptr p =>
          obtain ⟨fp, off⟩ := p
          cases hu : registerUpdate r r2 (Atm (Vint off) K) with
          | none =>
            have hr : regInRange r r2 = false := by
              cases h : regInRange r r2
              · rfl
              · obtain ⟨_, _, h'⟩ := registerUpdate_of_regInRange (Atm (Vint off) K) h
                rw [h'] at hu
                cases hu
            simp [hr, hu]
          | some r' =>
            simp only [hu, regInRange_of_registerUpdate hu, Option.map_some, Option.some.injEq,
              St.injEq, PAtm.injEq, true_and, Option.isSome_some, Bool.true_and,
              bne_eq_false_iff_eq]
            exact eq_comm
        | _ => simp
    all_goals
      simp only [pgetoffChanges, pgetoffAt, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
        iff_true]
      simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      rfl

theorem footprint_eq (x : Input) (h : stepChanged x = false) : Sb x = Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_false_iff] at h
  simp only [Sb, Sf, (fstep_eq_iff st1).2 h.1, (fstep_eq_iff st2).2 h.2]

theorem footprint_ne (x : Input) (h : stepChanged x = true) : Sb x ≠ Sf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [stepChanged, Bool.or_eq_true] at h
  intro he
  simp only [Sb, Sf, Prod.mk.injEq] at he
  rcases h with h | h
  · rw [(fstep_eq_iff st1).1 he.1] at h; cases h
  · rw [(fstep_eq_iff st2).1 he.2] at h; cases h

/-- FS under the footprint hypothesis. -/
theorem fix_soundness_footprint :
    ∀ x, Valid x → member x = false → stepChanged x = false → Sb x = Sf x :=
  fun x _ _ h => footprint_eq x h

/-- b ⊆ ¬r: every member is at a changed step (st1's PC is not observable, so it is not `L`). -/
theorem member_stepChanged (x : Input) (h : member x = true) : stepChanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  obtain ⟨a1, b1, _, _, p1, _, hhigh, hi1, _, hp1, _, hb1, _, _⟩ := member_spec h
  have hpc : pc_lab (st_pc st1) ≠ bot := by
    intro he
    rw [he] at hhigh
    simp [bot, Lib.flows_L] at hhigh
  simp [stepChanged, pgetoffChanges, hi1, hp1, hb1, hpc]

/-! ## Witnesses -/

/-- `PGetOff 0 1` at PC `(0, pcl)`, empty memory and stack, registers `[ptr, Vint 0 @ L]`. -/
def wState (pcl : Label) (ptr : Atom) : SState :=
  St [PGetOff 0 1] (Memory.empty Atom) (.ST []) [ptr, Atm (Vint 0) .L] (PAtm 0 pcl)

/-- A pointer to block `(0, stamp)` at offset `off`, labelled `L`. -/
def wPtr (stamp : Label) (off : Int) : Atom := Atm (Vptr (Ptr (0, stamp) off)) .L

/-- FS refuted: two equal states at a `PGetOff` with PC label `H`, observer `L`. -/
def fsWitness : Input := .Var .L (wState .H (wPtr .L 0)) (wState .H (wPtr .L 0))

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

/-- A predicate miss (in ¬r ∖ b, OUTCOME.md's gap): the two states are equal, so not a member,
but `r1` holds an `L` pointer to a block stamped `H`. Under PC `H` the registers are no root at
`L`, so the input is well formed; the buggy step lowers the PC to `L`, the pointer becomes a
root at `L`, and the result is not well formed. -/
def missWitness : Input := .Var .L (wState .H (wPtr .H 0)) (wState .H (wPtr .H 0))

theorem miss_witness :
    Valid missWitness ∧ member missWitness = false ∧ stepChanged missWitness = true ∧
      ¬ P missWitness := by
  unfold Valid P Holds; decide

/-- BS is not vacuous: a member (PC `H`, `r1`'s observable offset differs, `0` vs `1`) on which
`P` fails. -/
def bsWitness : Input := .Var .L (wState .H (wPtr .L 0)) (wState .H (wPtr .L 1))

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

end IFC.Claims.OpPGetOff_2
