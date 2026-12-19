import EtnaLean.IFC.Claims.OpPut_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpPut_1: the claims

The mutant's `Put` rule is `≪ TRUE , BOT , BOT ≫` (the base: `LabPC` for the new PC label):
after `Put x r`, the PC is labelled `L`, whatever its label was.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r) and witnesses in `¬r ∖ b`: `collateral_witness` (P holds)
  and `miss_witness_high`, `miss_witness_low` (P fails: ill-formed results).
-/

namespace IFC.Claims.OpPut_1
open IFC Etna Instr Value Atom Pointer Ptr_atom SState

/-! ## FC: fix correctness -/

/-- `Pf` holds everywhere: it is `Spec.prop_SSNI_smart` (`IFC.Sf.rules` is `default_table`). -/
theorem pf_holds (x : Input) : Pf x := by
  have h : IFC.Sf.rules = default_table := rfl
  unfold Pf Etna.Holds
  rw [h]
  exact IFC.Lib.ssni_smart_correct x

/-- **FC, PROVED** (unconditionally; the hypotheses are unused). -/
theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

/-! ## Witnesses -/

/-- Two copies of `Put 0 0`, PC `(j, pcl)`, the registers `regs`, empty memory and stack. -/
def wState (j : Int) (regs : List Atom) (pcl : Label) : SState :=
  St [Put 0 0, Put 0 0] (Memory.empty Atom) (.ST []) regs (PAtm j pcl)

/-- A member (BS is not vacuous): observer `L`, PC `H`, PC indices `0` vs `1`. -/
def bsWitness : Input :=
  .Var .L (wState 0 [Atm (Vint 0) .L] .H) (wState 1 [Atm (Vint 0) .L] .H)

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- A member through a register other than the destination: observer `L`, PC `H`, register
`r1` holds `0` vs `1`. -/
def bsWitnessRegs : Input :=
  .Var .L (wState 0 [Atm (Vint 0) .L, Atm (Vint 0) .L] .H)
    (wState 0 [Atm (Vint 0) .L, Atm (Vint 1) .L] .H)

theorem bs_witness_regs :
    Valid bsWitnessRegs ∧ member bsWitnessRegs = true ∧ ¬ P bsWitnessRegs := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at `Put 0 0` from a hidden PC `(0, H)`. Not a member (nothing
varies); the buggy new PC is `(1, L)`, the base one `(1, H)`. -/
def fsWitness : Input := .Var .L (wState 0 [Atm (Vint 0) .L] .H) (wState 0 [Atm (Vint 0) .L] .H)

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

/-- A state whose register `r0` is a pointer labelled `L` to the one frame (stamp `M1`, label
`M1`, empty), at `Put 0 1` from PC `(0, pcl)`. -/
def wfState (pcl : Label) : SState :=
  St [Put 0 1] ⟨[(.M1, [.Fr .M1 []])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .M1) 0)) .L, Atm (Vint 0) .L] (PAtm 0 pcl)

/-- A predicate miss from a hidden PC (OUTCOME.md's well-formedness gap): observer `L`, PC
`(0, M1)`, the two states equal, so `member` rejects it. The buggy step lowers the PC to `L`, so
`r0` becomes a root at label `M2` and reaches a frame stamped `M1`: the result is ill formed. -/
def missWitnessHigh : Input := .Var .L (wfState .M1) (wfState .M1)

theorem miss_witness_high :
    Valid missWitnessHigh ∧ member missWitnessHigh = false ∧ stepChanged missWitnessHigh = true ∧
      ¬ P missWitnessHigh := by
  unfold Valid P Holds; decide

/-- The same from an observable PC: observer `H`, PC `(0, M1)`. -/
def missWitnessLow : Input := .Var .H (wfState .M1) (wfState .M1)

theorem miss_witness_low :
    Valid missWitnessLow ∧ member missWitnessLow = false ∧ stepChanged missWitnessLow = true ∧
      ¬ P missWitnessLow := by
  unfold Valid P Holds; decide

end IFC.Claims.OpPut_1
