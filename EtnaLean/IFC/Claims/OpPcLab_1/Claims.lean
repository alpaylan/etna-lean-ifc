import EtnaLean.IFC.Claims.OpPcLab_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpPcLab_1: the claims

The mutant's `PcLab` rule is `≪ TRUE , BOT , BOT ≫` (the base: `LabPC` for the new PC label):
after `PcLab r`, the PC is labelled `L`, whatever its label was.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r) and witnesses in `¬r ∖ b`: `collateral_witness` (P holds)
  and `miss_witness_high`, `miss_witness_low` (P fails: ill-formed results).
-/

namespace IFC.Claims.OpPcLab_1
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

/-- A single `PcLab 0` at PC `(0, pcl)`, register `r0 = Vint 0 @ L`, empty memory and stack. -/
def wState (pcl : Label) : SState :=
  St [PcLab 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .L] (PAtm 0 pcl)

/-- A member (BS is not vacuous): observer `L`, PC labels `H` vs `M1` (both hidden). -/
def bsWitness : Input := .Var .L (wState .H) (wState .M1)

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at `PcLab 0` from a hidden PC `(0, H)`. Not a member (nothing
varies); the buggy new PC is `(1, L)`, the base one `(1, H)`. -/
def fsWitness : Input := .Var .L (wState .H) (wState .H)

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
`M1`, empty), at `PcLab 1` from PC `(0, pcl)`. -/
def wfState (pcl : Label) : SState :=
  St [PcLab 1] ⟨[(.M1, [.Fr .M1 []])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .M1) 0)) .L, Atm (Vint 0) .L] (PAtm 0 pcl)

/-- A predicate miss from a hidden PC (OUTCOME.md's "expected on larger inputs"): observer `L`,
PC `(0, M1)`, the two states equal, so `member` rejects it. The buggy step lowers the PC to `L`,
so `r0` becomes a root at label `M2` and reaches a frame stamped `M1`: the result is ill formed. -/
def missWitnessHigh : Input := .Var .L (wfState .M1) (wfState .M1)

theorem miss_witness_high :
    Valid missWitnessHigh ∧ member missWitnessHigh = false ∧ stepChanged missWitnessHigh = true ∧
      ¬ P missWitnessHigh := by
  unfold Valid P Holds; decide

/-- The same from an observable PC (OUTCOME.md's example): observer `H`, PC `(0, M1)`. -/
def missWitnessLow : Input := .Var .H (wfState .M1) (wfState .M1)

theorem miss_witness_low :
    Valid missWitnessLow ∧ member missWitnessLow = false ∧ stepChanged missWitnessLow = true ∧
      ¬ P missWitnessLow := by
  unfold Valid P Holds; decide

end IFC.Claims.OpPcLab_1
