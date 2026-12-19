import EtnaLean.IFC.Claims.OpPutLab_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpPutLab_1: the claims

The mutant's `PutLab` rule is `≪ TRUE , BOT , BOT ≫` (the base: `LabPC` for the new PC label):
after `PutLab l r`, the PC is labelled `L`, whatever its label was.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r) and witnesses in `¬r ∖ b`: `collateral_witness` (P holds)
  and `miss_witness_high`, `miss_witness_low`, `miss_witness_bret` (P fails).
-/

namespace IFC.Claims.OpPutLab_1
open IFC Etna Instr Value Atom Pointer Ptr_atom StackFrame SState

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

/-- A single `PutLab L 0` at PC `(0, pcl)`, registers `rs`, empty memory and stack. -/
def wState (pcl : Label) (rs : regSet) : SState :=
  St [PutLab .L 0] (Memory.empty Atom) (.ST []) rs (PAtm 0 pcl)

/-- A member (BS is not vacuous): observer `L`, hidden PC `(0, H)` in both states, and register
`r1` (not the target `r0`) holds `Vint 0 @ L` vs `Vint 1 @ L`. -/
def bsWitness : Input :=
  .Var .L (wState .H [Atm (Vint 0) .L, Atm (Vint 0) .L])
    (wState .H [Atm (Vint 0) .L, Atm (Vint 1) .L])

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at `PutLab L 0` from a hidden PC `(0, H)`. Not a member
(nothing differs); the buggy new PC is `(1, L)`, the base one `(1, H)`. -/
def fsWitness : Input := .Var .L (wState .H [Atm (Vint 0) .L]) (wState .H [Atm (Vint 0) .L])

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
`M1`, empty), at `PutLab L 1` from PC `(0, pcl)`. -/
def wfState (pcl : Label) : SState :=
  St [PutLab .L 1] ⟨[(.M1, [.Fr .M1 []])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .M1) 0)) .L, Atm (Vint 0) .L] (PAtm 0 pcl)

/-- A predicate miss from a hidden PC (OUTCOME.md's gap (1)): observer `L`, PC `(0, M1)`, the two
states equal, so `member` rejects it. The buggy step lowers the PC to `L`, so `r0` becomes a root
at label `M2` and reaches a frame stamped `M1`: the result is ill formed. -/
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

/-- The instruction memory `[PutLab L 0, BRet]`, register `r0 = Vint 0 @ L`, empty memory, one
stack frame returning to `(5, L)` with label `H`, at PC `(j, H)`. -/
def bretState (j : Int) : SState :=
  St [PutLab .L 0, BRet] (Memory.empty Atom) (.ST [SF (PAtm 5 .L) [Atm (Vint 0) .L] 0 .H])
    [Atm (Vint 0) .L] (PAtm j .H)

/-- A predicate miss of OUTCOME.md's gap (2): observer `L`, st1 at `PutLab` (PC `(0, H)`), st2 at
`BRet` (PC `(1, H)`), so `member` rejects it. Both steps reach an observable PC, `(1, L)` and
`(5, L)`, which differ. -/
def missWitnessBRet : Input := .Var .L (bretState 0) (bretState 1)

theorem miss_witness_bret :
    Valid missWitnessBRet ∧ member missWitnessBRet = false ∧ stepChanged missWitnessBRet = true ∧
      ¬ P missWitnessBRet := by
  unfold Valid P Holds; decide

end IFC.Claims.OpPutLab_1
