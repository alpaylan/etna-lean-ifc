import EtnaLean.IFC.Claims.OpPSetOff_3.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpPSetOff_3: the claims

The mutant's `PSetOff` rule is `≪ TRUE , Lab2 , LabPC ≫` (the base: `JOIN Lab1 Lab2` for the
result label): the new pointer `Ptr fp n` is labelled with the offset's label `K2` only, dropping
the label `K1` of the pointer whose frame `fp` it keeps.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  in either disjunct of b (`bs_witness_frames`, `bs_witness_stamp`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r on valid inputs), a collateral change in `¬r ∖ b`
  (`collateral_witness`: the outputs differ, P holds) and a predicate incompleteness in `¬r ∖ b`
  (`incompleteness_witness`: not a member, P fails).
-/

namespace IFC.Claims.OpPSetOff_3
open IFC Etna Instr Value Atom Ptr_atom Pointer SState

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

/-- `PSetOff 0 1 2` at PC `0 @ L` over memory `μ`: `r0` holds `Ptr fp 0 @ H`, `r1` and `r2` hold
`Vint 0 @ L`; empty stack. -/
def wState (μ : memory) (fp : mframe) : SState :=
  St [PSetOff 0 1 2] μ (.ST [])
    [Atm (Vptr (Ptr fp 0)) .H, Atm (Vint 0) .L, Atm (Vint 0) .L] (PAtm 0 .L)

/-- Case (a) of b: the hidden frames `(0, L)` and `(1, L)` (absent from the empty memory). -/
def bsWitnessFrames : Input :=
  .Var .L (wState (Memory.empty Atom) (0, .L)) (wState (Memory.empty Atom) (1, .L))

theorem bs_witness_frames :
    Valid bsWitnessFrames ∧ member bsWitnessFrames = true ∧ ¬ P bsWitnessFrames := by
  unfold Valid P Holds; decide

/-- Case (b) of b: the frame `(0, H)` is stamped `H`; the new pointer `@ L` makes it an
`L`-root. -/
def bsWitnessStamp : Input :=
  .Var .L (wState (Memory.empty Atom) (0, .H)) (wState (Memory.empty Atom) (0, .H))

theorem bs_witness_stamp :
    Valid bsWitnessStamp ∧ member bsWitnessStamp = true ∧ ¬ P bsWitnessStamp := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at `PSetOff 0 1 2` with a pointer labelled `H` into `(0, L)`.
Not a member (equal frames, stamp `L`); the buggy pointer is labelled `L`, the base pointer
`H`. -/
def fsWitness : Input :=
  .Var .L (wState (Memory.empty Atom) (0, .L)) (wState (Memory.empty Atom) (0, .L))

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

/-- The memory of OUTCOME.md's missed input: frame `(0, L)` is `Fr L [Ptr (0, H) 0 @ L]`. -/
def deepMem : memory := ⟨[(.L, [.Fr .L [Atm (Vptr (Ptr (0, .H) 0)) .L]])]⟩

/-- Predicate incompleteness: the new pointer exposes `(0, L)` (stamp `L`), whose observable
pointer exposes `(0, H)`, stamped `H`. Not a member, but P fails (and the step changed). -/
def incompletenessWitness : Input :=
  .Var .L (wState deepMem (0, .L)) (wState deepMem (0, .L))

theorem incompleteness_witness :
    Valid incompletenessWitness ∧ member incompletenessWitness = false ∧
      stepChanged incompletenessWitness = true ∧ ¬ P incompletenessWitness := by
  unfold Valid P Holds; decide

end IFC.Claims.OpPSetOff_3
