import EtnaLean.IFC.Claims.OpBinOp_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBinOp_1: the claims

The mutant's `BinOp` rule is `≪ TRUE , BOT , LabPC ≫` (the base: `JOIN Lab1 Lab2` for the result
label): the result of a binary operation is labelled `L`, whatever its operands' labels.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r) and witnesses in `¬r ∖ b`: `collateral_witness` (P holds)
  and `miss_witness` (P fails).
-/

namespace IFC.Claims.OpBinOp_1
open IFC Etna Instr Value Atom Ptr_atom SState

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

/-- The single instruction `i` at PC `0` with label `L`, registers `regs`, empty memory and stack. -/
def wState (i : Instr) (regs : regSet) : SState :=
  St [i] (Memory.empty Atom) (.ST []) regs (PAtm 0 .L)

/-- A member (BS is not vacuous): `r0 + r0` with `r0` hidden (`H`) and `0` vs `1`. -/
def bsWitness : Input :=
  .Var .L (wState (BinOp .BAdd 0 0 0) [Atm (Vint 0) .H]) (wState (BinOp .BAdd 0 0 0) [Atm (Vint 1) .H])

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at `r0 + r0` with `r0` labelled `H`. Not a member (nothing
varies); the buggy result is labelled `L`, the base result `H`. -/
def fsWitness : Input :=
  .Var .L (wState (BinOp .BAdd 0 0 0) [Atm (Vint 0) .H]) (wState (BinOp .BAdd 0 0 0) [Atm (Vint 0) .H])

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

/-- A predicate miss (in ¬r ∖ b, OUTCOME.md's gap): both operands of `r0 + r1` vary (`1 + 1`
vs `0 + 0`, both `H`), so `member` rejects it, but the results `2` and `0` differ, labelled `L`. -/
def missWitness : Input :=
  .Var .L (wState (BinOp .BAdd 0 1 0) [Atm (Vint 1) .H, Atm (Vint 1) .H])
    (wState (BinOp .BAdd 0 1 0) [Atm (Vint 0) .H, Atm (Vint 0) .H])

theorem miss_witness :
    Valid missWitness ∧ member missWitness = false ∧ stepChanged missWitness = true ∧
      ¬ P missWitness := by
  unfold Valid P Holds; decide

end IFC.Claims.OpBinOp_1
