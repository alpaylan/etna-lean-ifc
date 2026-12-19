import EtnaLean.IFC.Claims.OpBinOp_3.BS
import EtnaLean.IFC.Claims.OpBinOp_3.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBinOp_3: the claims

The mutant's `BinOp` rule is `≪ TRUE , Lab2 , LabPC ≫` (the base: `JOIN Lab1 Lab2`): the
result label drops the first operand's label.

- **BS** (`bug_soundness`, `BS.lean`): PROVED.
- **FC** (`fix_correctness`): PROVED, from `IFC.Lib.ssni_smart_correct` (no hypothesis).
- **FS** (`fix_soundness_refuted`, `FS.lean`): REFUTED; quantified by the exact footprint
  `stepChanged` (`footprint_eq`, `footprint_ne`), with `member ⊆ stepChanged`
  (`member_stepChanged`) and a collateral change in `stepChanged ∖ member`
  (`collateral_witness`).
-/

namespace IFC.Claims.OpBinOp_3
open IFC Etna Instr Value Atom Ptr_atom StackFrame Stack SState

/-! ## FC: fix correctness -/

/-- `Pf` holds everywhere: it is `Spec.prop_SSNI_smart` (`IFC.Sf.rules` is `default_table`). -/
theorem pf_holds (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

/-! ## BS is not vacuous -/

/-- `Vint s @ H` (secret) and `Vint 0 @ L` (public); `BinOp BAdd 0 1 0` at an `L` PC. -/
def bsState (s : Int) : SState :=
  St [BinOp .BAdd 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint s) .H, Atm (Vint 0) .L]
    (PAtm 0 .L)

/-- A member on which P fails (as `bug_soundness` says it must). -/
def bsWitness : Input := .Var .L (bsState 0) (bsState 1)

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

end IFC.Claims.OpBinOp_3
