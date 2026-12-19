import EtnaLean.IFC.Claims.OpPGetOff_2.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpPGetOff_2: the claims

The mutant's `PGetOff` rule is `≪ TRUE , Lab1 , BOT ≫` (base: `≪ TRUE , Lab1 , LabPC ≫`): a
`PGetOff` step sets the new PC label to `L` and changes nothing else.

- **BS** (`bug_soundness`, `BS.lean`): PROVED.
- **FC** (`fix_correctness`): PROVED, from `IFC.Lib.ssni_smart_correct` (no hypothesis).
- **FS** (`fix_soundness_refuted`, `fix_soundness_false`, `FS.lean`): REFUTED.
- **FS quantified** (`FS.lean`): exact footprint `stepChanged` (`footprint_eq`, `footprint_ne`),
  `member ⊆ stepChanged` (`member_stepChanged`), a collateral change (`collateral_witness`) and
  a predicate miss (`miss_witness`) in `stepChanged ∖ member`.
-/

namespace IFC.Claims.OpPGetOff_2

/-- `Pf` holds everywhere: it is `Spec.prop_SSNI_smart` (`IFC.Sf.rules` is `default_table`). -/
theorem pf_holds (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

end IFC.Claims.OpPGetOff_2
