import EtnaLean.IFC.Claims.OpBNZ_1.BS
import EtnaLean.IFC.Claims.OpBNZ_1.FS
/-!
# IFC/OpBNZ_1: bug soundness, fix correctness, fix soundness

- BS (`bug_soundness`, PROVED, `BS.lean`): on a valid member, the buggy `BNZ` lowers both PC
  labels to `L`; with an observable first PC the two runs branch to different targets (case A),
  with a hidden one the registers or stacks become visible (case B).
- FC (`fix_correctness`, PROVED): `IFC.Lib.ssni_smart_correct`, for every input.
- FS (`fix_soundness_refuted`, REFUTED, `FS.lean`), quantified by an exact footprint (`changed`:
  some state runs `BNZ` on an integer register whose label, or whose PC label, is not `L`), a pure
  input condition (`fs_footprint_same`, `fs_footprint_changed`), with `member ⊆ changed`
  (`member_changed`), the factoring lemma `P_iff_Pf_of_Sb_eq_Sf`, and witnesses of collateral
  change and predicate incompleteness in `changed ∖ member`.
-/

namespace IFC.Claims.OpBNZ_1

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

end IFC.Claims.OpBNZ_1
