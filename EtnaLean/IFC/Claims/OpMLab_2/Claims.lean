import EtnaLean.IFC.Claims.OpMLab_2.BS
import EtnaLean.IFC.Claims.OpMLab_2.FS
/-!
# IFC/OpMLab_2: bug soundness, fix correctness, fix soundness

- BS (`bug_soundness`, PROVED, `BS.lean`): on a valid member, the buggy `MLab` lowers both PC
  labels from a hidden PC to `L`, and the PC address, stack, or non-destination register
  difference b names becomes visible.
- FC (`fix_correctness`, PROVED): `IFC.Lib.ssni_smart_correct`, for every input.
- FS (`fix_soundness_refuted`, REFUTED, `FS.lean`), quantified by an exact footprint (`changed`:
  some state runs an `MLab` with its operands present from a PC label other than `L`), a pure
  input condition (`fs_footprint_same`, `fs_footprint_changed`), with `member ⊆ changed`
  (`member_changed`), the factoring lemma `P_iff_Pf_of_Sb_eq_Sf`, and witnesses of collateral
  change and predicate incompleteness in `changed ∖ member`.
-/

namespace IFC.Claims.OpMLab_2

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

end IFC.Claims.OpMLab_2
