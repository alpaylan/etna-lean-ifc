import EtnaLean.IFC.Claims.OpJump_2.BS
import EtnaLean.IFC.Claims.OpJump_2.FS
/-!
# IFC/OpJump_2: bug soundness, fix correctness, fix soundness

- BS (`bug_soundness`, PROVED, `BS.lean`): on a valid member, both states run the same `Jump`
  from the same observable PC; the buggy rule keeps the PC label, so the results have observable
  PCs with different addresses and are distinguishable.
- FC (`fix_correctness`, PROVED): `IFC.Lib.ssni_smart_correct`, for every input.
- FS (`fix_soundness_refuted`, REFUTED, `FS.lean`), quantified by an exact footprint (`changed`:
  some state runs `Jump` through an integer register whose label does not flow to its PC label),
  a pure input condition (`fs_footprint_same`, `fs_footprint_changed`), with `member ⊆ changed`
  (`member_changed`), the factoring lemma `P_iff_Pf_of_Sb_eq_Sf`, and a witness of collateral
  change in `changed ∖ member`.
-/

namespace IFC.Claims.OpJump_2

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

end IFC.Claims.OpJump_2
