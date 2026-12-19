import EtnaLean.IFC.Claims.OpBNZ_3.BS
import EtnaLean.IFC.Claims.OpBNZ_3.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBNZ_3: bug soundness, fix correctness, fix soundness

- BS (`bug_soundness`, PROVED, `BS.lean`): on a valid member, the buggy `BNZ` keeps both PC labels
  observable while the two states branch to different targets, so `indist` of the results fails
  on PC equality.
- FC (`fix_correctness`, PROVED): `IFC.Lib.ssni_smart_correct`, for every input.
- FS (`fix_soundness_refuted`, REFUTED, `FS.lean`), quantified by an exact footprint (`changed`:
  some state's instruction is `BNZ n r` through an integer register whose label `k` does not flow
  to the PC label), a pure input condition (`fs_footprint_same`, `fs_footprint_changed`), with
  `member ⊆ changed` (`member_changed`). P reads the table only through S
  (`P_iff_Pf_of_Sb_eq_Sf`), so outside the footprint P holds (`P_of_not_changed`). Inside
  `changed ∖ member` there is collateral change (`collateral_witness`: S changes, P holds).
-/

namespace IFC.Claims.OpBNZ_3
open IFC Etna

/-! ## FC -/

/-- `Pf` holds for every input: the base table is `default_table`. -/
theorem Pf_holds (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

/-! ## FS quantified: outside the footprint P holds -/

/-- Outside the footprint P holds, so every failure of P lies in `changed`. -/
theorem P_of_not_changed (x : Input) (h : changed x = false) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf x ((Sb_eq_Sf_iff x).2 h)).2 (Pf_holds x)

end IFC.Claims.OpBNZ_3
