import EtnaLean.IFC.Claims.OpStore_3.BS
import EtnaLean.IFC.Claims.OpStore_3.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpStore_3: the claims

- **BS** (PROVED): `bug_soundness` (`BS.lean`); b is not vacuous (`member_nonvacuous`).
- **FC** (PROVED, unconditional): `fix_correctness`, from `IFC.Lib.ssni_smart_correct`.
- **FS** (REFUTED): `fix_soundness_refuted` (`FS.lean`); quantified by the exact footprint
  `storeFootprint` (`fix_soundness_footprint`), with b inside its complement
  (`member_not_footprint`).
-/

namespace IFC.Claims.OpStore_3
open IFC Etna IFC.Lib Value Atom Pointer Ptr_atom SState Instr Variation

theorem Sf_rules_eq_default_table : Sf.rules = default_table := rfl

/-- P under the base table holds on every input. -/
theorem Pf_holds (x : Input) : Pf x := by
  have h := ssni_smart_correct x
  unfold Spec.prop_SSNI_smart at h
  unfold Pf Holds
  rw [Sf_rules_eq_default_table]
  exact h

/-- **Fix correctness.** -/
theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

/-- b lies inside the complement of the footprint: on a valid member, P fails under the buggy
table (BS) and holds under the base table (FC), and P reads the input only through S. -/
theorem member_not_footprint : ∀ x, Valid x → member x = true → storeFootprint x = false := by
  intro x hv hm
  cases hr : storeFootprint x with
  | false => rfl
  | true =>
    exact absurd ((P_iff_Pf_of_step_eq (stepSb_eq_of_footprint x hr)).2 (Pf_holds x))
      (bug_soundness x hv hm)

/-- Every failure of P lies outside the footprint (on the footprint P agrees with Pf, which
holds), so any incompleteness of b would sit in the complement of the footprint, outside b. -/
theorem not_footprint_of_not_P : ∀ x, ¬ P x → storeFootprint x = false := by
  intro x hP
  cases hr : storeFootprint x with
  | false => rfl
  | true => exact absurd ((P_iff_Pf_of_step_eq (stepSb_eq_of_footprint x hr)).2 (Pf_holds x)) hP

/-- A valid member: observer and PC `L`, `Store 0 1` of `Vint 1 @ L` through a pointer labelled
`H` that targets cell 0 in the first state and cell 1 in the second, of the same frame (stamp and
label `L`, both cells `Vint 0 @ L`). -/
def bsWitness : Input :=
  let st (k : Int) := St [Store 0 1] ⟨[(.L, [.Fr .L [Atm (Vint 0) .L, Atm (Vint 0) .L]])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .L) k)) .H, Atm (Vint 1) .L] (PAtm 0 .L)
  .Var .L (st 0) (st 1)

/-- b is not vacuous: it has a valid member (on which P fails, by `bug_soundness`). -/
theorem member_nonvacuous : Valid bsWitness ∧ member bsWitness = true :=
  ⟨by unfold Valid; decide, by decide⟩

theorem bsWitness_propSSNI : propSSNI_smart Sb_OpStore_3.rules bsWitness = some false := by
  decide

end IFC.Claims.OpStore_3
