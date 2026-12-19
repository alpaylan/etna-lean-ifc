import EtnaLean.IFC.Claims.OpMSize_2.BS
import EtnaLean.IFC.Claims.OpMSize_2.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpMSize_2: the claims

The mutant's `MSize` rule is `≪ TRUE , Lab2 , BOT ≫` (base: new PC label `JOIN LabPC Lab1`): an
`MSize` sets the new PC label to `L`, dropping both the current PC label and the pointer label.

- **BS** (`bug_soundness`, `BS.lean`): PROVED; not vacuous in either case of b
  (`bs_witness_lowPc`, `bs_witness_highPc`).
- **FC** (`fix_correctness`): PROVED, from `IFC.Lib.ssni_smart_correct`, for every input.
- **FS** (`fix_soundness_refuted`, `fix_soundness_false`, `FS.lean`): REFUTED; quantified by the
  exact footprint `changed` (`Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`), with
  `member ⊆ changed` (`member_changed`); outside the footprint P holds (`P_of_not_changed`).
-/

namespace IFC.Claims.OpMSize_2
open IFC Etna Instr Value Atom Pointer Ptr_atom SState Stack

/-! ## FC -/

theorem Sf_rules_eq_default_table : IFC.Sf.rules = default_table := rfl

/-- `Pf` holds for every input: the base table is `default_table`. -/
theorem Pf_holds (x : Input) : Pf x := by
  have h := IFC.Lib.ssni_smart_correct x
  unfold Spec.prop_SSNI_smart at h
  unfold Pf Holds
  rw [Sf_rules_eq_default_table]
  exact h

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

/-! ## Outside the footprint P holds -/

/-- Every failure of P (so every miss of b) lies in `changed`. -/
theorem P_of_not_changed (x : Input) (h : changed x = false) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf x ((Sb_eq_Sf_iff x).2 h)).2 (Pf_holds x)

/-! ## BS is not vacuous -/

/-- Two frames stamped `L`, labelled `L` and `H`, both empty. -/
def bsMem : memory := ⟨[(.L, [.Fr .L [], .Fr .H []])]⟩

/-- Case (A): observable PC, `MSize 0 0` through an `H`-labelled pointer to frame 0 (label `L`)
in st1 and frame 1 (label `H`) in st2. The buggy results hold `0@L` and `0@H` in r0. -/
def bsWitnessLowPc : Input :=
  .Var .L (St [MSize 0 0] bsMem (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .H] (PAtm 0 .L))
    (St [MSize 0 0] bsMem (ST []) [Atm (Vptr (Ptr (1, .L) 0)) .H] (PAtm 0 .L))

theorem bs_witness_lowPc : Valid bsWitnessLowPc ∧ member bsWitnessLowPc = true ∧ ¬ P bsWitnessLowPc :=
  ⟨(by decide : validB bsWitnessLowPc = true), by decide, by unfold P Holds; decide⟩

/-- Case (B): hidden PC, `MSize 0 0`; the states differ in the observable register 1 (`0@L` vs
`1@L`), which the buggy step exposes by lowering the PC to `L`. -/
def bsWitnessHighPc : Input :=
  .Var .L (St [MSize 0 0] bsMem (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vint 0) .L] (PAtm 0 .H))
    (St [MSize 0 0] bsMem (ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vint 1) .L] (PAtm 0 .H))

theorem bs_witness_highPc :
    Valid bsWitnessHighPc ∧ member bsWitnessHighPc = true ∧ ¬ P bsWitnessHighPc :=
  ⟨(by decide : validB bsWitnessHighPc = true), by decide, by unfold P Holds; decide⟩

end IFC.Claims.OpMSize_2
