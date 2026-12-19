import EtnaLean.IFC.Claims.OpAlloc_2.BugSoundness
import EtnaLean.IFC.Claims.OpAlloc_2.FixSoundness
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpAlloc_2: the claims

- **BS** (`claim_BS`, PROVED): `bug_soundness` (`BugSoundness.lean`); non-vacuous
  (`bs_witness`: a valid input in b, on which SSNI_smart answers `some false`).
- **FC** (`claim_FC`, PROVED, unconditional): `Pf` holds on every input, by
  `IFC.Lib.ssni_smart_correct` (`IFC.Sf.rules` is `default_table` by `rfl`).
- **FS** (`claim_FS_refuted`, REFUTED): `fs_witness` (`FixSoundness.lean`). Quantified by the
  exact footprint `allocLabelUnchanged` (`claim_FS_footprint_eq`, `claim_FS_footprint_ne`), with
  `member ⊆ ¬ allocLabelUnchanged` (`claim_member_in_changed`).
-/

namespace IFC.Claims.OpAlloc_2
open IFC Instr Value Atom Ptr_atom SState

theorem claim_BS : ∀ x, Valid x → member x = true → ¬ P x := bug_soundness

/-- `Pf` holds on every input. -/
theorem Pf_all (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem claim_FC : ∀ x, Valid x → member x = true → Pf x := fun x _ _ => Pf_all x

theorem claim_FS_refuted : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fs_witness.2.2.1 (h fsWitness fs_witness.1 fs_witness.2.1)

theorem claim_FS_footprint_eq : ∀ x, Valid x → allocLabelUnchanged x → Sb x = Sf x :=
  fix_soundness_footprint

theorem claim_FS_footprint_ne : ∀ x, Valid x → ¬ allocLabelUnchanged x → Sb x ≠ Sf x :=
  fix_changes_off_footprint

theorem claim_member_in_changed : ∀ x, member x = true → ¬ allocLabelUnchanged x :=
  changed_of_member

/-! ## BS is not vacuous -/

/-- A low-PC `Alloc` with an `L` size and an `H` frame-label register, against itself at
observer `L`. -/
def bsWitnessState : SState :=
  St [Alloc 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .L, Atm (Vlab .L) .H] (PAtm 0 .L)

def bsWitness : Input := .Var .L bsWitnessState bsWitnessState

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧
    propSSNI_smart IFC.Sb_OpAlloc_2.rules bsWitness = some false := by
  refine ⟨by simp only [Valid]; decide, by decide, by decide⟩

end IFC.Claims.OpAlloc_2
