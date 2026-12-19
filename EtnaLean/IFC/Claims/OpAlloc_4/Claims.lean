import EtnaLean.IFC.Claims.OpAlloc_4.BS
import EtnaLean.IFC.Claims.OpAlloc_4.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpAlloc_4: the claims

- **BS** (`claim_BS`, PROVED): `bug_soundness` (`BS.lean`); non-vacuous (`bs_witness`: a valid
  input in b, on which SSNI_smart answers `some false`).
- **FC** (`claim_FC`, PROVED, unconditional): `Pf` holds on every input, by
  `IFC.Lib.ssni_smart_correct` (`IFC.Sf.rules` is `default_table` by `rfl`).
- **FS** (`claim_FS_refuted`, REFUTED): `fs_witness` (`FS.lean`). Quantified by the exact
  footprint `allocPcUnchanged` (`claim_FS_footprint_eq`, `claim_FS_footprint_ne`), with
  `member ⊆ ¬ allocPcUnchanged` (`claim_member_in_changed`); `¬ allocPcUnchanged ∖ b` holds
  both collateral change (`fs_witness`) and predicate incompleteness (`miss_witness`).
-/

namespace IFC.Claims.OpAlloc_4
open IFC Instr Value Atom Ptr_atom SState

theorem claim_BS : ∀ x, Valid x → member x = true → ¬ P x := bug_soundness

/-- `Pf` holds on every input. -/
theorem Pf_all (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem claim_FC : ∀ x, Valid x → member x = true → Pf x := fun x _ _ => Pf_all x

theorem claim_FS_refuted : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fs_witness.2.2.1 (h fsWitness fs_witness.1 fs_witness.2.1)

theorem claim_FS_footprint_eq : ∀ x, Valid x → allocPcUnchanged x → Sb x = Sf x :=
  fix_soundness_footprint

theorem claim_FS_footprint_ne : ∀ x, Valid x → ¬ allocPcUnchanged x → Sb x ≠ Sf x :=
  fix_changes_off_footprint

theorem claim_member_in_changed : ∀ x, member x = true → ¬ allocPcUnchanged x :=
  changed_of_member

/-! ## BS is not vacuous -/

/-- A high-PC `Alloc` with low operands, against itself at observer `L`: the buggy step lowers
the PC to `bot`, and the new frame, stamped `H`, is reachable at `L` through a `L` pointer. -/
def bsWitnessState : SState :=
  St [Alloc 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .L, Atm (Vlab .L) .L] (PAtm 0 .H)

def bsWitness : Input := .Var .L bsWitnessState bsWitnessState

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧
    propSSNI_smart IFC.Sb_OpAlloc_4.rules bsWitness = some false := by
  refine ⟨by simp only [Valid]; decide, by decide, by decide⟩

end IFC.Claims.OpAlloc_4
