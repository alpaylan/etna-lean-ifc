import EtnaLean.IFC.Claims.OpBNZ_3.Step
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpBNZ_3: fix soundness

FS is refuted (`fix_soundness_refuted`): a `BNZ` on a secret register from an observable PC, run
against itself, is not a member, but the buggy step keeps PC label `L` where the base raises it to
`H`. Quantified by an exact footprint, a pure input condition: ¬r = `changed` (some state's
instruction is `BNZ n r` through an integer register at label `k` with `k ⋢ pc_lab`, so that the
base PC label `k ⊔ pc_lab` is not the buggy `pc_lab`): `Sb x = Sf x ↔ changed x = false`
(`Sb_eq_Sf_iff`). b ⊆ ¬r (`member_changed`). P reads the table only through S
(`P_iff_Pf_of_Sb_eq_Sf`).
-/

namespace IFC.Claims.OpBNZ_3
open IFC Etna Instr Value Atom Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `BNZ 1 0` from PC `0@L` on register `0 = 0@H`, observed at `L`. -/
def fsWitnessState : SState :=
  St [BNZ 1 0] (Memory.empty Atom) (ST []) [Atm (Vint 0) .H] (PAtm 0 .L)

/-- The state against itself: not a member (equal states agree on the branch), but the buggy
step keeps PC label `L` and the base step raises it to `H`. -/
def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

/-! ## FS quantified: the exact footprint -/

/-- The state's instruction is `BNZ n r`, register `r` holds an integer at label `k`, and `k`
does not flow to the PC label: the base new PC label `k ⊔ pc_lab` differs from the buggy
`pc_lab`. -/
def bnzRaisesPC (st : SState) : Bool :=
  match bnzRegister st with
  | some (_, _, k) => !flows k (pc_lab (st_pc st))
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => bnzRaisesPC st1 || bnzRaisesPC st2

theorem join_eq_right_iff (a b : Label) : join a b = b ↔ flows a b = true := by
  cases a <;> cases b <;> decide

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpBNZ_3.rules st = fstep IFC.Sf.rules st ↔ bnzRaisesPC st = false := by
  cases h : bnzRegister st with
  | none => simp [bnzRaisesPC, h, fstep_Sb_eq_Sf_of_bnzRegister_none h]
  | some b =>
    obtain ⟨n, m, k⟩ := b
    obtain ⟨ra, hi, hr⟩ := bnzRegister_eq_some h
    obtain ⟨im, μ, σ, r, ⟨pj, LPC⟩⟩ := st
    rw [fstep_bnz_Sb hi hr, fstep_bnz_Sf hi hr]
    simp only [bnzRaisesPC, h, st_pc, pc_lab, Option.some.injEq, SState.St.injEq,
      Ptr_atom.PAtm.injEq, true_and, Bool.not_eq_false']
    rw [eq_comm, join_eq_right_iff]

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → ¬ changed x = false → Sb x ≠ Sf x :=
  fun x _ h he => h ((Sb_eq_Sf_iff x).1 he)

/-- b ⊆ ¬r: a member's first state is on the changed branch (the secret register label cannot
flow to the observable PC label). -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member, Bool.and_eq_true] at hm
  obtain ⟨hlow, hm⟩ := hm
  simp only [is_low_SState, isLow] at hlow
  split at hm
  · rename_i n ra hi
    simp only [Bool.and_eq_true] at hm
    obtain ⟨_, hs⟩ := hm
    unfold secretBranchDiffers at hs
    split at hs
    · rename_i m1 k _ _ h1 _
      simp only [Bool.and_eq_true, isHigh, isLow, Bool.not_eq_true'] at hs
      obtain ⟨hhigh, _⟩ := hs
      have hr1 : registerContent (st_regs st1) ra = some (Atm (Vint m1) k) := by
        unfold intReg at h1
        split at h1
        · cases h1; assumption
        · cases h1
      have hb : bnzRegister st1 = some (n, m1, k) := by
        simp only [bnzRegister, hi, hr1]
      have hk : flows k (pc_lab (st_pc st1)) = false := by
        cases hf : flows k (pc_lab (st_pc st1))
        · rfl
        · rw [IFC.Lib.flows_trans hf hlow] at hhigh; cases hhigh
      simp [changed, bnzRaisesPC, hb, hk]
    · cases hs
  · cases hm

/-- `propSSNI_smart` reads the table only through the steps of the two states. -/
theorem propSSNI_smart_eq_of_steps_eq {t t' : table} {lab : Label} {st1 st2 : SState}
    (h1 : fstep t st1 = fstep t' st1) (h2 : fstep t st2 = fstep t' st2) :
    propSSNI_smart t (.Var lab st1 st2) = propSSNI_smart t' (.Var lab st1 st2) := by
  simp only [propSSNI_smart, h1, h2]

/-- Factoring: P reads the input only through S, so on the same outputs P is Pf. -/
theorem P_iff_Pf_of_Sb_eq_Sf (x : Input) (h : Sb x = Sf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart_eq_of_steps_eq h.1 h.2]

/-- Collateral change in `changed ∖ member`: `fsWitness` changes the output, and P holds. -/
theorem collateral_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ changed fsWitness = true ∧
      propSSNI_smart IFC.Sb_OpBNZ_3.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

end IFC.Claims.OpBNZ_3
