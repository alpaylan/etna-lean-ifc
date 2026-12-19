import EtnaLean.IFC.Claims.OpMSize_3.BS
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpMSize_3: fix soundness

FS is refuted (`fix_soundness_refuted`): an `MSize` through a secret pointer from an observable
PC, run against itself, is not a member (the two frames are the same frame), but the buggy step
keeps PC label `L` where the base raises it to `H`. Quantified by an exact footprint, a pure input
condition: ¬r = `changed` (some state's instruction is `MSize ra rb`, `ra` holds a pointer at
label `k` to an existing frame, `rb` exists, and `k ⋢ pc_lab`, so that the base PC label
`pc_lab ⊔ k` is not the buggy `pc_lab`): `Sb x = Sf x ↔ changed x = false` (`Sb_eq_Sf_iff`).
b ⊆ ¬r (`member_changed`). P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`).
-/

namespace IFC.Claims.OpMSize_3
open IFC Etna IFC.Lib Instr Value Atom Ptr_atom SState Stack

/-! ## FS: refuted -/

/-- `MSize 0 0` from PC `0@L`, register `0` a pointer at `H` to the empty frame `(0, L)` of
label `L`. -/
def fsWitnessState : SState :=
  St [MSize 0 0] ⟨[(.L, [.Fr .L []])]⟩ (ST []) [Atm (Vptr (.Ptr (0, .L) 0)) .H] (PAtm 0 .L)

/-- The state against itself, observed at `L`: not a member (both pointers name the same frame),
but the buggy step keeps PC label `L` and the base step raises it to `H`. -/
def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide⟩

/-! ## FS quantified: the exact footprint -/

/-- The state's `MSize ra rb` steps (pointer in `ra` at label `k` to an existing frame, `rb`
exists), and `k` does not flow to the PC label: the base new PC label `pc_lab ⊔ k` differs from
the buggy `pc_lab`. -/
def msizeRaisesPC (st : SState) : Bool :=
  match msizePointer st with
  | some (rb, _, k, _) => regExists st rb && !flows k (pc_lab (st_pc st))
  | none => false

/-- The footprint's complement (¬r): some state of the input is on the changed branch. -/
def changed : Input → Bool
  | .Var _ st1 st2 => msizeRaisesPC st1 || msizeRaisesPC st2

theorem join_eq_left_iff (a b : Label) : join a b = a ↔ flows b a = true := by
  cases a <;> cases b <;> decide

/-- A register that can be updated exists. -/
theorem regExists_of_registerUpdate {st : SState} {rb : regId} {a : Atom} {r' : regSet}
    (h : registerUpdate (st_regs st) rb a = some r') : regExists st rb = true := by
  obtain ⟨h0, hlt, -⟩ := update_list_Z_some h
  obtain ⟨a', ha'⟩ := (nth_error_Z_some_iff (l := st_regs st) (n := rb)).2 ⟨h0, by omega⟩
  simp only [regExists, registerContent, ha', Option.isSome_some]

theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpMSize_3.rules st = fstep IFC.Sf.rules st ↔ msizeRaisesPC st = false := by
  cases h : msizePointer st with
  | none => simp [msizeRaisesPC, h, fstep_Sb_eq_Sf_of_msizePointer_none h]
  | some b =>
    obtain ⟨rb, p, k, c⟩ := b
    obtain ⟨ra, hi, hr, hc⟩ := msizePointer_eq_some h
    obtain ⟨n, hn⟩ := msize_of_mlab hc
    cases hex : regExists st rb with
    | true =>
      obtain ⟨r', hu, -⟩ := registerUpdate_of_regExists (Atm (Vint n) c) hex
      obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
      rw [fstep_msize_Sb hi hr hc, fstep_msize_Sf hi hr hc]
      simp only [st_regs, st_mem] at hu hn
      simp only [msizeResult, hn, hu, Option.bind_some, msizeRaisesPC, h, hex, st_pc, pc_lab,
        Bool.true_and, Option.some.injEq, SState.St.injEq, Ptr_atom.PAtm.injEq, true_and,
        Bool.not_eq_false']
      rw [eq_comm, join_eq_left_iff]
    | false =>
      have hu : registerUpdate (st_regs st) rb (Atm (Vint n) c) = none := by
        cases hu : registerUpdate (st_regs st) rb (Atm (Vint n) c) with
        | none => rfl
        | some r' => rw [regExists_of_registerUpdate hu] at hex; cases hex
      obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
      rw [fstep_msize_Sb hi hr hc, fstep_msize_Sf hi hr hc]
      simp only [st_regs, st_mem] at hu hn
      simp only [msizeResult, hn, hu, Option.bind_some, Option.bind_none, msizeRaisesPC, h, hex,
        Bool.false_and]

theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ changed x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, changed, Prod.mk.injEq, fstep_Sb_eq_Sf_iff, Bool.or_eq_false_iff]

theorem fs_footprint_same : ∀ x, Valid x → changed x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_changed : ∀ x, Valid x → ¬ changed x = false → Sb x ≠ Sf x :=
  fun x _ h he => h ((Sb_eq_Sf_iff x).1 he)

/-- b ⊆ ¬r: a member's first state is on the changed branch (the secret pointer label cannot
flow to the observable PC label). Valid is not needed. -/
theorem member_changed : ∀ x, member x = true → changed x = true := by
  rintro ⟨lab, st1, st2⟩ hm
  simp only [member, secretPtrMSize] at hm
  split at hm
  · rename_i ra rb hi
    split at hm
    · rename_i p1 k1 p2 k2 hp1 hp2
      simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨⟨⟨hlow, hhigh⟩, hex1⟩, -⟩, hfd⟩ := hm
      unfold framesDistinguishable at hfd
      split at hfd
      · rename_i c1 c2 n1 n2 hc1 hc2 hn1 hn2
        have hr1 := ptrIn_eq_some hp1
        have hb : msizePointer st1 = some (rb, p1, k1, c1) := by
          simp only [msizePointer, hi, hr1, hc1]
        have hk : flows k1 (pc_lab (st_pc st1)) = false := by
          simp only [is_low_SState, isLow] at hlow
          simp only [isHigh, isLow, Bool.not_eq_true'] at hhigh
          cases hf : flows k1 (pc_lab (st_pc st1))
          · rfl
          · rw [flows_trans hf hlow] at hhigh; cases hhigh
        simp [changed, msizeRaisesPC, hb, hex1, hk]
      · cases hfd
    · cases hm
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
      propSSNI_smart IFC.Sb_OpMSize_3.rules fsWitness = some true :=
  ⟨(by decide : validB fsWitness = true), by decide, by decide, by decide⟩

end IFC.Claims.OpMSize_3
