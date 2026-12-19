import EtnaLean.IFC.Claims.OpPSetOff_4.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpPSetOff_4: the claims

The mutant's `PSetOff` rule is `≪ TRUE , JOIN Lab1 Lab2 , BOT ≫` (the base: `LabPC` for the new
PC label): after `PSetOff r1 r2 r3`, the PC is labelled `L`, whatever its label was.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r), the factoring `P_of_not_stepChanged` (every failure of P
  lies in ¬r), and witnesses in `¬r ∖ b`: `collateral_witness` (P holds), and
  `miss_witness_alias`, `miss_witness_wf` (P fails).
-/

namespace IFC.Claims.OpPSetOff_4
open IFC Etna Instr Value Atom Pointer Ptr_atom SState

/-! ## FC: fix correctness -/

/-- `Pf` holds everywhere: it is `Spec.prop_SSNI_smart` (`IFC.Sf.rules` is `default_table`). -/
theorem pf_holds (x : Input) : Pf x := by
  have h : IFC.Sf.rules = default_table := rfl
  unfold Pf Etna.Holds
  rw [h]
  exact IFC.Lib.ssni_smart_correct x

/-- **FC, PROVED** (unconditionally; the hypotheses are unused). -/
theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

/-! ## Factoring: P reads the table only through S -/

theorem P_iff_Pf_of_Sb_eq_Sf {x : Input} (h : Sb x = Sf x) : P x ↔ Pf x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [P, Pf, propSSNI_smart, h.1, h.2]

/-- Outside the footprint P holds, so every failure of P is in ¬r. -/
theorem P_of_not_stepChanged (x : Input) (h : stepChanged x = false) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf (footprint_eq x h)).2 (pf_holds x)

/-! ## Witnesses -/

/-- A pointer labelled `L` to frame `(f, L)` (not allocated), offset 0. -/
def ptrL (f : Int) : Atom := Atm (Vptr (Ptr (f, .L) 0)) .L

/-- `PSetOff 0 1 0` at PC `(0, pcl)`, registers `r0 = p`, `r1 = Vint k @ L`, empty memory and
stack. -/
def wState (pcl : Label) (p : Atom) (k : Int) : SState :=
  St [PSetOff 0 1 0] (Memory.empty Atom) (.ST []) [p, Atm (Vint k) .L] (PAtm 0 pcl)

/-- A member (BS is not vacuous): observer `L`, hidden PC `H`, register 1 (not r3 = 0) differs. -/
def bsWitness : Input := .Var .L (wState .H (ptrL 0) 0) (wState .H (ptrL 0) 1)

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at `PSetOff 0 1 0` from a hidden PC `(0, H)`. Not a member
(nothing varies); the buggy new PC is `(1, L)`, the base one `(1, H)`. -/
def fsWitness : Input := .Var .L (wState .H (ptrL 0) 0) (wState .H (ptrL 0) 0)

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

/-- A predicate miss of OUTCOME.md's kind (1): r3 = r1 = 0, and the only register difference is
at r3 (pointers to frames `(0, L)` vs `(1, L)`), so `member` rejects it. The step overwrites r0
with the same offset into the two different frames, labelled `L`, and the lowered PC exposes it. -/
def missWitnessAlias : Input := .Var .L (wState .H (ptrL 0) 0) (wState .H (ptrL 1) 0)

theorem miss_witness_alias :
    Valid missWitnessAlias ∧ member missWitnessAlias = false ∧
      stepChanged missWitnessAlias = true ∧ ¬ P missWitnessAlias := by
  unfold Valid P Holds; decide

/-- A state whose register `r0` is a pointer labelled `L` to the one frame (stamp `M1`, label
`M1`, empty), at `PSetOff 0 1 0` from PC `(0, pcl)`. -/
def wfState (pcl : Label) : SState :=
  St [PSetOff 0 1 0] ⟨[(.M1, [.Fr .M1 []])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .M1) 0)) .L, Atm (Vint 0) .L] (PAtm 0 pcl)

/-- A predicate miss of OUTCOME.md's kind (2): observer `L`, PC `(0, M1)`, the two states equal,
so `member` rejects it. The buggy step lowers the PC to `L`, so `r0` becomes a root at a label
that a frame stamped `M1` does not flow to: the result is ill formed. -/
def missWitnessWf : Input := .Var .L (wfState .M1) (wfState .M1)

theorem miss_witness_wf :
    Valid missWitnessWf ∧ member missWitnessWf = false ∧ stepChanged missWitnessWf = true ∧
      ¬ P missWitnessWf := by
  unfold Valid P Holds; decide

end IFC.Claims.OpPSetOff_4
