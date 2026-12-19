import EtnaLean.IFC.Claims.OpMLab_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpMLab_1: the claims

The mutant's `MLab` rule is `≪ TRUE , BOT , LabPC ≫` (the base: `Lab1`, the pointer's label, for
the result label): the label of a frame, read through a pointer, is labelled `L`, whatever the
pointer's label.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r) and collateral witnesses in `¬r ∖ b` (P holds):
  `collateral_witness` (equal frame labels, low PC) and `collateral_high_pc_witness` (high PC).
-/

namespace IFC.Claims.OpMLab_1
open IFC Etna Instr Value Atom Ptr_atom Pointer SState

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

/-! ## Witnesses -/

/-- Two frames at stamp `H`, labelled `L` (index 0) and `H` (index 1). -/
def mem2 : memory := ⟨[(.H, [.Fr .L [], .Fr .H []])]⟩

/-- `MLab 0 0` at PC `0` with label `pc`, memory `μ`, empty stack, and `r0` a pointer to frame
`(i, H)` labelled `K`. -/
def wState (μ : memory) (i : Int) (K pc : Label) : SState :=
  St [MLab 0 0] μ (.ST []) [Atm (Vptr (Ptr (i, .H) 0)) K] (PAtm 0 pc)

/-- A member (BS is not vacuous): the hidden pointer points to the `L` frame in one state and
to the `H` frame in the other; the buggy results `Vlab L @ L` and `Vlab H @ L` differ. -/
def bsWitness : Input := .Var .L (wState mem2 0 .H .L) (wState mem2 1 .H .L)

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states reading a frame through a pointer labelled `H`. Not a member
(the frame labels agree); the buggy result is labelled `L`, the base result `H`. -/
def fsWitness : Input := .Var .L (wState mem2 0 .H .L) (wState mem2 0 .H .L)

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

/-- A second collateral change, at a high PC: the pointers point to frames with different labels
(as in `bsWitness`), but the PC is `H`, so `member` rejects it and P holds. -/
def highPcWitness : Input := .Var .L (wState mem2 0 .H .H) (wState mem2 1 .H .H)

theorem collateral_high_pc_witness :
    Valid highPcWitness ∧ member highPcWitness = false ∧ stepChanged highPcWitness = true ∧
      P highPcWitness := by
  unfold Valid P Holds; decide

end IFC.Claims.OpMLab_1
