import EtnaLean.IFC.Claims.OpNop_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpNop_1: the claims

The mutant's `Nop` rule is `≪ TRUE , __ , BOT ≫` (the base: `≪ TRUE , __ , LabPC ≫`): a `Nop`
lowers the PC label to `L` instead of keeping it.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r) and witnesses in `¬r ∖ b`: `collateral_witness` (P holds)
  and `miss_witness_lowPc`, `miss_witness_highPc` (P fails through `well_formed`).
-/

namespace IFC.Claims.OpNop_1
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

/-! ## Witnesses -/

/-- A single `Nop` at PC `0` labelled `pcl`, with memory `μ`, registers `regs` and empty stack. -/
def wState (μ : memory) (regs : regSet) (pcl : Label) : SState :=
  St [Nop] μ (.ST []) regs (PAtm 0 pcl)

/-- A member (BS is not vacuous): PC `H`, observer `L`, one `L` register holding `0` vs `1`. -/
def bsWitness : Input :=
  .Var .L (wState (Memory.empty Atom) [Atm (Vint 0) .L] .H)
    (wState (Memory.empty Atom) [Atm (Vint 1) .L] .H)

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at a `Nop` under PC `H`, no registers. Not a member (nothing
differs); the buggy step labels the new PC `L`, the base step `H`. -/
def fsWitness : Input :=
  .Var .L (wState (Memory.empty Atom) [] .H) (wState (Memory.empty Atom) [] .H)

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there. -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

/-- A memory with one empty frame stamped `M1`, and a register file whose only register is an
`L`-labelled pointer to it. Well formed under a PC that flows only to `M1` and `H` (or only to
`H`); ill formed once the PC is `L`, since the pointer is then a root at `L`. -/
def missMem : memory := ⟨[(.M1, [.Fr .M1 []])]⟩
def missRegs : regSet := [Atm (Vptr (Ptr (0, .M1) 0)) .L]

/-- A predicate miss (OUTCOME.md's gap, PC low at the observer but not `L`): PC `M1`, observer
`H`, equal states. `member` rejects it (the PC is observable), but the buggy step's result is
not well formed. -/
def missWitnessLowPc : Input :=
  .Var .H (wState missMem missRegs .M1) (wState missMem missRegs .M1)

theorem miss_witness_lowPc :
    Valid missWitnessLowPc ∧ member missWitnessLowPc = false ∧
      stepChanged missWitnessLowPc = true ∧ ¬ P missWitnessLowPc := by
  unfold Valid P Holds; decide

/-- A predicate miss (OUTCOME.md's gap, high PC with equal visible parts): PC `H`, observer `L`,
equal states. `member` rejects it (nothing differs), but the buggy step's results are not well
formed. -/
def missWitnessHighPc : Input :=
  .Var .L (wState missMem missRegs .H) (wState missMem missRegs .H)

theorem miss_witness_highPc :
    Valid missWitnessHighPc ∧ member missWitnessHighPc = false ∧
      stepChanged missWitnessHighPc = true ∧ ¬ P missWitnessHighPc := by
  unfold Valid P Holds; decide

end IFC.Claims.OpNop_1
