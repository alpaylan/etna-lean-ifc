import EtnaLean.IFC.Claims.OpLab_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpLab_1: the claims

The mutant's `Lab` rule is `≪ TRUE , BOT , BOT ≫` (the base: `LabPC` for the PC result label):
after a `Lab` the PC is labelled `L`, whatever its label was.

- **BS, PROVED** (`bug_soundness`, `BS.lean`): `Valid x → member x = true → ¬ P x`; not vacuous
  (`bs_witness`).
- **FC, PROVED** (`fix_correctness`): `Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct`
  (`IFC.Sf.rules = default_table` by `rfl`).
- **FS, REFUTED** (`fix_soundness_refuted`, `fix_soundness_false`), quantified by the exact
  footprint `stepChanged` (`FS.lean`: `footprint_eq`, `footprint_ne`), a pure input condition,
  with `member_stepChanged` (b ⊆ ¬r) and witnesses in `¬r ∖ b`: `collateral_witness` (P holds),
  `miss_wf_witness` and `miss_instr_witness` (P fails).
-/

namespace IFC.Claims.OpLab_1
open IFC Etna Instr Value Atom Ptr_atom SState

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

/-- The single instruction `Lab 0 0` at PC `0` with label `l`, registers `regs`, empty memory
and stack. -/
def wState (l : Label) (regs : regSet) : SState :=
  St [Lab 0 0] (Memory.empty Atom) (.ST []) regs (PAtm 0 l)

/-- A member (BS is not vacuous): at a high PC, r0 is labelled `L` in st1 and `H` in st2; the
buggy step writes the two labels to r0 at an observable PC. -/
def bsWitness : Input :=
  .Var .L (wState .H [Atm (Vint 0) .L]) (wState .H [Atm (Vint 0) .H])

theorem bs_witness : Valid bsWitness ∧ member bsWitness = true ∧ ¬ P bsWitness := by
  unfold Valid P Holds; decide

/-- FS refuted: two equal states at `Lab 0 0` with PC label `H`. Not a member (nothing differs);
the buggy new PC is labelled `L`, the base one `H`. -/
def fsWitness : Input :=
  .Var .L (wState .H [Atm (Vint 0) .L]) (wState .H [Atm (Vint 0) .L])

theorem fix_soundness_refuted :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness := by
  unfold Valid; decide

/-- FS as written is false. -/
theorem fix_soundness_false : ¬ ∀ x, Valid x → member x = false → Sb x = Sf x :=
  fun h => fix_soundness_refuted.2.2 (h _ fix_soundness_refuted.1 fix_soundness_refuted.2.1)

/-- `fsWitness` is a collateral change: the outputs differ, but P holds there (the two equal
results are indistinguishable and well formed). -/
theorem collateral_witness : stepChanged fsWitness = true ∧ P fsWitness := by
  unfold P Holds; decide

/-- A predicate miss through well-formedness (OUTCOME.md's (a)): at PC `M1`, observable at `H`,
r0 is an `L` pointer to a frame stamped `M1`. Lowering the PC to `L` makes r0 a root at observer
level `L`, where the stamp `M1` is not allowed. -/
def missWfState : SState :=
  St [Lab 0 1] ⟨[(.M1, [.Fr .L []])]⟩ (.ST []) [Atm (Vptr (.Ptr (0, .M1) 0)) .L, Atm (Vint 0) .L]
    (PAtm 0 .M1)

def missWfWitness : Input := .Var .H missWfState missWfState

theorem miss_wf_witness :
    Valid missWfWitness ∧ member missWfWitness = false ∧ stepChanged missWfWitness = true ∧
      ¬ P missWfWitness := by
  unfold Valid P Holds; decide

/-- A predicate miss through different instructions (OUTCOME.md's (b)): at high PCs, st1 runs
`Lab 0 0` at address 0, st2 runs `Lab 0 1` at address 1; both results are at observable PCs
with different addresses. -/
def missInstrWitness : Input :=
  .Var .L (St [Lab 0 0, Lab 0 1] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .L, Atm (Vint 0) .L]
      (PAtm 0 .H))
    (St [Lab 0 0, Lab 0 1] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .L, Atm (Vint 0) .L]
      (PAtm 1 .H))

theorem miss_instr_witness :
    Valid missInstrWitness ∧ member missInstrWitness = false ∧
      stepChanged missInstrWitness = true ∧ ¬ P missInstrWitness := by
  unfold Valid P Holds; decide

end IFC.Claims.OpLab_1
