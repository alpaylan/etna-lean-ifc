import EtnaLean.IFC.Claims.OpWrite_5.BS
import EtnaLean.IFC.Claims.OpWrite_5.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpWrite_5: the claims

The mutant replaces `Write`'s side condition (base `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld`) by `lv ⊑ lf`:
the PC label, the pointer label and the old slot label are no longer checked. Both tables label
the stored atom with the old label `lOld` and keep the PC label.

- **BS** PROVED (`bug_soundness`, `BS.lean`).
- **FC** PROVED, unconditionally (`fix_correctness_all`, from `IFC.Lib.ssni_smart_correct`).
- **FS** REFUTED (`fix_soundness_refuted`: a valid input outside b where the buggy step writes
  through a secret pointer and the base step is stuck). Quantified by the exact footprint `inGap`
  (`FS.lean`), a pure input condition (instruction at the PC, the labels its rule reads, and the
  two side conditions disagreeing): `fs_footprint_eq`, `fs_footprint_ne`; b is inside it
  (`member_inGap`), and so is every `¬ P` input (`notP_inGap`, via the factoring lemma
  `propSSNI_smart_eq_of_Sb_eq_Sf`). Outside b, the footprint has both predicate incompleteness
  (`gap_incomplete`: `¬ P`, a well-formedness failure) and collateral change
  (`gap_collateral`: `P` holds, the bug steps and the base is stuck; `gap_collateral_base`: the
  base steps and the bug is stuck).
-/

namespace IFC.Claims.OpWrite_5
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## BS -/

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x :=
  bug_soundness_thm

/-! ## FC -/

/-- The base table satisfies SSNI_smart on every input. -/
theorem fix_correctness_all : ∀ x, Pf x := by
  intro x
  have e : IFC.Sf.rules = default_table := rfl
  unfold Pf Holds
  rw [e]
  exact ssni_smart_correct x

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => fix_correctness_all x

/-! ## FS: refuted -/

/-- A one-frame memory: block `(0, L)` is a frame labelled `lf` holding `Vint 0 @ lOld`. -/
def oneSlot (lf lOld : Label) : memory := ⟨[(.L, [.Fr lf [Atm (Vint 0) lOld]])]⟩

/-- `Write 0 1` at PC `0 @ L`, memory `oneSlot lf lOld`: register 0 holds `Ptr (0, L) 0 @ lp`,
register 1 `Vint 0 @ lv`. -/
def writeState (lp lv lf lOld : Label) : SState :=
  St [Write 0 1] (oneSlot lf lOld) (.ST []) [Atm (Vptr (Ptr (0, .L) 0)) lp, Atm (Vint 0) lv]
    (PAtm 0 .L)

/-- One state against itself, observer `L`, pointer labelled `H`: the buggy step writes
(`lv = L ⊑ lf = L`); the base step is stuck (`pc ⊔ lp ⊔ lv = H ⋢ L`). b is false: the PC is
observable and both states write through the same pointer. -/
def wFS : Input := .Var .L (writeState .H .L .L .L) (writeState .H .L .L .L)

theorem fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS := by
  unfold Valid; decide

/-! ## FS quantified: the exact footprint `inGap` -/

theorem fs_footprint_eq : ∀ x, Valid x → inGap x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_ne : ∀ x, Valid x → inGap x = true → Sb x ≠ Sf x :=
  fun x _ h he => by rw [(Sb_eq_Sf_iff x).1 he] at h; cases h

/-- Every input on which the bug violates SSNI_smart is in the footprint. -/
theorem notP_inGap : ∀ x, ¬ P x → inGap x = true :=
  fun _ h => inGap_of_not_P fix_correctness_all h

/-- b is inside the footprint (`b ⊆ ¬ r`), through `b ⊆ ¬ P ⊆ ¬ r`. -/
theorem member_inGap : ∀ x, Valid x → member x = true → inGap x = true :=
  fun x hv hb => notP_inGap x (bug_soundness x hv hb)

/-- OUTCOME.md's well-formedness counterexample: observer `M1`, PC `0 @ H`, memory
`{L ↦ [Fr M2 [Vint 0 @ L]], H ↦ [Fr L [Vint 0 @ L]]}`, registers `Ptr (0, L) 0 @ L`,
`Ptr (0, H) 0 @ L`, one stack frame returning to `0 @ L`, instruction `Write 0 1`. The buggy step
stores a low pointer to the `H`-stamped frame into the `L`-stamped frame labelled `M2`
(`L ⊑ M2`); the base step is stuck (`H ⋢ M2 ⊔ L`). -/
def wInc : Input :=
  let st : SState :=
    St [Write 0 1]
      ⟨[(.L, [.Fr .M2 [Atm (Vint 0) .L]]), (.H, [.Fr .L [Atm (Vint 0) .L]])]⟩
      (.ST [SF (PAtm 0 .L) [Atm (Vptr (Ptr (0, .L) 0)) .L] 0 .L])
      [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vptr (Ptr (0, .H) 0)) .L]
      (PAtm 0 .H)
  .Var .M1 st st

/-- Predicate incompleteness in `¬ r ∖ b`: b is false (the frame label `M2 ⋢ M1`), and the
result of the buggy step is not well formed. -/
theorem gap_incomplete : Valid wInc ∧ member wInc = false ∧ inGap wInc = true ∧ ¬ P wInc := by
  refine ⟨by unfold Valid; decide, by decide, by decide, fun h => h ?_⟩
  decide

/-- Collateral change in `¬ r ∖ b` (the buggy step goes through, the base one is stuck): the
steps differ, but the property holds. -/
theorem gap_collateral : Valid wFS ∧ member wFS = false ∧ inGap wFS = true ∧ P wFS := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_5.rules wFS = some true := by decide
  unfold P Holds; rw [h]; decide

/-- The other side of the gap: value `H`, frame `L`, old label `H`. The base step goes through
(`L ⊔ L ⊔ H ⊑ L ⊔ H`); the buggy step is stuck (`H ⋢ L`), so SSNI_smart discards. -/
def wBase : Input := .Var .L (writeState .L .H .L .H) (writeState .L .H .L .H)

theorem gap_collateral_base :
    Valid wBase ∧ member wBase = false ∧ inGap wBase = true ∧
      (Sb wBase).1 = none ∧ (Sf wBase).1 ≠ none ∧ P wBase := by
  refine ⟨by unfold Valid; decide, by decide, by decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_5.rules wBase = none := by decide
  unfold P Holds; rw [h]; decide

end IFC.Claims.OpWrite_5
