import EtnaLean.IFC.Claims.OpWrite_11.BS
import EtnaLean.IFC.Claims.OpWrite_11.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpWrite_11: the claims

The mutant sets `Write`'s result PC label to `BOT` (= `L`) instead of keeping the PC label
(`LabPC`); side condition and stored label are unchanged.

- **BS** PROVED (`bug_soundness`, `BS.lean`).
- **FC** PROVED, unconditionally (`fix_correctness_all`, from `IFC.Lib.ssni_smart_correct`).
- **FS** REFUTED (`fix_soundness_refuted`: one state against itself, a hidden-PC `Write`; the
  buggy step lowers the PC label, the base one does not). Quantified by the exact footprint
  `inFootprint` (`FS.lean`), a pure input condition (an enabled `Write` at a non-`L` PC label in
  either state): `fs_footprint_eq`, `fs_footprint_ne`. b is inside it (`member_inFootprint`), and
  so is every `¬ P` input (`notP_inFootprint`, via the factoring lemma
  `propSSNI_smart_eq_of_Sb_eq_Sf`). Outside b the footprint has both predicate incompleteness
  (`gap_incomplete`: `¬ P`) and collateral change (`gap_collateral`: `P` holds).
-/

namespace IFC.Claims.OpWrite_11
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

/-- One frame at block `(0, L)`, labelled `H`, holding `Vint 0 @ H`. -/
def oneFrame : memory := ⟨[(.L, [.Fr .H [Atm (Vint 0) .H]])]⟩

/-- `Write 0 0` at PC `0 @ H` with registers `regs`, the frame `oneFrame`, an empty stack. -/
def hiddenWrite (regs : regSet) : SState :=
  St [Write 0 0] oneFrame (.ST []) regs (PAtm 0 .H)

/-- Observer `L`, one state against itself; register 0 holds `Ptr (0, L) 0 @ L`. The write is
enabled (`H ⊔ L ⊔ L ⊑ H ⊔ H`); the buggy step goes to PC `1 @ L`, the base one to `1 @ H`. -/
def wFS : Input :=
  .Var .L (hiddenWrite [Atm (Vptr (Ptr (0, .L) 0)) .L]) (hiddenWrite [Atm (Vptr (Ptr (0, .L) 0)) .L])

theorem fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS := by
  unfold Valid; decide

/-! ## FS quantified: the exact footprint `inFootprint` -/

theorem fs_footprint_eq : ∀ x, Valid x → inFootprint x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_ne : ∀ x, Valid x → inFootprint x = true → Sb x ≠ Sf x :=
  fun x _ h he => by rw [(Sb_eq_Sf_iff x).1 he] at h; cases h

/-- b is inside the footprint (`b ⊆ ¬ r`), directly (no correctness theorem). -/
theorem member_inFootprint : ∀ x, Valid x → member x = true → inFootprint x = true :=
  fun x _ hb => member_inFootprint_thm x hb

/-- Every input on which the bug violates SSNI_smart is in the footprint. -/
theorem notP_inFootprint : ∀ x, ¬ P x → inFootprint x = true :=
  fun _ h => inFootprint_of_not_P fix_correctness_all h

/-- Predicate incompleteness in `¬ r ∖ b`: as `wFS`, but register 1 holds a pointer to a block
stamped `H` (`Ptr (0, H) 0 @ L`). With the PC lowered to `L` the registers become roots at `L`,
so the result is not well formed and SSNI_smart fails; b is false (the states are equal). -/
def wInc : Input :=
  .Var .L (hiddenWrite [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vptr (Ptr (0, .H) 0)) .L])
    (hiddenWrite [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vptr (Ptr (0, .H) 0)) .L])

theorem gap_incomplete :
    Valid wInc ∧ member wInc = false ∧ inFootprint wInc = true ∧ ¬ P wInc := by
  refine ⟨by unfold Valid; decide, by decide, by decide, fun h => h ?_⟩
  decide

/-- Collateral change in `¬ r ∖ b`: the steps differ, but the property holds. -/
theorem gap_collateral : Valid wFS ∧ member wFS = false ∧ inFootprint wFS = true ∧ P wFS := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_11.rules wFS = some true := by decide
  unfold P Holds; rw [h]; decide

end IFC.Claims.OpWrite_11
