import EtnaLean.IFC.Claims.OpWrite_10.BS
import EtnaLean.IFC.Claims.OpWrite_10.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpWrite_10: the claims

The mutant labels the atom `Write` stores with `BOT` (`L`) instead of the overwritten atom's label
`Lab4` (`lOld`); the side condition `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` and the PC label are unchanged.

- **BS** PROVED (`bug_soundness`, `BS.lean`).
- **FC** PROVED, unconditionally (`fix_correctness_all`, from `IFC.Lib.ssni_smart_correct`).
- **FS** REFUTED (`fix_soundness_refuted`: a valid input outside b where the write lands in a frame
  the observer cannot see, but the two tables store different labels). Quantified by the exact
  footprint `inFootprint` (`FS.lean`), a pure input condition (the instruction at the PC, its
  operands, the side condition, and `lOld ≠ L`): `fs_footprint_eq`, `fs_footprint_ne`; b is
  inside it (`member_inFootprint`), and so is every `¬ P` input (`notP_inFootprint`, via the
  factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`). Outside b, the footprint has both predicate
  incompleteness (`gap_incomplete`: `¬ P`, through `well_formed`) and collateral change
  (`gap_collateral`: `P` holds).
-/

namespace IFC.Claims.OpWrite_10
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

/-- `Write 0 1` at PC `0 @ L`: register 0 holds `Ptr (0, L) 0 @ L`, register 1 holds `a`. -/
def writeState (m : memory) (a : Atom) : SState :=
  St [Write 0 1] m (.ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L, a] (PAtm 0 .L)

/-- One state against itself, observer `L`, one register: `Write 0 0` at PC `0 @ L`, register 0
holds `Ptr (0, L) 0 @ L`, and the pointer is written over `Vint 0 @ H` in its own frame, labelled
`H` (not observable, so b is false). The bug stores it at `L`, the base at `H`. -/
def wFSState : SState :=
  St [Write 0 0] (oneSlot .H .H) (.ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L] (PAtm 0 .L)

def wFS : Input := .Var .L wFSState wFSState

theorem fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS := by
  unfold Valid; decide

/-! ## FS quantified: the exact footprint `inFootprint` -/

theorem fs_footprint_eq : ∀ x, Valid x → inFootprint x = false → Sb x = Sf x :=
  fun x _ h => (Sb_eq_Sf_iff x).2 h

theorem fs_footprint_ne : ∀ x, Valid x → inFootprint x = true → Sb x ≠ Sf x :=
  fun x _ h he => by rw [(Sb_eq_Sf_iff x).1 he] at h; cases h

/-- Every input on which the bug violates SSNI_smart is in the footprint. -/
theorem notP_inFootprint : ∀ x, ¬ P x → inFootprint x = true :=
  fun _ h => inFootprint_of_not_P fix_correctness_all h

/-- b is inside the footprint (`b ⊆ ¬ r`), through `b ⊆ ¬ P ⊆ ¬ r`. -/
theorem member_inFootprint : ∀ x, Valid x → member x = true → inFootprint x = true :=
  fun x hv hb => notP_inFootprint x (bug_soundness x hv hb)

/-- Predicate incompleteness in `¬ r ∖ b`: one state against itself, observer `L`; register 1
holds a pointer `Ptr (0, H) 0 @ H` to a high-stamped block, written over `Vint 0 @ H` in the
observable frame `(0, L)`. Both runs write the same atom (b is false), but the bug labels it `L`,
so the high-stamped block becomes reachable at `L` and the result is not well formed. -/
def wInc : Input := .Var .L (writeState (oneSlot .L .H) (Atm (Vptr (Ptr (0, .H) 0)) .H))
  (writeState (oneSlot .L .H) (Atm (Vptr (Ptr (0, .H) 0)) .H))

theorem gap_incomplete :
    Valid wInc ∧ member wInc = false ∧ inFootprint wInc = true ∧ ¬ P wInc := by
  refine ⟨by unfold Valid; decide, by decide, by decide, fun h => h ?_⟩
  decide

/-- Collateral change in `¬ r ∖ b`: the steps differ, but the property holds. -/
theorem gap_collateral : Valid wFS ∧ member wFS = false ∧ inFootprint wFS = true ∧ P wFS := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_10.rules wFS = some true := by decide
  unfold P Holds; rw [h]; decide

end IFC.Claims.OpWrite_10
