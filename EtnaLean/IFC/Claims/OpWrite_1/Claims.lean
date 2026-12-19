import EtnaLean.IFC.Claims.OpWrite_1.BS
import EtnaLean.IFC.Claims.OpWrite_1.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpWrite_1: the claims

The mutant replaces `Write`'s side condition `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` by `TRUE`; both tables
label the stored atom with the old label `lOld` and keep the PC label.

- **BS** PROVED (`bug_soundness`, `BS.lean`).
- **FC** PROVED, unconditionally (`fix_correctness_all`, from `IFC.Lib.ssni_smart_correct`).
- **FS** REFUTED (`fix_soundness_refuted`: a valid input outside b where the buggy step stores a
  secret and the base step is stuck). Quantified by the exact footprint `inGap` (`FS.lean`), a
  pure input condition (instruction at the PC, the labels its rule reads, and the base side
  condition): `fs_footprint_eq`, `fs_footprint_ne`; b is inside it (`member_inGap`), and so is
  every `¬ P` input (`notP_inGap`, via the factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`).
  Outside b, the footprint has both predicate incompleteness (`gap_incomplete`: `¬ P`, through
  well-formedness only) and collateral change (`gap_collateral`: `P` holds).
-/

namespace IFC.Claims.OpWrite_1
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

/-- A one-frame memory: block `(0, L)` is a frame labelled `L` holding `Vint 0 @ L`. -/
def oneSlot : memory := ⟨[(.L, [.Fr .L [Atm (Vint 0) .L]])]⟩

/-- `Write 0 1` at PC `0 @ L`: register 0 holds `Ptr (0, L) 0 @ L`, register 1 `v @ H`. -/
def writeState (v : Value) : SState :=
  St [Write 0 1] oneSlot (.ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm v .H] (PAtm 0 .L)

/-- One state against itself, observer `L`: the buggy step writes `Vint 0 @ H` into the slot
(relabelled `L`); the base step is stuck (`H ⋢ L`). -/
def wFS : Input := .Var .L (writeState (Vint 0)) (writeState (Vint 0))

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

/-- Predicate incompleteness in `¬ r ∖ b`: the same state twice, writing the secret pointer
`Ptr (0, H) 0 @ H` into the observable slot. The results are indistinguishable (the two runs are
equal), but the slot now holds `Ptr (0, H) 0 @ L`, so the frame `(0, H)` is reachable at `L` and
the result is not well formed. -/
def wInc : Input := .Var .L (writeState (Vptr (Ptr (0, .H) 0))) (writeState (Vptr (Ptr (0, .H) 0)))

theorem gap_incomplete : Valid wInc ∧ member wInc = false ∧ inGap wInc = true ∧ ¬ P wInc := by
  refine ⟨by unfold Valid; decide, by decide, by decide, fun h => h ?_⟩
  decide

/-- Collateral change in `¬ r ∖ b`: the steps differ, but the property holds. -/
theorem gap_collateral : Valid wFS ∧ member wFS = false ∧ inGap wFS = true ∧ P wFS := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_1.rules wFS = some true := by decide
  unfold P Holds; rw [h]; decide

end IFC.Claims.OpWrite_1
