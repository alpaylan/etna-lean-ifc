import EtnaLean.IFC.Claims.OpWrite_3.BS
import EtnaLean.IFC.Claims.OpWrite_3.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpWrite_3: the claims

The mutant weakens and changes `Write`'s side condition: base `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld`, bug
`pc ⊔ lp ⊑ lOld` (the written value's label `lv` and the frame label `lf` are dropped); both
tables label the stored atom with the old label `lOld` and keep the PC label.

- **BS** PROVED (`bug_soundness`, `BS.lean`).
- **FC** PROVED, unconditionally (`fix_correctness_all`, from `IFC.Lib.ssni_smart_correct`).
- **FS** REFUTED (`fix_soundness_refuted`: a valid input outside b where the buggy step stores a
  secret integer and the base step is stuck). Quantified by the exact footprint `inGap`
  (`FS.lean`), a pure input condition (the instruction at the PC, the labels its rule reads, and
  the two side conditions): `fs_footprint_eq`, `fs_footprint_ne`; b is inside it
  (`member_inGap`), and so is every `¬ P` input (`notP_inGap`, via the factoring lemma
  `propSSNI_smart_eq_of_Sb_eq_Sf`). Outside b, the footprint has predicate incompleteness
  (`gap_incomplete`: `¬ P`, a written pointer that makes a high-stamped frame reachable
  transitively) and collateral change on both of its sides (`gap_collateral`: the buggy step
  succeeds, the base one is stuck, `P` holds; `gap_collateral_stuck`: the base step succeeds, the
  buggy one is stuck, `P` holds as a discard).
-/

namespace IFC.Claims.OpWrite_3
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

/-- A one-frame memory: block `(0, L)` is a frame labelled `lf` holding `Vint 0 @ L`. -/
def oneSlot (lf : Label) : memory := ⟨[(.L, [.Fr lf [Atm (Vint 0) .L]])]⟩

/-- `Write 0 1` at PC `0 @ pc`: register 0 holds `Ptr (0, L) 0 @ L`, register 1 `Vint n @ lv`;
the target slot is `oneSlot lf`'s (old label `L`). -/
def writeState (pc lf lv : Label) (n : Int) : SState :=
  St [Write 0 1] (oneSlot lf) (.ST []) [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vint n) lv]
    (PAtm 0 pc)

/-- One state against itself, observer `L`: the buggy step writes `Vint 0 @ H` into the slot
(relabelled `L`); the base step is stuck (`H ⋢ L`). b is false: the written values are equal
and not pointers. -/
def wFS : Input := .Var .L (writeState .L .L .H 0) (writeState .L .L .H 0)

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

/-- Three frames: `(0, L)` the target slot (`Vint 0 @ L`); `(1, L)` holding an `L` pointer to
`(0, H)`; `(0, H)`, stamped `H`. All frames labelled `L`. -/
def chainMem : memory :=
  ⟨[(.L, [.Fr .L [Atm (Vint 0) .L], .Fr .L [Atm (Vptr (Ptr (0, .H) 0)) .L]]),
    (.H, [.Fr .L [Atm (Vint 0) .L]])]⟩

/-- `Write 0 1` at PC `0 @ L`: register 0 holds `Ptr (0, L) 0 @ L`, register 1 the secret
pointer `Ptr (1, L) 0 @ H`. Before the step, `(1, L)` and `(0, H)` are reachable only at `H`. -/
def chainState : SState :=
  St [Write 0 1] chainMem (.ST [])
    [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vptr (Ptr (1, .L) 0)) .H] (PAtm 0 .L)

/-- Predicate incompleteness in `¬ r ∖ b`: the buggy step stores the pointer to `(1, L)` (stamp
`L`, so b's bad-pointer case does not fire) with label `L` into `(0, L)`, which makes `(0, H)`
reachable at `L` through `(1, L)`: the result is not well formed. -/
def wInc : Input := .Var .L chainState chainState

theorem gap_incomplete : Valid wInc ∧ member wInc = false ∧ inGap wInc = true ∧ ¬ P wInc := by
  refine ⟨by unfold Valid; decide, by decide, by decide, fun h => h ?_⟩
  decide

/-- Collateral change in `¬ r ∖ b`, buggy side: the steps differ, but the property holds (both
runs store the same value). -/
theorem gap_collateral : Valid wFS ∧ member wFS = false ∧ inGap wFS = true ∧ P wFS := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_3.rules wFS = some true := by decide
  unfold P Holds; rw [h]; decide

/-- Collateral change in `¬ r ∖ b`, base side: PC `M1`, frame label `M1`, old label `L`,
written `Vint 0 @ L`. The base step succeeds (`M1 ⊑ M1 ⊔ L`), the buggy one is stuck
(`M1 ⋢ L`), so `P` is a discard. -/
def wStuck : Input := .Var .L (writeState .M1 .M1 .L 0) (writeState .M1 .M1 .L 0)

theorem gap_collateral_stuck :
    Valid wStuck ∧ member wStuck = false ∧ inGap wStuck = true ∧ P wStuck := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_3.rules wStuck = none := by decide
  unfold P Holds; rw [h]; decide

end IFC.Claims.OpWrite_3
