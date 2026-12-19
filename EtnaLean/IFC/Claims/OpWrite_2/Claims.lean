import EtnaLean.IFC.Claims.OpWrite_2.BS
import EtnaLean.IFC.Claims.OpWrite_2.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpWrite_2: the claims

The mutant weakens `Write`'s side condition from `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` (base) to
`pc ⊔ lp ⊑ lf` (bug); both tables label the stored atom with the old label `lOld` and keep the PC
label.

- **BS** PROVED (`bug_soundness`, `BS.lean`).
- **FC** PROVED, unconditionally (`fix_correctness_all`, from `IFC.Lib.ssni_smart_correct`).
- **FS** REFUTED (`fix_soundness_refuted`: a valid input outside b where the buggy step stores a
  secret and the base step is stuck). Quantified by the exact footprint `inGap` (`FS.lean`), a
  pure input condition (instruction at the PC, the labels its rule reads, and the two side
  conditions disagreeing): `fs_footprint_eq`, `fs_footprint_ne`; b is inside it (`member_inGap`),
  and so is every `¬ P` input (`notP_inGap`, via the factoring lemma
  `propSSNI_smart_eq_of_Sb_eq_Sf`). Outside b, the footprint has predicate incompleteness
  (`gap_incomplete`: the stored pointer breaks well-formedness, `¬ P`) and collateral change in
  both directions (`gap_collateral`: the bug steps, the base is stuck, `P`; `gap_collateral_rev`:
  the bug is stuck, the base steps, `P`).
-/

namespace IFC.Claims.OpWrite_2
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

/-- `Write 0 1` at PC `0 @ L` into the one slot of block `(0, L)` (frame label `lf`, holding
`Vint 0 @ lOld`): register 0 holds `Ptr (0, L) 0 @ lp`, register 1 `Vint 0 @ lv`. -/
def writeState (lp lf lOld lv : Label) : SState :=
  St [Write 0 1] ⟨[(.L, [.Fr lf [Atm (Vint 0) lOld]])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .L) 0)) lp, Atm (Vint 0) lv] (PAtm 0 .L)

/-- One state against itself, observer `L`: the buggy step writes `Vint 0 @ H` into the slot
(relabelled `L`, `pc ⊔ lp = L ⊑ lf = L`); the base step is stuck (`H ⋢ L`). -/
def wFS : Input := .Var .L (writeState .L .L .L .H) (writeState .L .L .L .H)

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

/-- Predicate incompleteness in `¬ r ∖ b` (OUTCOME.md's well-formedness case): `Write 0 1` stores
the pointer `Ptr (0, H) 0` (register label `H`) into the `L` slot of the `L` frame, relabelled
`L`; the `H`-stamped frame becomes reachable at `L`, so the result is not well formed. The
base step is stuck (`H ⋢ L`). One state against itself, observer `L`. -/
def wfState : SState :=
  St [Write 0 1]
    ⟨[(.L, [.Fr .L [Atm (Vint 0) .L]]), (.H, [.Fr .H [Atm (Vint 0) .L]])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vptr (Ptr (0, .H) 0)) .H] (PAtm 0 .L)

def wInc : Input := .Var .L wfState wfState

theorem gap_incomplete : Valid wInc ∧ member wInc = false ∧ inGap wInc = true ∧ ¬ P wInc := by
  refine ⟨by unfold Valid; decide, by decide, by decide, fun h => h ?_⟩
  decide

/-- Collateral change in `¬ r ∖ b`: the bug steps, the base is stuck, and the property holds
(both runs store the same value). -/
theorem gap_collateral : Valid wFS ∧ member wFS = false ∧ inGap wFS = true ∧ P wFS := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_2.rules wFS = some true := by decide
  unfold P Holds; rw [h]; decide

/-- Collateral change in the other direction: the write is allowed only through the old label
(`pc ⊔ lp = H ⋢ lf = L`, `pc ⊔ lp ⊔ lv = H ⊑ lf ⊔ lOld = H`), so the base steps and the bug is
stuck; SSNI_smart discards (`none`), so the property holds. -/
def wRev : Input := .Var .L (writeState .H .L .H .L) (writeState .H .L .H .L)

theorem gap_collateral_rev : Valid wRev ∧ member wRev = false ∧ inGap wRev = true ∧
    (Sb wRev).1 = none ∧ (Sf wRev).1 ≠ none ∧ P wRev := by
  refine ⟨by unfold Valid; decide, by decide, by decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_2.rules wRev = none := by decide
  unfold P Holds; rw [h]; decide

end IFC.Claims.OpWrite_2
