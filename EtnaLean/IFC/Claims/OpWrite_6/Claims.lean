import EtnaLean.IFC.Claims.OpWrite_6.BS
import EtnaLean.IFC.Claims.OpWrite_6.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpWrite_6: the claims

The mutant replaces `Write`'s side condition `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` (base) by `lv ⊑ lOld`;
both tables label the stored atom with the old label `lOld` and keep the PC label.

- **BS** PROVED (`bug_soundness`, `BS.lean`).
- **FC** PROVED, unconditionally (`fix_correctness_all`, from `IFC.Lib.ssni_smart_correct`).
- **FS** REFUTED (`fix_soundness_refuted`: a valid input outside b where the base step stores and
  the buggy step is stuck). Quantified by the exact footprint `inGap` (`FS.lean`), a pure input
  condition (instruction at the PC, the labels its rule reads, and the two side conditions):
  `fs_footprint_eq`, `fs_footprint_ne`; b is inside it (`member_inGap`), and so is every `¬ P`
  input (`notP_inGap`, via the factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`). Outside b, the
  footprint has both predicate incompleteness (`gap_incomplete`: `¬ P`, through well-formedness)
  and collateral change (`gap_collateral`: `P` holds).
-/

namespace IFC.Claims.OpWrite_6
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

/-- `Write 0 1` at PC `0 @ L`, one block `(0, L)` with frame label `H` holding `Vint 0 @ L`;
register 0 points at it (`@ L`), register 1 holds `Vint 0 @ H`. -/
def secretFrameState : SState :=
  St [Write 0 1] ⟨[(.L, [.Fr .H [Atm (Vint 0) .L]])]⟩ (.ST [])
    [Atm (Vptr (Ptr (0, .L) 0)) .L, Atm (Vint 0) .H] (PAtm 0 .L)

/-- One state against itself, observer `L`: the base step stores (`H ⊑ H ⊔ L`, through the frame
label); the buggy step is stuck (`H ⋢ L`). -/
def wFS : Input := .Var .L secretFrameState secretFrameState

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

/-- `Write 0 1` at PC `0 @ H`, one block `(0, M1)` with frame label `M1` holding `Vint 0 @ M1`,
reachable at `M1` from the saved registers of a stack frame returning to `0 @ M1`; register 0
points at the slot, register 1 holds a pointer to block `(0, H)` (`@ L`). -/
def leakPtrState : SState :=
  St [Write 0 1] ⟨[(.M1, [.Fr .M1 [Atm (Vint 0) .M1]])]⟩
    (.ST [SF (PAtm 0 .M1) [Atm (Vptr (Ptr (0, .M1) 0)) .M1] 0 .L])
    [Atm (Vptr (Ptr (0, .M1) 0)) .L, Atm (Vptr (Ptr (0, .H) 0)) .L] (PAtm 0 .H)

/-- Predicate incompleteness in `¬ r ∖ b`: under the secret PC the buggy step (`L ⊑ M1`) stores
the pointer to the `H`-stamped block into the slot, which is not visible at the observer `L`
(stamp `M1`), so the state stays indistinguishable; but the block `(0, H)` is now reachable at
`M1`, so the result is not well formed. The base step is stuck (`H ⋢ M1`). -/
def wInc : Input := .Var .L leakPtrState leakPtrState

theorem gap_incomplete : Valid wInc ∧ member wInc = false ∧ inGap wInc = true ∧ ¬ P wInc := by
  refine ⟨by unfold Valid; decide, by decide, by decide, fun h => h ?_⟩
  decide

/-- Collateral change in `¬ r ∖ b`: the steps differ (the buggy one is stuck), but the property
holds (it discards the input). -/
theorem gap_collateral : Valid wFS ∧ member wFS = false ∧ inGap wFS = true ∧ P wFS := by
  refine ⟨by unfold Valid; decide, by decide, by decide, ?_⟩
  have h : propSSNI_smart IFC.Sb_OpWrite_6.rules wFS = none := by decide
  unfold P Holds; rw [h]; decide

end IFC.Claims.OpWrite_6
