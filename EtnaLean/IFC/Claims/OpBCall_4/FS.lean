import EtnaLean.IFC.Claims.OpBCall_4.BS
import EtnaLean.IFC.Claims.OpBCall_4.FC
/-!
# IFC/OpBCall_4: fix soundness, refuted, and its exact footprint

Fix soundness (`¬ member ⇒ Sb = Sf`) is refuted (`fs_refuted`). Take a `BCall` at the
non-observable PC `H`, the same in both states. It is outside b, since nothing differs. The buggy
step lowers the PC to `L`, and the base step keeps it at `Ll ⊔ H = H`.

The exact footprint is a pure input condition on each state (`bcallChanged`); it does not replay
the machine. The state is at a `BCall r1 r2 _` whose `r1` holds `Atm (Vint _) Ll` and whose `r2`
holds `Atm (Vlab _) _`. These are the shapes on which the call steps, under both tables, since the
side condition is `TRUE`. In addition, `Ll` or the PC label `LPC` is not `L`, so
`Ll ⊔ LPC ≠ L`. Then `Sb x = Sf x ↔ unchanged x` (`step_eq_iff_unchanged`), with no hypothesis.
Both tables step on the same inputs, and the results differ only in the new PC label.

Against b: `P` reads the step only through `Sb` (`propSSNI_smart_eq_ssniOf`, the factoring
lemma), so on an unchanged input `P ↔ Pf`, and `Pf` always holds. With BS this gives
`b ⊆ ¬ unchanged` on valid inputs (`member_changed`). It needs Valid: `invalidMember_unchanged`
is an invalid member that is unchanged. `¬ unchanged ∖ b` is not empty. It contains collateral
changes (`wCollateral`, a high PC lowered to `L`; `wLowPC`, the observable PC `M1` lowered to `L`;
P holds on both). It also contains two kinds of predicate incompleteness, valid inputs outside b
where P fails. In `wIncomplete`, P fails through `well_formed`. In `wIncompleteRet`, st2 is at a
`BRet` rather than a `BCall`.
-/

namespace IFC.Claims.OpBCall_4
open IFC IFC.Lib Instr OpCode Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## The footprint -/

/-- The mutation changes the step of `st`. The state is at a `BCall r1 r2 _` with an integer
target `Atm (Vint _) Ll` in `r1` and a label value in `r2`, and `Ll` and the PC label `LPC` are
not both `L`, so the base PC label `Ll ⊔ LPC` is not the buggy `L`. -/
def bcallChanged (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.BCall r1 r2 _) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (Atm (Vint _) Ll), some (Atm (Vlab _) _) => !(Ll == .L && pc_lab (st_pc st) == .L)
    | _, _ => false
  | _ => false

/-- Neither state's step is changed by the mutation. -/
def unchanged : Input → Bool
  | .Var _ st1 st2 => !bcallChanged st1 && !bcallChanged st2

theorem fstep_eq_iff_not_bcallChanged (st : SState) :
    fstep IFC.Sb_OpBCall_4.rules st = fstep IFC.Sf.rules st ↔ bcallChanged st = false := by
  obtain ⟨im, μ, σ, regs, ⟨j, LPC⟩⟩ := st
  by_cases hb : ∃ r1 r2 r3, nth_error_Z im j = some (BCall r1 r2 r3)
  · obtain ⟨r1, r2, r3, hi⟩ := hb
    simp only [fstep, bcallChanged, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs,
      pc_lab, hi, Option.bind_eq_bind, Option.bind_some, run_tmr_Sb_BCall, run_tmr_Sf_BCall]
    rcases registerContent regs r1 with _ | ⟨_ | addr | _, Ll⟩ <;>
      rcases registerContent regs r2 with _ | ⟨_ | _ | B, K⟩ <;> simp
    rw [eq_comm, join_eq_L_iff]
  · have hne : ∀ r1 r2 r3,
        SState_instr_lookup (St im μ σ regs (PAtm j LPC)) ≠ some (BCall r1 r2 r3) := by
      intro r1 r2 r3 h
      exact hb ⟨r1, r2, r3, by simpa [SState_instr_lookup, instr_lookup, st_imem, st_pc] using h⟩
    simp only [fstep_eq_of_not_BCall hne, true_iff]
    unfold bcallChanged
    split
    · rename_i h; exact absurd h (hne _ _ _)
    · rfl

/-- **Exact footprint** (a pure input condition, for every input): the outputs agree exactly
when neither state's step is changed. -/
theorem step_eq_iff_unchanged (x : Input) : Sb x = Sf x ↔ unchanged x = true := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, unchanged, Prod.mk.injEq, fstep_eq_iff_not_bcallChanged, Bool.and_eq_true,
    Bool.not_eq_true']

theorem fs_footprint_eq (x : Input) (_ : Valid x) (h : unchanged x = true) : Sb x = Sf x :=
  (step_eq_iff_unchanged x).2 h

theorem fs_footprint_ne (x : Input) (_ : Valid x) (h : ¬ unchanged x = true) : Sb x ≠ Sf x :=
  fun he => h ((step_eq_iff_unchanged x).1 he)

/-! ## Factoring: `propSSNI_smart` reads the step only through the two outputs -/

/-- `propSSNI_smart` with the two steps replaced by the given outputs `o`. -/
def ssniOf : Input → Option SState × Option SState → Option Bool
  | .Var lab st1 st2, o =>
    if indist lab st1 st2 && well_formed st1 && well_formed st2 then
      match o.1 with
      | some st1' =>
        if is_low_SState st1 lab then
          match o.2 with
          | some st2' => some (indist lab st1' st2' && well_formed st1' && well_formed st2')
          | _ => none
        else
          if is_low_SState st1' lab then
            match o.2 with
            | some st2' =>
              if is_low_SState st2' lab then
                some (indist lab st1' st2' && well_formed st1' && well_formed st2')
              else some true
            | _ => none
          else
            some (indist lab st1 st1' && well_formed st1')
      | _ => none
    else none

/-- **Factoring lemma.** -/
theorem propSSNI_smart_eq_ssniOf (x : Input) :
    propSSNI_smart IFC.Sb_OpBCall_4.rules x = ssniOf x (Sb x) ∧
      propSSNI_smart IFC.Sf.rules x = ssniOf x (Sf x) := by
  obtain ⟨lab, st1, st2⟩ := x
  exact ⟨rfl, rfl⟩

theorem P_iff_Pf_of_step_eq {x : Input} (h : Sb x = Sf x) : P x ↔ Pf x := by
  unfold P Pf
  rw [(propSSNI_smart_eq_ssniOf x).1, (propSSNI_smart_eq_ssniOf x).2, h]

/-! ## The footprint against b -/

/-- b is inside the footprint's complement, on valid inputs: a valid member fails P (BS), while
on an unchanged input P agrees with Pf, which always holds (FC). -/
theorem member_changed (x : Input) (hv : Valid x) (hm : member x = true) :
    unchanged x = false := by
  cases hu : unchanged x
  · rfl
  · exact absurd ((P_iff_Pf_of_step_eq ((step_eq_iff_unchanged x).2 hu)).2 (pf_holds x))
      (bug_soundness x hv hm)

/-! ## Witnesses -/

/-- A `BCall 0 1 0` at PC label `pc` with target label `tl`. Register 0 holds the target
`0 @ tl`, register 1 the label value `L @ L`, then come the registers `extra`. Memory and stack
are empty. -/
def stCall (pc : Label) (extra : regSet) (tl : Label := .L) : SState :=
  St [BCall 0 1 0] (Memory.empty Atom) (.ST []) ([Atm (Vint 0) tl, Atm (Vlab .L) .L] ++ extra)
    (PAtm 0 pc)

/-- The FS witness, and a collateral change in `¬ unchanged ∖ b`: a call at the non-observable
PC `H`, the same in both states. The buggy step lowers the PC to `L`, the base step keeps `H`.
It is outside b (nothing differs), and P holds. -/
def wCollateral : Input := .Var .L (stCall .H []) (stCall .H [])

/-- **FS refuted.** -/
theorem fs_refuted :
    Valid wCollateral ∧ member wCollateral = false ∧ Sb wCollateral ≠ Sf wCollateral := by
  unfold Valid; decide

theorem wCollateral_collateral : unchanged wCollateral = false ∧ P wCollateral := by
  unfold P Etna.Holds; decide

/-- A collateral change at an observable PC: observer `M1`, PC `M1`. It is outside b (nothing
differs). The buggy step lowers the PC to `L`, the base one keeps `M1`, and P holds. -/
def wLowPC : Input := .Var .M1 (stCall .M1 []) (stCall .M1 [])

theorem wLowPC_collateral :
    Valid wLowPC ∧ member wLowPC = false ∧ unchanged wLowPC = false ∧ P wLowPC := by
  unfold Valid P Etna.Holds; decide

/-- The call of `wCollateral` with a third register holding a pointer at `L` to block `(0, H)`.
Before the call the PC is `H`, so at `L` the registers are not roots and the state is well
formed. -/
def wIncomplete : Input :=
  .Var .L (stCall .H [Atm (Vptr (Ptr (0, .H) 0)) .L]) (stCall .H [Atm (Vptr (Ptr (0, .H) 0)) .L])

/-- Predicate incompleteness in `¬ unchanged ∖ b`: outside b, yet P fails. The buggy call lowers
the PC to `L`, so at `L` the registers become roots and reach the frame stamped `H`, and the
result is not well formed. -/
theorem wIncomplete_incomplete :
    Valid wIncomplete ∧ member wIncomplete = false ∧ unchanged wIncomplete = false ∧
      ¬ P wIncomplete := by
  unfold Valid P Etna.Holds; decide

/-- Both states share the code `[BCall 0 1 0, BRet]`. They also share the stack, one frame that
returns to `0 @ L` with return label `H`, and the registers of `stCall`. st1 is at the `BCall`
(PC `0 @ H`), st2 at the `BRet` (PC `1 @ H`). -/
def stRet (j : Int) : SState :=
  St [BCall 0 1 0, BRet] (Memory.empty Atom) (.ST [SF (PAtm 0 .L) [Atm (Vint 0) .L] 0 .H])
    [Atm (Vint 0) .L, Atm (Vlab .L) .L] (PAtm j .H)

def wIncompleteRet : Input := .Var .L (stRet 0) (stRet 1)

/-- Predicate incompleteness in `¬ unchanged ∖ b`, through `indist`: st2 is at a `BRet`, so b's
guard `bcallTarget st2 = some _` fails. The buggy call makes st1' observable, and the return
makes st2' observable too. Then `indist` compares the stacks: st1' has two frames, st2' has none. -/
theorem wIncompleteRet_incomplete :
    Valid wIncompleteRet ∧ member wIncompleteRet = false ∧ unchanged wIncompleteRet = false ∧
      ¬ P wIncompleteRet := by
  unfold Valid P Etna.Holds; decide

/-- `member_changed` needs Valid: an invalid member (observable PC `L`, targets `0 @ L` and
`1 @ L`) that the mutation does not change (target and PC labels both `L`). -/
def invalidMember : Input :=
  .Var .L (stCall .L [])
    (St [BCall 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 1) .L, Atm (Vlab .L) .L] (PAtm 0 .L))

theorem invalidMember_unchanged :
    ¬ Valid invalidMember ∧ member invalidMember = true ∧ unchanged invalidMember = true := by
  unfold Valid; decide

end IFC.Claims.OpBCall_4
