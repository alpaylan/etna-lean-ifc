import EtnaLean.IFC.Claims.OpAlloc_4.Common
/-!
# IFC/OpAlloc_4: fix soundness and its exact footprint

The two tables differ only in the PC label after `Alloc` (`bot` against `LPC`). So one step of a
state is the same under both tables except at an `Alloc` whose operands fit (so that it steps)
from a PC label other than `bot` (`fstep_Sb_eq_Sf_iff`). That gives the exact footprint of the
fix on inputs (`Sb_eq_Sf_iff`), a pure condition on the instruction at each state's PC, the
registers it reads, and the PC label. b lies inside the changed part (`changed_of_member`), which
is strictly larger: FS is refuted by `fs_witness`, a valid input outside b whose steps differ and
on which SSNI_smart holds under both tables (a collateral change). The changed part outside b also
holds inputs on which SSNI_smart fails (`miss_witness`, the blind author's `xr3`).
-/

namespace IFC.Claims.OpAlloc_4
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- `st` is at an `Alloc r1 r2 r3` whose operands fit (b's `allocOperandLabels`) and its PC label
is not `bot`: there the base table keeps the PC label and the buggy one lowers it to `bot`. -/
def allocPcChanges (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (Alloc r1 r2 r3) => (allocOperandLabels st r1 r2 r3).isSome && pc_lab (st_pc st) != bot
  | _ => false

/-- The footprint of the fix: neither state is at an `Alloc` whose PC label changes. -/
def allocPcUnchanged : Input → Prop
  | .Var _ st1 st2 => allocPcChanges st1 = false ∧ allocPcChanges st2 = false

/-- An `Alloc` whose operands do not fit is stuck under both tables. -/
theorem fstep_alloc_stuck {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 r3 : regId}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (Alloc r1 r2 r3))
    (ho : allocOperandLabels (St im μ σ r (PAtm j LPC)) r1 r2 r3 = none) :
    fstep IFC.Sb_OpAlloc_4.rules (St im μ σ r (PAtm j LPC)) = none ∧
      fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = none := by
  simp only [allocOperandLabels, st_regs] at ho
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some]
  cases h1 : registerContent r r1 with
  | none => simp
  | some a1 =>
    obtain ⟨v1, K⟩ := a1
    cases h2 : registerContent r r2 with
    | none => cases v1 <;> simp
    | some a2 =>
      obtain ⟨v2, K'⟩ := a2
      cases v1 with
      | Vint i =>
        cases v2 with
        | Vlab Ll =>
          simp only [run_tmr_alloc_Sb, run_tmr_alloc_Sf]
          by_cases hi0 : 0 ≤ i
          · obtain ⟨dfp, μ', ha, -⟩ :=
              alloc_of_nonneg hi0 Ll (join K (join K' LPC)) (Atm (Vint 0) bot) μ
            cases h3 : registerContent r r3 with
            | none => simp [ha, registerUpdate_of_none h3]
            | some a3 => simp [h1, h2, h3, hi0] at ho
          · simp [alloc_of_neg (Int.lt_of_not_ge hi0)]
        | _ => simp
      | _ => simp

/-- One step of a state is the same under both tables iff it is not at an `Alloc` whose PC label
changes. -/
theorem fstep_Sb_eq_Sf_iff (st : SState) :
    fstep IFC.Sb_OpAlloc_4.rules st = fstep IFC.Sf.rules st ↔ allocPcChanges st = false := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) with
  | none => simp [fstep, allocPcChanges, hi]
  | some ins =>
    cases ins
    case Alloc r1 r2 r3 =>
      simp only [allocPcChanges, hi, st_pc, pc_lab]
      cases ho : allocOperandLabels (St im μ σ r (PAtm j LPC)) r1 r2 r3 with
      | none =>
        obtain ⟨hb, hf⟩ := fstep_alloc_stuck hi ho
        simp [hb, hf]
      | some p =>
        obtain ⟨K, K'⟩ := p
        obtain ⟨dfp, μ', -, -, hb, hf⟩ := fstep_alloc hi ho
        simp only [hb, hf, Option.some.injEq, St.injEq, PAtm.injEq, true_and, Option.isSome_some,
          Bool.true_and, bne_eq_false_iff_eq]
        exact eq_comm
    all_goals
      refine iff_of_true ?_ (by simp [allocPcChanges, hi])
      simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some]
      try rfl

/-- **Exact footprint of the fix**: the steps agree iff neither state is at an `Alloc` whose PC
label changes (no validity needed). -/
theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ allocPcUnchanged x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, allocPcUnchanged, Prod.mk.injEq, fstep_Sb_eq_Sf_iff]

theorem fix_soundness_footprint (x : Input) (_ : Valid x) (hr : allocPcUnchanged x) :
    Sb x = Sf x :=
  (Sb_eq_Sf_iff x).2 hr

theorem fix_changes_off_footprint (x : Input) (_ : Valid x) (hr : ¬ allocPcUnchanged x) :
    Sb x ≠ Sf x :=
  fun h => hr ((Sb_eq_Sf_iff x).1 h)

/-- A label that does not flow somewhere is not `bot`. -/
theorem ne_bot_of_not_flows {l l' : Label} (h : flows l l' = false) : l ≠ bot := by
  rintro rfl; rw [flows_bot] at h; cases h

/-- b is inside the changed part: `member ⊆ ¬ allocPcUnchanged`. In b's first and third disjuncts
st1's PC label does not flow to some label, so it is not `bot`; in the second, st2's. -/
theorem changed_of_member (x : Input) (hb : member x = true) : ¬ allocPcUnchanged x := by
  obtain ⟨lab, ⟨im1, μ1, σ1, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, σ2, rs2, ⟨j2, LPC2⟩⟩⟩ := x
  rintro ⟨hc1, hc2⟩
  simp only [member] at hb
  split at hb
  · rename_i r1 r2 r3 i2 hi1 hi2
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨rfl, hb⟩ := hb
    split at hb
    · rename_i K1 K1' K2 K2' ho1 ho2
      simp only [allocPcChanges, hi1, hi2, ho1, ho2, st_pc, pc_lab, Option.isSome_some,
        Bool.true_and, bne_eq_false_iff_eq] at hc1 hc2
      simp only [Bool.or_eq_true, pcAboveOperands, highPcHidesDifference, st_pc, pc_lab,
        Bool.not_eq_true', Bool.and_eq_true] at hb
      rcases hb with (hab | hab) | ⟨hh, -⟩
      · exact ne_bot_of_not_flows hab hc1
      · exact ne_bot_of_not_flows hab hc2
      · exact ne_bot_of_not_flows (by simpa using hh) hc1
    · cases hb
  · cases hb

/-! ## FS is refuted -/

/-- A high-PC `Alloc` with operands labelled `H` and `L`: outside b (`H` flows to `H ⊔ L`, and the
two states are equal), but the new PC label is `bot` under the buggy table and `H` under the base
one. -/
def fsWitnessState : SState :=
  St [Alloc 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 0) .H, Atm (Vlab .L) .L] (PAtm 0 .H)

def fsWitness : Input := .Var .L fsWitnessState fsWitnessState

/-- **FS refuted**: a valid input outside b where the steps differ. SSNI_smart holds on it under
both tables, so the change is collateral. -/
theorem fs_witness :
    Valid fsWitness ∧ member fsWitness = false ∧ Sb fsWitness ≠ Sf fsWitness ∧
      P fsWitness ∧ Pf fsWitness := by
  refine ⟨by simp only [Valid]; decide, by decide, by decide, ?_, ?_⟩ <;>
    simp only [P, Pf, Etna.Holds] <;> decide

/-! ## Outside b, inside the changed part: also predicate incompleteness -/

/-- The blind author's `xr3`: both PCs high, everything equal outside `r3 = r1`, but the size
labels `H` and `M1` differ, so the new pointers' labels `H` and `M1` differ once the PCs drop to
`bot`. -/
def missWitness : Input :=
  .Var .L
    (St [Alloc 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 1) .H, Atm (Vlab .L) .L] (PAtm 0 .H))
    (St [Alloc 0 1 0] (Memory.empty Atom) (.ST []) [Atm (Vint 1) .M1, Atm (Vlab .L) .L] (PAtm 0 .M1))

/-- A valid input outside b, in the changed part, on which SSNI_smart fails under the buggy
table: `¬ allocPcUnchanged ∖ b` contains predicate incompleteness, not only collateral change. -/
theorem miss_witness :
    Valid missWitness ∧ member missWitness = false ∧ ¬ allocPcUnchanged missWitness ∧
      ¬ P missWitness := by
  refine ⟨by simp only [Valid]; decide, by decide, by simp only [allocPcUnchanged]; decide, ?_⟩
  simp only [P, Etna.Holds]; decide

end IFC.Claims.OpAlloc_4
