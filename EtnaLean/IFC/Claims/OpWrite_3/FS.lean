import EtnaLean.IFC.Claims.OpWrite_3.BS
/-!
# IFC/OpWrite_3: fix soundness and its quantification

FS as stated (`member x = false → Sb x = Sf x`) is false: the tables differ in `Write`'s side
condition, whatever b says. The exact footprint of the change is a pure input condition on each
state (`writeGap`): the `Write` at the PC finds its operands (b's own `writeOperands`: a pointer
`p` labelled `lp` in `r1`, an atom labelled `lv` in `r2`, the slot at `p` with old label `lOld`
and frame label `lf`), and the buggy side condition `pc ⊔ lp ⊑ lOld` and the base one
`pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` disagree. Neither implies the other, so the footprint has two sides:
the buggy step succeeds and the base one is stuck (the written value's label `lv` does not flow
to `lf ⊔ lOld`), or the base step succeeds and the buggy one is stuck (`pc ⊔ lp` flows to
`lf ⊔ lOld` only through the frame label `lf`). With the operands found, each table's step is "if its side condition then the
same store else stuck" (`fstep_pair`); without them, both steps agree (`fstep_none_of_write`,
`fstep_nonwrite`). So `Sb x = Sf x ↔ inGap x = false` (`Sb_eq_Sf_iff`), with no validity
hypothesis.

Factoring: `propSSNI_smart t x` reads the table only through `Sb x` / `Sf x`
(`propSSNI_smart_eq_of_Sb_eq_Sf`), so every input with `¬ P` is in the footprint
(`inGap_of_not_P`, given FC).

Only basic library lemmas are used (`Lib/Mem.lean`); `inGap_of_not_P` takes FC (hence
`IFC.Lib.ssni_smart_correct`, in `Claims.lean`) as a hypothesis.
-/

namespace IFC.Claims.OpWrite_3
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- The footprint of the change at one state: the `Write` at the PC finds its operands, and the
buggy side condition `pc ⊔ lp ⊑ lOld` and the base one `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` disagree. -/
def writeGap (st : SState) : Bool :=
  match writeOperands st with
  | some (_, lp, _, lv, lOld, lf) =>
    let ctx := join (pc_lab (st_pc st)) lp
    flows ctx lOld != flows (join ctx lv) (join lf lOld)
  | none => false

/-- The footprint of the change at an input: either state is in it. -/
def inGap (x : Input) : Bool :=
  match x with
  | .Var _ st1 st2 => writeGap st1 || writeGap st2

/-! ## One state -/

theorem fstep_nonwrite (st : SState) (i : Instr) (hi : SState_instr_lookup st = some i)
    (hw : ∀ r1 r2, i ≠ Write r1 r2) :
    fstep IFC.Sb_OpWrite_3.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, ⟨s⟩, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  cases i
  all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
    Option.bind_eq_bind, Option.bind_some]
  case Write r1 r2 => exact absurd rfl (hw r1 r2)
  all_goals rfl

theorem writeOperands_of_lookups {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf) :
    writeOperands (St im μ s r (PAtm j LPC)) = some (p, lp, v, lv, lOld, lf) := by
  simp only [writeOperands, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem,
    hi, h1, h2, hl, hm]

/-- A `Write` that does not find its operands is stuck, under any table. -/
theorem fstep_none_of_write {t : table} {im : imem} {μ : memory} {s : Stack} {r : regSet}
    {j : Int} {LPC : Label} {r1 r2 : regId} (hi : nth_error_Z im j = some (Write r1 r2))
    (hw : writeOperands (St im μ s r (PAtm j LPC)) = none) :
    fstep t (St im μ s r (PAtm j LPC)) = none := by
  cases h : fstep t (St im μ s r (PAtm j LPC)) with
  | none => rfl
  | some st' =>
    obtain ⟨p, lp, v, lv, vOld, lOld, lf, -, -, -, h1, h2, hl, hm, -⟩ := fstep_write_inv hi h
    rw [writeOperands_of_lookups hi h1 h2 hl hm] at hw
    cases hw

/-- A `Write` that finds its operands, under a table whose rule is "if `c` then store with label
`lOld` and keep the PC label": the step is the store if `c`, else stuck. -/
theorem fstep_write_eq {t : table} {c : Bool} {im : imem} {μ μ' : memory} {s : Stack}
    {r : regSet} {j : Int} {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label}
    {v vOld : Value} (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf)
    (ht : run_tmr t .OpWrite #v[lp, lf, lv, lOld] LPC = if c then some (some lOld, LPC) else none)
    (hs : store μ p (Atm v lOld) = some μ') :
    fstep t (St im μ s r (PAtm j LPC)) = if c then some (St im μ' s r (PAtm (j + 1) LPC)) else none := by
  cases c
  · simp only [Bool.false_eq_true, ite_false] at ht ⊢
    simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl, hm, ht]
  · simp only [ite_true] at ht ⊢
    exact fstep_write hi h1 h2 hl hm ht hs

/-- With the operands found, both tables make the same store, each under its side condition. -/
theorem fstep_pair {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf) :
    ∃ st', fstep IFC.Sb_OpWrite_3.rules (St im μ s r (PAtm j LPC)) =
        (if flows (join LPC lp) lOld then some st' else none) ∧
      fstep IFC.Sf.rules (St im μ s r (PAtm j LPC)) =
        (if flows (join (join LPC lp) lv) (join lf lOld) then some st' else none) := by
  obtain ⟨⟨f, addr⟩⟩ := p
  obtain ⟨lab0, d, hf, hn⟩ := load_some hl
  obtain ⟨d0, hf0⟩ := mlab_some hm
  rw [hf] at hf0; cases hf0
  obtain ⟨μ', -, hs, -⟩ := store_exists hf hn (Atm v lOld)
  exact ⟨_, fstep_write_eq hi h1 h2 hl hm (run_tmr_Sb_write ..) hs,
    fstep_write_eq hi h1 h2 hl hm (run_tmr_Sf_write ..) hs⟩

/-- Exact footprint at one state (no hypothesis). -/
theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpWrite_3.rules st = fstep IFC.Sf.rules st ↔ writeGap st = false := by
  obtain ⟨im, μ, s, r, ⟨j, LPC⟩⟩ := st
  cases hw : writeOperands (St im μ s r (PAtm j LPC)) with
  | some o =>
    obtain ⟨p, lp, v, lv, lOld, lf⟩ := o
    obtain ⟨r1, r2, vOld, hi, h1, h2, hl, hm⟩ := writeOperands_some hw
    obtain ⟨st', hb, hf⟩ := fstep_pair (LPC := LPC) (s := s) hi h1 h2 hl hm
    simp only [writeGap, hw, st_pc, pc_lab, hb, hf]
    cases flows (join LPC lp) lOld <;> cases flows (join (join LPC lp) lv) (join lf lOld) <;>
      simp
  | none =>
    have hg : writeGap (St im μ s r (PAtm j LPC)) = false := by simp only [writeGap, hw]
    simp only [hg, iff_true]
    cases hi : nth_error_Z im j with
    | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
    | some i =>
      by_cases hwr : ∃ r1 r2, i = Write r1 r2
      · obtain ⟨r1, r2, rfl⟩ := hwr
        rw [fstep_none_of_write hi hw, fstep_none_of_write hi hw]
      · exact fstep_nonwrite _ i (by simpa [SState_instr_lookup, instr_lookup, st_imem, st_pc] using hi)
          (fun r1 r2 he => hwr ⟨r1, r2, he⟩)

/-! ## The input -/

/-- Exact footprint: S under both tables agrees exactly outside `inGap` (no validity needed). -/
theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ inGap x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, inGap, Prod.mk.injEq, fstep_eq_iff, Bool.or_eq_false_iff]

/-- Factoring lemma: SSNI_smart reads the table only through S's outputs. -/
theorem propSSNI_smart_eq_of_Sb_eq_Sf {x : Input} (h : Sb x = Sf x) :
    propSSNI_smart IFC.Sb_OpWrite_3.rules x = propSSNI_smart IFC.Sf.rules x := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, Prod.mk.injEq] at h
  simp only [propSSNI_smart, h.1, h.2]

/-- Every input on which the bug violates SSNI_smart is in the footprint (given that the base
table satisfies it everywhere, FC). -/
theorem inGap_of_not_P (hPf : ∀ x, Pf x) {x : Input} (h : ¬ P x) : inGap x = true := by
  cases hg : inGap x
  · have he := propSSNI_smart_eq_of_Sb_eq_Sf ((Sb_eq_Sf_iff x).2 hg)
    exact absurd (show P x by unfold P; rw [he]; exact hPf x) h
  · rfl

end IFC.Claims.OpWrite_3
