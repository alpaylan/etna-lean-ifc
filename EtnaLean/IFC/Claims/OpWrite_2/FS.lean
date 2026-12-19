import EtnaLean.IFC.Claims.OpWrite_2.Common
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpWrite_2: fix soundness and its quantification

FS as stated (`member x = false → Sb x = Sf x`) is false: the tables differ in `Write`'s side
condition, whatever b says. The exact footprint of the change is a pure input condition on each
state (`writeGap`): the instruction at the PC is `Write r1 r2`, `r1` holds a pointer `p` (label
`lp`), `r2` an atom labelled `lv`, the slot at `p` exists (old label `lOld`, frame label `lf`),
and the buggy side condition `pc ⊔ lp ⊑ lf` and the base one `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` differ.
Neither implies the other, so the footprint has two halves: the bug steps where the base is stuck,
and the bug is stuck where the base steps. When all the lookups succeed, each table's step is
`if (its condition) then (the same state) else none` (`fstep_write_cond`), so the steps agree
exactly when the two conditions agree; when a lookup fails, both steps are stuck. So
`Sb x = Sf x ↔ inGap x = false` (`Sb_eq_Sf_iff`), with no validity hypothesis.

Factoring: `propSSNI_smart t x` reads the table only through `Sb x` / `Sf x`
(`propSSNI_smart_eq_of_Sb_eq_Sf`), so every input with `¬ P` is in the footprint
(`inGap_of_not_P`).

Only basic library lemmas are used (`Lib/Lattice.lean`, `Lib/Mem.lean`); `inGap_of_not_P` also
uses `IFC.Lib.ssni_smart_correct` (through FC, in `Claims.lean`), as a hypothesis here.
-/

namespace IFC.Claims.OpWrite_2
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- The footprint of the change at one state: a `Write` whose buggy side condition
`pc ⊔ lp ⊑ lf` and base side condition `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` differ. -/
def writeGap (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some (.Atm _ lv) =>
      match load (st_mem st) p, mlab (st_mem st) p with
      | some (.Atm _ lOld), some lf =>
        let ctx := join (pc_lab (st_pc st)) lp
        flows ctx lf != flows (join ctx lv) (join lf lOld)
      | _, _ => false
    | _, _ => false
  | _ => false

/-- The footprint of the change at an input: either state is in it. -/
def inGap (x : Input) : Bool :=
  match x with
  | .Var _ st1 st2 => writeGap st1 || writeGap st2

/-! ## One state -/

theorem fstep_nonwrite (st : SState) (i : Instr) (hi : SState_instr_lookup st = some i)
    (hw : ∀ r1 r2, i ≠ Write r1 r2) :
    fstep IFC.Sb_OpWrite_2.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, ⟨s⟩, r, ⟨j, LPC⟩⟩ := st
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc] at hi
  cases i
  all_goals simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
    Option.bind_eq_bind, Option.bind_some]
  case Write r1 r2 => exact absurd rfl (hw r1 r2)
  all_goals rfl

theorem writeGap_write {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf) :
    writeGap (St im μ s r (PAtm j LPC)) =
      (flows (join LPC lp) lf != flows (join (join LPC lp) lv) (join lf lOld)) := by
  simp only [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem, pc_lab,
    hi, h1, h2, hl, hm]

/-- A `Write` state in the footprint makes all five lookups. -/
theorem writeGap_inv {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 : regId} (hi : nth_error_Z im j = some (Write r1 r2))
    (h : writeGap (St im μ s r (PAtm j LPC)) = true) :
    ∃ p lp v lv vOld lOld lf,
      registerContent r r1 = some (Atm (Vptr p) lp) ∧ registerContent r r2 = some (Atm v lv) ∧
      load μ p = some (Atm vOld lOld) ∧ mlab μ p = some lf := by
  simp only [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem,
    hi] at h
  split at h
  · rename_i p lp v lv h1 h2
    split at h
    · rename_i vOld lOld lf hl hm
      exact ⟨p, lp, v, lv, vOld, lOld, lf, h1, h2, hl, hm⟩
    · cases h
  · cases h

/-- When all of a `Write`'s lookups succeed, a table whose `Write` rule is
`if c then (lOld, pc) else stuck` steps to one fixed state exactly when `c`. -/
theorem fstep_write_cond {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf) :
    ∃ μ', ∀ (t : table) (c : Bool),
      run_tmr t .OpWrite #v[lp, lf, lv, lOld] LPC = (if c then some (some lOld, LPC) else none) →
      fstep t (St im μ s r (PAtm j LPC)) =
        if c then some (St im μ' s r (PAtm (j + 1) LPC)) else none := by
  obtain ⟨⟨f, addr⟩⟩ := p
  obtain ⟨lab0, d, hf, hn⟩ := load_some hl
  obtain ⟨μ', -, hs, -⟩ := store_exists hf hn (Atm v lOld)
  refine ⟨μ', fun t c ht => ?_⟩
  cases c
  · simp only [Bool.false_eq_true, ite_false] at ht ⊢
    simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl, hm, ht]
  · simp only [ite_true] at ht ⊢
    exact fstep_write hi h1 h2 hl hm ht hs

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpWrite_2.rules st = fstep IFC.Sf.rules st ↔ writeGap st = false := by
  obtain ⟨im, μ, s, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none =>
    simp [fstep, writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
  by_cases hw : ∃ r1 r2, i = Write r1 r2
  · obtain ⟨r1, r2, rfl⟩ := hw
    by_cases hex : ∃ p lp v lv vOld lOld lf,
        registerContent r r1 = some (Atm (Vptr p) lp) ∧ registerContent r r2 = some (Atm v lv) ∧
        load μ p = some (Atm vOld lOld) ∧ mlab μ p = some lf
    · obtain ⟨p, lp, v, lv, vOld, lOld, lf, h1, h2, hl, hm⟩ := hex
      obtain ⟨μ', hstep⟩ := fstep_write_cond (s := s) (LPC := LPC) hi h1 h2 hl hm
      rw [hstep _ _ (run_tmr_Sb_write lp lf lv lOld LPC),
        hstep _ _ (run_tmr_Sf_write lp lf lv lOld LPC), writeGap_write hi h1 h2 hl hm]
      cases flows (join LPC lp) lf <;> cases flows (join (join LPC lp) lv) (join lf lOld) <;>
        simp
    · have hg : writeGap (St im μ s r (PAtm j LPC)) = false := by
        cases hg : writeGap (St im μ s r (PAtm j LPC))
        · rfl
        · exact absurd (writeGap_inv hi hg) hex
      have hnone : ∀ t, fstep t (St im μ s r (PAtm j LPC)) = none := by
        intro t
        cases h : fstep t (St im μ s r (PAtm j LPC)) with
        | none => rfl
        | some st' =>
          obtain ⟨p, lp, v, lv, vOld, lOld, lf, -, -, -, h1, h2, hl, hm, -⟩ := fstep_write_inv hi h
          exact absurd ⟨p, lp, v, lv, vOld, lOld, lf, h1, h2, hl, hm⟩ hex
      simp only [hnone, hg]
  · have hg : writeGap (St im μ s r (PAtm j LPC)) = false := by
      simp only [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
      split
      · rename_i r1 r2 he
        cases he
        exact absurd ⟨r1, r2, rfl⟩ hw
      · rfl
    rw [fstep_nonwrite _ i (by simpa [SState_instr_lookup, instr_lookup, st_imem, st_pc] using hi)
      (fun r1 r2 he => hw ⟨r1, r2, he⟩)]
    simp [hg]

/-! ## The input -/

/-- Exact footprint: S under both tables agrees exactly outside `inGap` (no validity needed). -/
theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ inGap x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, inGap, Prod.mk.injEq, fstep_eq_iff, Bool.or_eq_false_iff]

/-- Factoring lemma: SSNI_smart reads the table only through S's outputs. -/
theorem propSSNI_smart_eq_of_Sb_eq_Sf {x : Input} (h : Sb x = Sf x) :
    propSSNI_smart IFC.Sb_OpWrite_2.rules x = propSSNI_smart IFC.Sf.rules x := by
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

end IFC.Claims.OpWrite_2
