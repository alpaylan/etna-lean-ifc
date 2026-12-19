import EtnaLean.IFC.Claims.OpWrite_5.Common
/-!
# IFC/OpWrite_5: fix soundness and its quantification

FS as stated (`member x = false → Sb x = Sf x`) is false: the tables differ in `Write`'s side
condition, whatever b says. The exact footprint of the change is a pure input condition on each
state (`writeGap`): the instruction at the PC is `Write r1 r2`, `r1` holds a pointer `p` (label
`lp`), `r2` an atom labelled `lv`, the slot at `p` exists (old label `lOld`, frame label `lf`), and
the buggy side condition `lv ⊑ lf` and the base one `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` disagree. The
two conditions are incomparable, so the gap has two sides: the buggy step goes through and the
base one is stuck, or the reverse. Either way exactly one step is stuck (`fstep_ne_of_writeGap`);
everywhere else the steps are equal (`fstep_eq_of_not_writeGap`: both tables store `v @ lOld` and
keep the PC label). So `Sb x = Sf x ↔ inGap x = false` (`Sb_eq_Sf_iff`), with no validity
hypothesis.

Factoring: `propSSNI_smart t x` reads the table only through `Sb x` / `Sf x`
(`propSSNI_smart_eq_of_Sb_eq_Sf`), so every input with `¬ P` is in the footprint
(`inGap_of_not_P`).

Only basic library lemmas are used (`Lib/Mem.lean`, `Lib/Lists.lean`); `inGap_of_not_P` also
uses `IFC.Lib.ssni_smart_correct` (through FC, in `Claims.lean`), as a hypothesis here.
-/

namespace IFC.Claims.OpWrite_5
open IFC Etna IFC.Lib Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- The footprint of the change at one state: a `Write` whose buggy side condition `lv ⊑ lf` and
base side condition `pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld` disagree. -/
def writeGap (st : SState) : Bool :=
  match SState_instr_lookup st with
  | some (.Write r1 r2) =>
    match registerContent (st_regs st) r1, registerContent (st_regs st) r2 with
    | some (.Atm (.Vptr p) lp), some (.Atm _ lv) =>
      match load (st_mem st) p, mlab (st_mem st) p with
      | some (.Atm _ lOld), some lf =>
        flows lv lf != flows (join (join (pc_lab (st_pc st)) lp) lv) (join lf lOld)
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
    fstep IFC.Sb_OpWrite_5.rules st = fstep IFC.Sf.rules st := by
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
      (flows lv lf != flows (join (join LPC lp) lv) (join lf lOld)) := by
  simp only [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem, pc_lab,
    hi, h1, h2, hl, hm]

/-- In the footprint, exactly one of the two steps is stuck. -/
theorem fstep_ne_of_writeGap (st : SState) (h : writeGap st = true) :
    fstep IFC.Sb_OpWrite_5.rules st ≠ fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, s, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none => simp [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi] at h
  | some i =>
  cases i
  case Write r1 r2 =>
    cases h1 : registerContent r r1 with
    | none => simp [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, hi, h1] at h
    | some a1 =>
    obtain ⟨v1, lp⟩ := a1
    cases v1
    case Vptr p =>
      cases h2 : registerContent r r2 with
      | none => simp [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, hi, h1, h2] at h
      | some a2 =>
      obtain ⟨v, lv⟩ := a2
      cases hl : load μ p with
      | none => simp [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem, hi, h1, h2, hl] at h
      | some a3 =>
      obtain ⟨vOld, lOld⟩ := a3
      cases hm : mlab μ p with
      | none => simp [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_mem, hi, h1, h2, hl, hm] at h
      | some lf =>
      rw [writeGap_write hi h1 h2 hl hm] at h
      obtain ⟨⟨f, addr⟩⟩ := p
      obtain ⟨d, hf, hn⟩ := slot_of_load_mlab hl hm
      obtain ⟨μ', hs⟩ := store_exists hf hn (Atm v lOld)
      cases hb : flows lv lf <;> cases hc : flows (join (join LPC lp) lv) (join lf lOld) <;>
        simp only [hb, hc, bne_self_eq_false, Bool.false_eq_true] at h
      · -- the base step goes through, the buggy one is stuck
        rw [fstep_write_none hi h1 h2 hl hm (by rw [run_tmr_Sb_write, hb]; rfl),
          fstep_write hi h1 h2 hl hm (by rw [run_tmr_Sf_write, ite_eq_left hc]) hs]
        simp
      · -- the buggy step goes through, the base one is stuck
        rw [fstep_write hi h1 h2 hl hm (by rw [run_tmr_Sb_write, ite_eq_left hb]) hs,
          fstep_write_none hi h1 h2 hl hm (by rw [run_tmr_Sf_write, hc]; rfl)]
        simp
    all_goals simp [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, hi, h1] at h
  all_goals simp [writeGap, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi] at h

/-- Outside the footprint, the buggy and the base step agree. -/
theorem fstep_eq_of_not_writeGap (st : SState) (h : writeGap st = false) :
    fstep IFC.Sb_OpWrite_5.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, s, r, ⟨j, LPC⟩⟩ := st
  cases hi : nth_error_Z im j with
  | none => simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi]
  | some i =>
  by_cases hw : ∃ r1 r2, i = Write r1 r2
  · obtain ⟨r1, r2, rfl⟩ := hw
    cases hsb : fstep IFC.Sb_OpWrite_5.rules (St im μ s r (PAtm j LPC)) with
    | some st' =>
      obtain ⟨p, lp, v, lv, vOld, lOld, lf, rl, rpc, μ', h1, h2, hl, hm, ht, hs, rfl⟩ :=
        fstep_write_inv hi hsb
      rw [writeGap_write hi h1 h2 hl hm] at h
      rw [run_tmr_Sb_write] at ht
      split at ht
      · rename_i hc
        cases ht
        have hc' : flows (join (join LPC lp) lv) (join lf lOld) = true := by
          simpa [hc] using h
        exact (fstep_write hi h1 h2 hl hm (by rw [run_tmr_Sf_write, ite_eq_left hc']) hs).symm
      · cases ht
    | none =>
      cases hsf : fstep IFC.Sf.rules (St im μ s r (PAtm j LPC)) with
      | none => rfl
      | some st' =>
        obtain ⟨p, lp, v, lv, vOld, lOld, lf, rl, rpc, μ', h1, h2, hl, hm, ht, hs, rfl⟩ :=
          fstep_write_inv hi hsf
        rw [writeGap_write hi h1 h2 hl hm] at h
        rw [run_tmr_Sf_write] at ht
        split at ht
        · rename_i hc
          cases ht
          have hc' : flows lv lf = true := by simpa [hc] using h
          have := fstep_write (s := s) (LPC := LPC) hi h1 h2 hl hm
            (by rw [run_tmr_Sb_write, ite_eq_left hc']) hs
          rw [hsb] at this
          cases this
        · cases ht
  · exact fstep_nonwrite _ i (by simpa [SState_instr_lookup, instr_lookup, st_imem, st_pc] using hi)
      (fun r1 r2 he => hw ⟨r1, r2, he⟩)

theorem fstep_eq_iff (st : SState) :
    fstep IFC.Sb_OpWrite_5.rules st = fstep IFC.Sf.rules st ↔ writeGap st = false := by
  constructor
  · intro he
    cases hg : writeGap st
    · rfl
    · exact absurd he (fstep_ne_of_writeGap st hg)
  · exact fstep_eq_of_not_writeGap st

/-! ## The input -/

/-- Exact footprint: S under both tables agrees exactly outside `inGap` (no validity needed). -/
theorem Sb_eq_Sf_iff (x : Input) : Sb x = Sf x ↔ inGap x = false := by
  obtain ⟨lab, st1, st2⟩ := x
  simp only [Sb, Sf, inGap, Prod.mk.injEq, fstep_eq_iff, Bool.or_eq_false_iff]

/-- Factoring lemma: SSNI_smart reads the table only through S's outputs. -/
theorem propSSNI_smart_eq_of_Sb_eq_Sf {x : Input} (h : Sb x = Sf x) :
    propSSNI_smart IFC.Sb_OpWrite_5.rules x = propSSNI_smart IFC.Sf.rules x := by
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

end IFC.Claims.OpWrite_5
