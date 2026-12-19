import EtnaLean.IFC.Claims.OpWrite_7.Pred
import EtnaLean.IFC.Lib.Mem
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpWrite_7: the step S, and the `Write` step under both tables

`Sb x` / `Sf x`: one machine step of both states of the input under the buggy / base table (the
outputs `propSSNI_smart` reads). The two tables differ only in `Write`'s side condition: the base
`pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld`, the bug `lv ⊑ lf ⊔ lOld` (the PC label and the pointer label are
dropped); both label the stored atom `lOld` and keep the PC label (`run_tmr_Sb_write`,
`run_tmr_Sf_write`). A `Write` step is the five lookups it makes and a store (`fstep_write`,
`fstep_write_inv`). A store succeeds where `load` finds a cell (`store_of_load`), changes `load`
only at the stored pointer (`load_store`) and no frame label (`mlab_store`).

Only basic library lemmas are used here (`Lib/Mem.lean`, `Lib/Lists.lean`, `Lib/Indist.lean`).
-/

namespace IFC.Claims.OpWrite_7
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- S under the buggy table: one step of both states. -/
def Sb (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sb_OpWrite_7.rules st1, fstep IFC.Sb_OpWrite_7.rules st2)

/-- S under the base table: one step of both states. -/
def Sf (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## The `Write` rule of both tables -/

theorem run_tmr_Sb_write (lp lf lv lOld pc : Label) :
    run_tmr IFC.Sb_OpWrite_7.rules .OpWrite #v[lp, lf, lv, lOld] pc =
      if flows lv (join lf lOld) then some (some lOld, pc) else none := by
  show (match flows lv (join lf lOld) with
    | false => none | true => some (some lOld, pc)) = _
  cases flows lv (join lf lOld) <;> rfl

theorem run_tmr_Sf_write (lp lf lv lOld pc : Label) :
    run_tmr IFC.Sf.rules .OpWrite #v[lp, lf, lv, lOld] pc =
      if flows (join (join pc lp) lv) (join lf lOld) then some (some lOld, pc) else none := by
  show (match flows (join (join pc lp) lv) (join lf lOld) with
    | false => none | true => some (some lOld, pc)) = _
  cases flows (join (join pc lp) lv) (join lf lOld) <;> rfl

/-! ## A `Write` step, under any table -/

theorem fstep_write {t : table} {im : imem} {μ μ' : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp lv lOld lf rl rpc : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf)
    (ht : run_tmr t .OpWrite #v[lp, lf, lv, lOld] LPC = some (some rl, rpc))
    (hs : store μ p (Atm v rl) = some μ') :
    fstep t (St im μ s r (PAtm j LPC)) = some (St im μ' s r (PAtm (j + 1) rpc)) := by
  simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl, hm, ht, hs]

theorem fstep_write_inv {t : table} {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {st' : SState}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h : fstep t (St im μ s r (PAtm j LPC)) = some st') :
    ∃ p lp v lv vOld lOld lf rl rpc μ',
      registerContent r r1 = some (Atm (Vptr p) lp) ∧ registerContent r r2 = some (Atm v lv) ∧
      load μ p = some (Atm vOld lOld) ∧ mlab μ p = some lf ∧
      run_tmr t .OpWrite #v[lp, lf, lv, lOld] LPC = some (some rl, rpc) ∧
      store μ p (Atm v rl) = some μ' ∧ st' = St im μ' s r (PAtm (j + 1) rpc) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some] at h
  split at h
  · rename_i p lp v lv h1 h2
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨vOld, lOld⟩, hl, h⟩ := h
    simp only at h
    obtain ⟨lf, hm, h⟩ := h
    split at h
    · rename_i rl rpc ht
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨μ', hs, h⟩ := h
      cases h
      exact ⟨p, lp, v, lv, vOld, lOld, lf, rl, rpc, μ', h1, h2, hl, hm, ht, hs, rfl⟩
    · cases h
  · cases h

/-! ## Stores -/

/-- A store into a cell that `load` finds succeeds. -/
theorem store_of_load {m : memory} {p : Pointer} {old : Atom} (hl : load m p = some old)
    (a : Atom) : ∃ m', store m p a = some m' := by
  obtain ⟨⟨i, s⟩, addr⟩ := p
  obtain ⟨lf, d, hf, hn⟩ := load_some hl
  simp only at hf hn
  obtain ⟨h0, hlt⟩ := nth_error_Z_some_iff.1 ⟨_, hn⟩
  have hu : update_list_Z d addr a = some (d.set addr.toNat a) := by
    rw [update_list_Z_eq, ite_eq_left ⟨h0, by omega⟩]
  have hf' := hf
  rw [get_memframe_eq] at hf'
  cases hfind : m.find s with
  | none => simp [hfind] at hf'
  | some l =>
    simp only [hfind] at hf'
    obtain ⟨hi0, hil⟩ := nth_error_Z_some_iff.1 ⟨_, hf'⟩
    have hu' : update_list_Z l i (.Fr lf (d.set addr.toNat a)) =
        some (l.set i.toNat (.Fr lf (d.set addr.toNat a))) := by
      rw [update_list_Z_eq, ite_eq_left ⟨hi0, by omega⟩]
    exact ⟨_, by simp only [store, hf, hu, Memory.upd_memframe, hfind, hu']; rfl⟩

/-- After a store, `load` sees the stored atom at the stored pointer and nothing else changes. -/
theorem load_store {m m' : memory} {p : Pointer} {a : Atom} (h : store m p a = some m')
    (q : Pointer) : load m' q = if q = p then some a else load m q := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨lab, data, data', hfr, hu, hm⟩ := store_some h
  simp only at hfr hu hm
  obtain ⟨g, k⟩ := q
  by_cases hg : g = f
  · subst hg
    simp only [load, hm, ite_true, hfr, nth_error_Z_update hu k, Ptr.injEq, true_and]
  · simp only [load, hm, hg, ite_false, Ptr.injEq, false_and]

/-- A store changes no frame label. -/
theorem mlab_store {m m' : memory} {p : Pointer} {a : Atom} (h : store m p a = some m')
    (q : Pointer) : mlab m' q = mlab m q := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨lab, data, data', hfr, hu, hm⟩ := store_some h
  simp only at hfr hu hm
  obtain ⟨g, k⟩ := q
  by_cases hg : g = f
  · subst hg; simp only [mlab, hm, ite_true, hfr]
  · simp only [mlab, hm, hg, ite_false]

/-! ## Indistinguishable memories, at one cell -/

/-- At a cell whose block stamp and frame label are observable, indistinguishable memories hold
indistinguishable atoms. -/
theorem memIndist_load {lab : Label} {m1 m2 : memory} (h : MemIndist lab m1 m2) {f : mframe}
    {addr : Int} (hst : flows f.2 lab = true) {lf : Label} (hm : mlab m1 (Ptr f addr) = some lf)
    (hlf : flows lf lab = true) {a1 : Atom} (hl : load m1 (Ptr f addr) = some a1) :
    ∃ a2, load m2 (Ptr f addr) = some a2 ∧ indist_atom lab a1 a2 = true := by
  obtain ⟨d1, hf1⟩ := mlab_some hm
  simp only at hf1
  have hfr := h f hst
  rw [hf1] at hfr
  cases hf2 : Memory.get_memframe m2 f with
  | none => rw [hf2] at hfr; simp [indist_option] at hfr
  | some fr2 =>
    obtain ⟨lf2, d2⟩ := fr2
    rw [hf2, indist_option_some_some, indist_frame_iff] at hfr
    obtain ⟨-, hd⟩ := hfr
    simp only [load, hf1] at hl
    have := indist_list_nth_error_Z (hd hlf) addr
    rw [hl] at this
    cases hn2 : nth_error_Z d2 addr with
    | none => rw [hn2] at this; simp [indist_option] at this
    | some a2 => rw [hn2] at this; exact ⟨a2, by simp only [load, hf2, hn2], this⟩

end IFC.Claims.OpWrite_7
