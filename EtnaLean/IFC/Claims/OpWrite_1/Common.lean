import EtnaLean.IFC.Claims.OpWrite_1.Pred
import EtnaLean.IFC.Lib.Mem
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpWrite_1: the step S, and the `Write` step under both tables

`Sb x` / `Sf x`: one machine step of both states of the input under the buggy / base table (the
outputs `propSSNI_smart` reads). The two tables differ only in `Write`'s side condition: the base
`(pc ⊔ lp ⊔ lv) ⊑ (lf ⊔ lOld)`, the bug `TRUE`; both label the stored atom `lOld` and keep the PC
label (`run_tmr_Sb_write`, `run_tmr_Sf_write`). A `Write` step is the four lookups it makes and a
store (`fstep_write`, `fstep_write_inv`); a store at a slot that `load` finds succeeds
(`store_exists`), and leaves every other slot as it was (`load_store`, `mlab_store`).

Only basic library lemmas are used here (`Lib/Mem.lean`, `Lib/Lists.lean`).
-/

namespace IFC.Claims.OpWrite_1
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- S under the buggy table: one step of both states. -/
def Sb (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sb_OpWrite_1.rules st1, fstep IFC.Sb_OpWrite_1.rules st2)

/-- S under the base table: one step of both states. -/
def Sf (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## The `Write` rule of both tables -/

theorem run_tmr_Sb_write (lp lf lv lOld pc : Label) :
    run_tmr IFC.Sb_OpWrite_1.rules .OpWrite #v[lp, lf, lv, lOld] pc = some (some lOld, pc) := rfl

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

/-- A store into a slot that exists succeeds, and the slot then holds the stored atom. -/
theorem store_exists {m : memory} {f : mframe} {addr : Int} {lf : Label} {d : List Atom}
    {old : Atom} (hf : Memory.get_memframe m f = some (.Fr lf d))
    (hn : nth_error_Z d addr = some old) (a : Atom) :
    ∃ m', store m (Ptr f addr) a = some m' := by
  obtain ⟨h0, hlt⟩ := nth_error_Z_some_iff.1 ⟨_, hn⟩
  have hu : update_list_Z d addr a = some (d.set addr.toNat a) := by
    rw [update_list_Z_eq, ite_eq_left ⟨h0, by omega⟩]
  obtain ⟨i, s⟩ := f
  have hf' := hf
  rw [get_memframe_eq] at hf'
  cases hfind : m.find s with
  | none => simp [hfind] at hf'
  | some l =>
    simp only [hfind] at hf'
    obtain ⟨hi0, hil⟩ := nth_error_Z_some_iff.1 ⟨_, hf'⟩
    let fr : frame := .Fr lf (d.set addr.toNat a)
    have hu' : update_list_Z l i fr = some (l.set i.toNat fr) := by
      rw [update_list_Z_eq, ite_eq_left ⟨hi0, by omega⟩]
    have hupd : Memory.upd_memframe m (i, s) fr = some (m.add s (l.set i.toNat fr)) := by
      simp only [Memory.upd_memframe, hfind, hu']
    have hs : store m (Ptr (i, s) addr) a = some (m.add s (l.set i.toNat fr)) := by
      simp only [store, hf, hu, hupd, fr]
    exact ⟨_, hs⟩

/-- A store into a slot that `load` and `mlab` find succeeds. -/
theorem store_of_load {m : memory} {p : Pointer} {old : Atom} {lf : Label}
    (hl : load m p = some old) (hm : mlab m p = some lf) (a : Atom) :
    ∃ m', store m p a = some m' := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨lab0, d, hf, hn⟩ := load_some hl
  exact store_exists hf hn a

/-- After a store at `p'`, the slot at `p` holds the stored atom if `p = p'`, and its old atom
otherwise. -/
theorem load_store {m m' : memory} {p p' : Pointer} {a old : Atom} (hs : store m p' a = some m')
    (hl : load m p = some old) : load m' p = some (if p = p' then a else old) := by
  obtain ⟨f, i⟩ := p
  obtain ⟨f', i'⟩ := p'
  obtain ⟨lab, data, data', hf', hu, hall⟩ := store_some hs
  obtain ⟨lab0, d, hf, hn⟩ := load_some hl
  simp only at hf' hu hall hf hn
  by_cases hff : f = f'
  · subst hff
    rw [hf] at hf'
    cases hf'
    simp only [load, hall, ite_true, nth_error_Z_update hu, hn, Ptr.injEq, true_and]
    by_cases hii : i = i' <;> simp [hii]
  · simp only [load, hall, hff, ite_false, hf, hn, Ptr.injEq, false_and]

/-- A store leaves every frame label as it was. -/
theorem mlab_store {m m' : memory} {p p' : Pointer} {a : Atom} {lf : Label}
    (hs : store m p' a = some m') (hm : mlab m p = some lf) : mlab m' p = some lf := by
  obtain ⟨f, i⟩ := p
  obtain ⟨f', i'⟩ := p'
  obtain ⟨lab, data, data', hf', hu, hall⟩ := store_some hs
  obtain ⟨d, hf⟩ := mlab_some hm
  simp only at hf' hu hall hf
  by_cases hff : f = f'
  · subst hff
    rw [hf] at hf'
    cases hf'
    simp only [mlab, hall, ite_true]
  · simp only [mlab, hall, hff, ite_false, hf]

end IFC.Claims.OpWrite_1
