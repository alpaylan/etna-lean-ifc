import EtnaLean.IFC.Claims.OpWrite_5.Pred
import EtnaLean.IFC.Lib.Mem
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpWrite_5: the step S, and the `Write` step under both tables

`Sb x` / `Sf x`: one machine step of both states of the input under the buggy / base table (the
outputs `propSSNI_smart` reads). The two tables differ only in `Write`'s side condition: the base
`pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld`, the bug `lv ⊑ lf` (the PC label, the pointer label and the old label
are dropped); both label the stored atom `lOld` and keep the PC label (`run_tmr_Sb_write`,
`run_tmr_Sf_write`). A `Write` step is the five lookups it makes and a store (`fstep_write`,
`fstep_write_none`, `fstep_write_inv`); a store at a slot that `load` finds succeeds
(`store_exists`), changes that slot (`store_cell`) and no other (`store_other`).

Only basic library lemmas are used here (`Lib/Mem.lean`, `Lib/Lists.lean`, `Lib/Indist.lean`).
-/

namespace IFC.Claims.OpWrite_5
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- S under the buggy table: one step of both states. -/
def Sb (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sb_OpWrite_5.rules st1, fstep IFC.Sb_OpWrite_5.rules st2)

/-- S under the base table: one step of both states. -/
def Sf (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## The `Write` rule of both tables -/

theorem run_tmr_Sb_write (lp lf lv lOld pc : Label) :
    run_tmr IFC.Sb_OpWrite_5.rules .OpWrite #v[lp, lf, lv, lOld] pc =
      if flows lv lf then some (some lOld, pc) else none := by
  show (match flows lv lf with
    | false => none | true => some (some lOld, pc)) = _
  cases flows lv lf <;> rfl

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

theorem fstep_write_none {t : table} {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf)
    (ht : run_tmr t .OpWrite #v[lp, lf, lv, lOld] LPC = none) :
    fstep t (St im μ s r (PAtm j LPC)) = none := by
  simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl, hm, ht]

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

/-! ## Memory lookups and stores -/

/-- `load` and `mlab` at a pointer find its frame and slot. -/
theorem slot_of_load_mlab {m : memory} {f : mframe} {addr : Int} {a : Atom} {lf : Label}
    (hl : load m (Ptr f addr) = some a) (hm : mlab m (Ptr f addr) = some lf) :
    ∃ d, Memory.get_memframe m f = some (.Fr lf d) ∧ nth_error_Z d addr = some a := by
  obtain ⟨lab0, d, hf, hn⟩ := load_some hl
  obtain ⟨d', hf'⟩ := mlab_some hm
  simp only at hf hn hf'
  rw [hf] at hf'
  cases hf'
  exact ⟨d, hf, hn⟩

/-- A store into a slot that exists succeeds. -/
theorem store_exists {m : memory} {f : mframe} {addr : Int} {lf : Label} {d : List Atom}
    {old : Atom} (hf : Memory.get_memframe m f = some (.Fr lf d))
    (hn : nth_error_Z d addr = some old) (a : Atom) : ∃ m', store m (Ptr f addr) a = some m' := by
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
    exact ⟨m.add s (l.set i.toNat fr), by simp only [store, hf, hu, hupd, fr]⟩

/-- After a store, the stored slot holds the stored atom (the frame keeps its label). -/
theorem store_cell {m m' : memory} {f : mframe} {addr : Int} {a : Atom} {lf : Label}
    {d : List Atom} (hs : store m (Ptr f addr) a = some m')
    (hf : Memory.get_memframe m f = some (.Fr lf d)) :
    ∃ d', Memory.get_memframe m' f = some (.Fr lf d') ∧ nth_error_Z d' addr = some a := by
  obtain ⟨lab0, data, data', hf0, hu, hall⟩ := store_some hs
  simp only at hf0 hu hall
  rw [hf] at hf0
  cases hf0
  exact ⟨data', by rw [hall f, ite_eq_left rfl], by rw [nth_error_Z_update hu addr, ite_eq_left rfl]⟩

/-- A store leaves every other slot as it was. -/
theorem store_other {m m' : memory} {f f2 : mframe} {addr addr2 : Int} {a b : Atom} {lf : Label}
    {d : List Atom} (hs : store m (Ptr f2 addr2) a = some m')
    (hf : Memory.get_memframe m f = some (.Fr lf d)) (hn : nth_error_Z d addr = some b)
    (hne : Ptr f addr ≠ Ptr f2 addr2) :
    ∃ d', Memory.get_memframe m' f = some (.Fr lf d') ∧ nth_error_Z d' addr = some b := by
  obtain ⟨lab0, data, data', hf0, hu, hall⟩ := store_some hs
  simp only at hf0 hu hall
  by_cases hff : f = f2
  · subst hff
    rw [hf] at hf0
    cases hf0
    have ha : addr ≠ addr2 := fun h => hne (by rw [h])
    exact ⟨data', by rw [hall f, ite_eq_left rfl],
      by rw [nth_error_Z_update hu addr, ite_eq_right ha, hn]⟩
  · exact ⟨d, by rw [hall f, ite_eq_right hff, hf], hn⟩

theorem indist_list_nth_some {A : Type} {ind : Label → A → A → Bool} {lab : Label}
    {l1 l2 : List A} (h : indist_list ind lab l1 l2 = true) {n : Int} {a1 : A}
    (h1 : nth_error_Z l1 n = some a1) : ∃ a2, nth_error_Z l2 n = some a2 ∧ ind lab a1 a2 = true := by
  have := indist_list_nth_error_Z h n
  rw [h1] at this
  cases h2 : nth_error_Z l2 n with
  | none => rw [h2] at this; simp [indist_option] at this
  | some a2 => rw [h2] at this; exact ⟨a2, rfl, this⟩

/-- An observable slot (stamp, frame label and atom label observable) of one memory is the same
slot, with the same atom, in every indistinguishable memory. -/
theorem memIndist_cell {lab : Label} {m1 m2 : memory} (h : MemIndist lab m1 m2) {f : mframe}
    {addr : Int} {lf l : Label} {v : Value} {d1 : List Atom} (hst : flows f.2 lab = true)
    (hlf : flows lf lab = true) (hl : flows l lab = true)
    (hf1 : Memory.get_memframe m1 f = some (.Fr lf d1))
    (hn1 : nth_error_Z d1 addr = some (Atm v l)) :
    ∃ d2, Memory.get_memframe m2 f = some (.Fr lf d2) ∧ nth_error_Z d2 addr = some (Atm v l) := by
  have hb := h f hst
  rw [hf1] at hb
  cases hf2 : Memory.get_memframe m2 f with
  | none => rw [hf2] at hb; simp [indist_option] at hb
  | some f2 =>
    rw [hf2, indist_option_some_some] at hb
    obtain ⟨lf2, d2⟩ := f2
    obtain ⟨rfl, hd⟩ := indist_frame_iff.1 hb
    obtain ⟨⟨v2, l2⟩, hn2, hat⟩ := indist_list_nth_some (hd hlf) hn1
    obtain ⟨rfl, hv⟩ := indist_atom_iff.1 hat
    cases hv hl
    exact ⟨d2, rfl, hn2⟩

end IFC.Claims.OpWrite_5
