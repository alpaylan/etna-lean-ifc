import EtnaLean.IFC.Claims.OpWrite_6.Pred
import EtnaLean.IFC.Lib.Mem
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpWrite_6: the step S, and the `Write` step under both tables

`Sb x` / `Sf x`: one machine step of both states of the input under the buggy / base table (the
outputs `propSSNI_smart` reads). The two tables differ only in `Write`'s side condition: the base
`pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld`, the bug `lv ⊑ lOld` (the PC, pointer and frame labels are dropped);
both label the stored atom `lOld` and keep the PC label (`run_tmr_Sb_write`, `run_tmr_Sf_write`).
A `Write` step is the five lookups it makes and a store (`fstep_write`); a store at a slot that
`load` finds succeeds (`store_exists`) and leaves every other slot as it was (`store_other_slot`).

Only basic library lemmas are used here (`Lib/Mem.lean`, `Lib/Lists.lean`, `Lib/Indist.lean`).
-/

namespace IFC.Claims.OpWrite_6
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- S under the buggy table: one step of both states. -/
def Sb (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sb_OpWrite_6.rules st1, fstep IFC.Sb_OpWrite_6.rules st2)

/-- S under the base table: one step of both states. -/
def Sf (x : Input) : Option SState × Option SState :=
  match x with
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-! ## The `Write` rule of both tables -/

theorem run_tmr_Sb_write (lp lf lv lOld pc : Label) :
    run_tmr IFC.Sb_OpWrite_6.rules .OpWrite #v[lp, lf, lv, lOld] pc =
      if flows lv lOld then some (some lOld, pc) else none := by
  show (match flows lv lOld with
    | false => none | true => some (some lOld, pc)) = _
  cases flows lv lOld <;> rfl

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

/-- A `Write` step whose rule fails is stuck. -/
theorem fstep_write_stuck {t : table} {im : imem} {μ : memory} {s : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp lv lOld lf : Label} {v vOld : Value}
    (hi : nth_error_Z im j = some (Write r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp))
    (h2 : registerContent r r2 = some (Atm v lv))
    (hl : load μ p = some (Atm vOld lOld)) (hm : mlab μ p = some lf)
    (ht : run_tmr t .OpWrite #v[lp, lf, lv, lOld] LPC = none) :
    fstep t (St im μ s r (PAtm j LPC)) = none := by
  simp [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl, hm, ht]

/-! ## Memory and list lookups -/

/-- A store into a slot that exists succeeds, and the slot then holds the stored atom. -/
theorem store_exists {m : memory} {f : mframe} {addr : Int} {lf : Label} {d : List Atom}
    {old : Atom} (hf : Memory.get_memframe m f = some (.Fr lf d))
    (hn : nth_error_Z d addr = some old) (a : Atom) :
    ∃ m' d', store m (Ptr f addr) a = some m' ∧ Memory.get_memframe m' f = some (.Fr lf d') ∧
      nth_error_Z d' addr = some a := by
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
    refine ⟨_, d.set addr.toNat a, hs, ?_, ?_⟩
    · rw [upd_memframe_some hupd (i, s), ite_eq_left rfl]
    · rw [nth_error_Z_update hu addr, ite_eq_left rfl]

/-- A store through one pointer leaves the slot of every other pointer as it was. -/
theorem store_other_slot {m m' : memory} {p : Pointer} {a : Atom} (hs : store m p a = some m')
    {f : mframe} {addr : Int} (hp : Ptr f addr ≠ p) {lf : Label} {d : List Atom} {old : Atom}
    (hf : Memory.get_memframe m f = some (.Fr lf d)) (hn : nth_error_Z d addr = some old) :
    ∃ d', Memory.get_memframe m' f = some (.Fr lf d') ∧ nth_error_Z d' addr = some old := by
  obtain ⟨f2, addr2⟩ := p
  obtain ⟨lab, data, data', hf2, hu, hm'⟩ := store_some hs
  simp only at hf2 hu hm'
  rw [hm' f]
  by_cases hfe : f = f2
  · subst hfe
    rw [hf] at hf2
    cases hf2
    refine ⟨data', by simp, ?_⟩
    rw [nth_error_Z_update hu addr, ite_eq_right_iff.2 (fun (he : addr = addr2) => absurd (he ▸ rfl) hp)]
    exact hn
  · exact ⟨d, by rw [ite_eq_right_iff.2 (fun he => absurd he hfe)]; exact hf, hn⟩

theorem indist_list_nth_some {A : Type} {ind : Label → A → A → Bool} {lab : Label}
    {l1 l2 : List A} (h : indist_list ind lab l1 l2 = true) {n : Int} {a1 : A}
    (h1 : nth_error_Z l1 n = some a1) : ∃ a2, nth_error_Z l2 n = some a2 ∧ ind lab a1 a2 = true := by
  have := indist_list_nth_error_Z h n
  rw [h1] at this
  cases h2 : nth_error_Z l2 n with
  | none => rw [h2] at this; simp [indist_option] at this
  | some a2 => rw [h2] at this; exact ⟨a2, rfl, this⟩

theorem memIndist_frame_some {lab : Label} {m1 m2 : memory} (h : MemIndist lab m1 m2) {b : mframe}
    (hb : flows b.2 lab = true) {f1 : frame} (h1 : Memory.get_memframe m1 b = some f1) :
    ∃ f2, Memory.get_memframe m2 b = some f2 ∧ indist_frame lab f1 f2 = true := by
  have := h b hb
  rw [h1] at this
  cases h2 : Memory.get_memframe m2 b with
  | none => rw [h2] at this; simp [indist_option] at this
  | some f2 => rw [h2] at this; exact ⟨f2, rfl, this⟩

end IFC.Claims.OpWrite_6
