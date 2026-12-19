import EtnaLean.IFC.Claims.OpStore_3.Pred
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpStore_3: `store`, `load` and the `Store` step

Basic lemmas shared by bug soundness and fix soundness: a `store` succeeds exactly where a `load`
does; what `load` and `mlab` see after a `store`; a `store` that makes an observable cell differ
from the other memory breaks memory indistinguishability (`store_breaks_MemIndist`); and the
`Store` rule of both tables (`run_tmr_Sb_store`, `run_tmr_Sf_store`). Only the lattice, list and
memory lemmas of `IFC.Lib` are used.
-/

namespace IFC.Claims.OpStore_3
open IFC IFC.Lib Value Atom Pointer Ptr_atom SState Instr

/-! ## `store` versus `load` -/

theorem store_of_load {m : memory} {p : Pointer} {old : Atom} (h : load m p = some old)
    (a : Atom) : ∃ m', store m p a = some m' := by
  obtain ⟨⟨i, s⟩, addr⟩ := p
  obtain ⟨lab, data, hf, hn⟩ := load_some h
  simp only at hf hn
  obtain ⟨h0, hlt⟩ := nth_error_Z_some_iff.1 ⟨_, hn⟩
  have hu : update_list_Z data addr a = some (data.set addr.toNat a) := by
    rw [update_list_Z_eq]; simp [h0]; omega
  rw [get_memframe_eq] at hf
  simp only at hf
  cases hfind : m.find s with
  | none => rw [hfind] at hf; cases hf
  | some l =>
    rw [hfind] at hf
    obtain ⟨hi0, hil⟩ := nth_error_Z_some_iff.1 ⟨_, hf⟩
    simp only [store, get_memframe_eq, hfind, hf, hu, Memory.upd_memframe]
    have hl' : update_list_Z l i (memframe.Fr lab (data.set addr.toNat a)) =
        some (l.set i.toNat (memframe.Fr lab (data.set addr.toNat a))) := by
      rw [update_list_Z_eq]; simp [hi0]; omega
    rw [hl']
    exact ⟨_, rfl⟩

theorem load_of_store {m m' : memory} {p : Pointer} {a : Atom} (h : store m p a = some m') :
    ∃ old, load m p = some old := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨lab, data, data', hf, hu, -⟩ := store_some h
  simp only at hf hu
  obtain ⟨h0, hlt, -⟩ := update_list_Z_some hu
  obtain ⟨old, hold⟩ := (nth_error_Z_some_iff (l := data) (n := addr)).2 ⟨h0, by omega⟩
  exact ⟨old, by simp only [load, hf, hold]⟩

theorem store_eq_none_of_load {m : memory} {p : Pointer} (h : load m p = none) (a : Atom) :
    store m p a = none := by
  cases hs : store m p a with
  | none => rfl
  | some m' => obtain ⟨_, ho⟩ := load_of_store hs; rw [h] at ho; cases ho

/-! ## After a `store` -/

theorem load_store_same {m m' : memory} {p : Pointer} {a : Atom} (h : store m p a = some m') :
    load m' p = some a := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨lab, data, data', hf, hu, hm⟩ := store_some h
  simp only at hf hu hm
  simp only [load, hm f, ite_true]
  rw [nth_error_Z_update hu]
  simp

theorem load_store_other {m m' : memory} {p q : Pointer} {a : Atom} (h : store m p a = some m')
    (hne : q ≠ p) : load m' q = load m q := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨g, addr'⟩ := q
  obtain ⟨lab, data, data', hf, hu, hm⟩ := store_some h
  simp only at hf hu hm
  simp only [load]
  rw [hm g]
  by_cases hg : g = f
  · subst hg
    have ha : addr' ≠ addr := fun he => hne (by rw [he])
    simp only [ite_true, hf]
    rw [nth_error_Z_update hu]
    simp [ha]
  · simp [hg]

theorem mlab_store {m m' : memory} {p : Pointer} {a : Atom} (h : store m p a = some m')
    (q : Pointer) : mlab m' q = mlab m q := by
  obtain ⟨f, addr⟩ := p
  obtain ⟨g, addr'⟩ := q
  obtain ⟨lab, data, data', hf, hu, hm⟩ := store_some h
  simp only at hf hu hm
  simp only [mlab]
  rw [hm g]
  by_cases hg : g = f
  · subst hg; simp [hf]
  · simp [hg]

/-! ## Observable cells and memory indistinguishability -/

/-- Two indistinguishable memories hold indistinguishable atoms at a cell whose stamp and frame
label (in the first memory) are observable. -/
theorem load_indist {obs : Label} {m1 m2 : memory} (hm : MemIndist obs m1 m2) {fp : mframe}
    {addr : Int} {lf : Label} {a1 a2 : Atom} (hs : flows fp.2 obs = true)
    (hl : mlab m1 (Ptr fp addr) = some lf) (hlf : flows lf obs = true)
    (h1 : load m1 (Ptr fp addr) = some a1) (h2 : load m2 (Ptr fp addr) = some a2) :
    indist_atom obs a1 a2 = true := by
  obtain ⟨l1, d1, hf1, hn1⟩ := load_some h1
  obtain ⟨l2, d2, hf2, hn2⟩ := load_some h2
  obtain ⟨d, hfl⟩ := mlab_some hl
  simp only at hf1 hn1 hf2 hn2 hfl
  rw [hfl] at hf1
  cases hf1
  obtain ⟨rfl, hd⟩ := indist_frame_iff.1 (MemIndist.frames hm hs hfl hf2)
  exact indist_list_nth_error_Z_some (hd hlf) hn1 hn2

/-- A `store` of `a` into a cell leaves a memory that is distinguishable from any memory `m2` in
which that cell lies in an observable frame (stamp and frame label) and holds an atom observably
different from `a`. -/
theorem store_breaks_MemIndist {obs : Label} {m m' m2 : memory} {fp : mframe} {addr : Int}
    {a old : Atom} {lf : Label} (hst : store m (Ptr fp addr) a = some m')
    (hs : flows fp.2 obs = true) (hl : mlab m2 (Ptr fp addr) = some lf)
    (hlf : flows lf obs = true) (hold : load m2 (Ptr fp addr) = some old)
    (hdiff : indist_atom obs a old = false) : ¬ MemIndist obs m' m2 := by
  intro hm
  have := indist_atom_symm (load_indist hm.symm hs hl hlf hold (load_store_same hst))
  rw [hdiff] at this
  cases this

/-! ## The `Store` rule of the two tables -/

/-- The buggy `Store` rule: side condition `pc ⊑ lf`, the stored atom keeps its own label. -/
theorem run_tmr_Sb_store (lp lf lv LPC : Label) :
    run_tmr Sb_OpStore_3.rules OpCode.OpStore #v[lp, lf, lv] LPC =
      if flows LPC lf then some (some lv, LPC) else none := by
  cases lp <;> cases lf <;> cases LPC <;> rfl

/-- The base `Store` rule: side condition `lp ⊔ pc ⊑ lf`. -/
theorem run_tmr_Sf_store (lp lf lv LPC : Label) :
    run_tmr Sf.rules OpCode.OpStore #v[lp, lf, lv] LPC =
      if flows (join lp LPC) lf then some (some lv, LPC) else none := by
  cases lp <;> cases lf <;> cases LPC <;> rfl

/-- The base side condition implies the buggy one. -/
theorem flows_of_flows_join {lp LPC lf : Label} (h : flows (join lp LPC) lf = true) :
    flows LPC lf = true := by
  revert h; cases lp <;> cases LPC <;> cases lf <;> decide

/-- Under the buggy table, a `Store` through an existing cell of a frame whose label is above
the PC label steps; the stored atom keeps its own label, the PC label is unchanged. -/
theorem fstep_Sb_store {im : imem} {μ μ' : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp : Label} {a : Atom} {lf : Label}
    (hi : nth_error_Z im j = some (Store r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp)) (h2 : registerContent r r2 = some a)
    (hl : mlab μ p = some lf) (hflow : flows LPC lf = true) (hs : store μ p a = some μ') :
    fstep Sb_OpStore_3.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ' σ r (PAtm (j + 1) LPC)) := by
  obtain ⟨v, lv⟩ := a
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl,
    Option.bind_eq_bind, Option.bind_some, run_tmr_Sb_store, hflow, ite_true, hs]

/-- Under the base table, a `Store` whose side condition `lp ⊔ pc ⊑ lf` fails is stuck. -/
theorem fstep_Sf_store_blocked {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp : Label} {a : Atom} {lf : Label}
    (hi : nth_error_Z im j = some (Store r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp)) (h2 : registerContent r r2 = some a)
    (hl : mlab μ p = some lf) (hflow : flows (join lp LPC) lf = false) :
    fstep Sf.rules (St im μ σ r (PAtm j LPC)) = none := by
  obtain ⟨v, lv⟩ := a
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, h1, h2, hl,
    Option.bind_eq_bind, Option.bind_some, run_tmr_Sf_store, hflow, Bool.false_eq_true, ite_false]

end IFC.Claims.OpStore_3
