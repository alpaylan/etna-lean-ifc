import EtnaLean.IFC.Claims.OpStore_2.Pred
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpStore_2: `store`, `load` and the `Store` step

Basic lemmas shared by bug soundness and fix soundness: a `store` succeeds exactly where a `load`
does; what `load` and `mlab` see after a `store`; two indistinguishable memories hold
indistinguishable atoms at an observable slot (`load_indist`); and the `Store` step of both
tables (`fstep_Sb_store`, `fstep_Sf_store_blocked`). Only the lattice, list and memory lemmas of
`IFC.Lib` are used.
-/

namespace IFC.Claims.OpStore_2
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

/-! ## Observable slots and memory indistinguishability -/

/-- Two indistinguishable memories hold indistinguishable atoms at a slot whose stamp and frame
label are observable. -/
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

theorem indist_mem_of_indist {obs : Label} {st1 st2 : SState} (h : indist obs st1 st2 = true) :
    MemIndist obs (st_mem st1) (st_mem st2) := by
  unfold indist at h
  simp only [Bool.and_eq_true] at h
  exact indist_mem_iff.1 h.1.2

/-! ## The `Store` step -/

/-- The buggy `Store` rule: side condition `lp ⊑ lf` only, the stored atom keeps its own label. -/
theorem run_tmr_Sb_store (lp lf lv LPC : Label) :
    run_tmr Sb_OpStore_2.rules OpCode.OpStore #v[lp, lf, lv] LPC =
      if flows lp lf then some (some lv, LPC) else none := by
  cases lp <;> cases lf <;> cases LPC <;> rfl

/-- The base `Store` rule: side condition `lp ⊔ pc ⊑ lf`. -/
theorem run_tmr_Sf_store (lp lf lv LPC : Label) :
    run_tmr Sf.rules OpCode.OpStore #v[lp, lf, lv] LPC =
      if flows (join lp LPC) lf then some (some lv, LPC) else none := by
  cases lp <;> cases lf <;> cases LPC <;> rfl

/-- Under the buggy table, a `Store` through an existing slot with `lp ⊑ lf` steps, whatever the
PC label: the stored atom keeps its own label, and the PC label is unchanged. -/
theorem fstep_Sb_store {im : imem} {μ μ' : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} {p : Pointer} {lp : Label} {a : Atom} {lf : Label}
    (hi : nth_error_Z im j = some (Store r1 r2))
    (h1 : registerContent r r1 = some (Atm (Vptr p) lp)) (h2 : registerContent r r2 = some a)
    (hl : mlab μ p = some lf) (hflow : flows lp lf = true) (hs : store μ p a = some μ') :
    fstep Sb_OpStore_2.rules (St im μ σ r (PAtm j LPC)) =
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

end IFC.Claims.OpStore_2
