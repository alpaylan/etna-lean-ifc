import EtnaLean.IFC.Lib.Indist
/-!
# IFC correctness: memory operations and indistinguishability

A store that leaves an observer's view unchanged (into a frame with a non-observable label, or
replacing an atom by an indistinguishable one) gives an indistinguishable memory
(`store_indist_self`); stores of indistinguishable atoms at the same pointer of indistinguishable
memories give indistinguishable memories (`store_indist_same`). An allocation at a non-observable
stamp gives an indistinguishable memory (`alloc_indist_self`); the same allocation at an
observable stamp of indistinguishable memories returns the same block and indistinguishable
memories (`alloc_indist_same`).
-/

namespace IFC.Lib
open IFC Value Atom Pointer

variable {obs : Label}

theorem indist_list_set_self {l : List Atom} {n : Nat} {old a : Atom} (hn : l[n]? = some old)
    (ha : indist_atom obs old a = true) : indist_list indist_atom obs l (l.set n a) = true := by
  have hlt : n < l.length := (List.getElem?_eq_some_iff.1 hn).1
  have hold : l[n] = old := (List.getElem?_eq_some_iff.1 hn).2
  have := indist_list_set (indist_list_refl (ind := indist_atom) (lab := obs) indist_atom_refl l) n ha
  rw [← hold, List.set_getElem_self hlt] at this
  exact this

theorem store_indist_self {m m' : memory} {fp : mframe} {addr : Int} {a : Atom}
    (h : store m (Ptr fp addr) a = some m')
    (hc : ∀ lab data old, Memory.get_memframe m fp = some (.Fr lab data) →
      nth_error_Z data addr = some old → flows lab obs = true → indist_atom obs old a = true) :
    MemIndist obs m m' := by
  obtain ⟨lab, data, data', hfr, hu, hm⟩ := store_some h
  simp only at hfr hu hm
  intro b hb
  rw [hm b]
  split
  · rename_i he
    subst he
    rw [hfr, indist_option_some_some, indist_frame_iff]
    refine ⟨rfl, fun hl => ?_⟩
    obtain ⟨h0, hlt, rfl⟩ := update_list_Z_some hu
    have hn : nth_error_Z data addr = some data[addr.toNat] := by
      rw [nth_error_Z_eq, ite_eq_left h0]; exact List.getElem?_eq_getElem hlt
    exact indist_list_set_self (List.getElem?_eq_getElem hlt) (hc lab data _ hfr hn hl)
  · exact indist_option_refl (fun f => indist_frame_refl f) _

theorem store_indist_same {m1 m2 m1' m2' : memory} (hm : MemIndist obs m1 m2) {fp : mframe}
    {addr : Int} {a1 a2 : Atom} (h1 : store m1 (Ptr fp addr) a1 = some m1')
    (h2 : store m2 (Ptr fp addr) a2 = some m2')
    (ha : ∀ lab data, flows fp.2 obs = true → Memory.get_memframe m1 fp = some (.Fr lab data) →
      flows lab obs = true → indist_atom obs a1 a2 = true) :
    MemIndist obs m1' m2' := by
  obtain ⟨lab1, data1, data1', hfr1, hu1, hm1⟩ := store_some h1
  obtain ⟨lab2, data2, data2', hfr2, hu2, hm2⟩ := store_some h2
  simp only at hfr1 hu1 hm1 hfr2 hu2 hm2
  intro b hb
  rw [hm1 b, hm2 b]
  split
  · rename_i he
    subst he
    have hf := hm.frames hb hfr1 hfr2
    rw [indist_frame_iff] at hf
    obtain ⟨rfl, hd⟩ := hf
    rw [indist_option_some_some, indist_frame_iff]
    exact ⟨rfl, fun hl => indist_list_update_list_Z (hd hl) (ha lab1 data1 hb hfr1 hl) hu1 hu2⟩
  · exact hm b hb

theorem alloc_indist_self {m m' : memory} {i : Int} {Ll stamp : Label} {a : Atom} {b : mframe}
    (h : IFC.alloc i Ll stamp a m = some (b, m')) (hs : flows stamp obs = false) :
    MemIndist obs m m' := by
  obtain ⟨-, hb, -, hm⟩ := alloc_some h
  intro b' hb'
  rw [hm b']
  have : b' ≠ b := by
    rintro rfl
    rw [hb] at hb'
    simp [hs] at hb'
  rw [ite_eq_right this]
  exact indist_option_refl (fun f => indist_frame_refl f) _

theorem alloc_indist_same {m1 m2 m1' m2' : memory} (hm : MemIndist obs m1 m2) {i : Int}
    {Ll stamp : Label} {a : Atom} {b1 b2 : mframe}
    (h1 : IFC.alloc i Ll stamp a m1 = some (b1, m1'))
    (h2 : IFC.alloc i Ll stamp a m2 = some (b2, m2')) (hs : flows stamp obs = true) :
    b1 = b2 ∧ MemIndist obs m1' m2' := by
  obtain ⟨-, hb1, -, hm1⟩ := alloc_some h1
  obtain ⟨-, hb2, -, hm2⟩ := alloc_some h2
  have heq : b1 = b2 := by rw [hb1, hb2, hm.next_eq hs]
  subst heq
  refine ⟨rfl, fun b hb => ?_⟩
  rw [hm1 b, hm2 b]
  split
  · exact indist_option_refl (fun f => indist_frame_refl f) _
  · exact hm b hb

end IFC.Lib
