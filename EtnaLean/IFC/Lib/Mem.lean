import EtnaLean.IFC.Lib.Lists
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC correctness: the memory operations

The association-list map (`find` after `add`), and `get_memframe` after `upd_memframe`,
`Memory.alloc`, `store` and `alloc`; inversion lemmas for `load`, `mlab`, `msize`, `store`, `alloc`.
-/

namespace IFC.Lib
open IFC Value Atom Pointer

/-! ## The map -/

theorem findRaw_addRaw {elt : Type} (k k' : Label) (x : elt) (l : List (Label × elt)) :
    Map.findRaw k' (Map.addRaw k x l) = if k' = k then some x else Map.findRaw k' l := by
  induction l with
  | nil => simp [Map.addRaw, Map.findRaw]
  | cons p l ih =>
    obtain ⟨k0, y⟩ := p
    simp only [Map.addRaw]
    by_cases hk : k = k0
    · subst hk
      by_cases h' : k' = k <;> simp [Map.findRaw, h']
    · simp only [hk, ite_false, Map.findRaw, ih]
      by_cases h1 : k' = k0
      · subst h1; simp [Ne.symm hk]
      · simp [h1]

theorem Map.find_add {elt : Type} (k k' : Label) (x : elt) (m : Map elt) :
    (m.add k x).find k' = if k' = k then some x else m.find k' :=
  findRaw_addRaw k k' x m.this

/-! ## Frames -/

theorem get_memframe_eq {A : Type} (m : mem A) (b : block) :
    Memory.get_memframe m b =
      match m.find b.2 with
      | some bs => nth_error_Z bs b.1
      | none => none := rfl

theorem get_memframe_add {A : Type} (m : mem A) (s : Label) (l : List (memframe A)) (b : block) :
    Memory.get_memframe (m.add s l) b =
      if b.2 = s then nth_error_Z l b.1 else Memory.get_memframe m b := by
  simp only [get_memframe_eq, Map.find_add]
  by_cases h : b.2 = s <;> simp [h]

theorem Memory_next_eq {A : Type} (m : mem A) (s : Label) :
    Memory.next m s = match m.find s with | some bs => (bs.length : Int) | none => 0 := rfl

/-- A block has a frame iff its index is in `0 .. next`. -/
theorem get_memframe_isSome_iff {A : Type} (m : mem A) (b : block) :
    (∃ fr, Memory.get_memframe m b = some fr) ↔ 0 ≤ b.1 ∧ b.1 < Memory.next m b.2 := by
  rw [get_memframe_eq, Memory_next_eq]
  cases m.find b.2 with
  | none => simp
  | some bs => simpa using (nth_error_Z_some_iff (l := bs) (n := b.1))

theorem upd_memframe_some {A : Type} {m m' : mem A} {b : block} {fr : memframe A}
    (h : Memory.upd_memframe m b fr = some m') (b' : block) :
    Memory.get_memframe m' b' = if b' = b then some fr else Memory.get_memframe m b' := by
  obtain ⟨i, s⟩ := b
  simp only [Memory.upd_memframe] at h
  split at h
  · cases h
  · rename_i l hf
    split at h
    · rename_i l' hu
      cases h
      rw [get_memframe_add]
      obtain ⟨i', s'⟩ := b'
      by_cases hs : s' = s
      · subst hs
        simp only [ite_true, nth_error_Z_update hu, Prod.mk.injEq, and_true]
        by_cases hi : i' = i
        · simp [hi]
        · simp [hi, get_memframe_eq, hf]
      · simp [hs]
    · cases h

theorem upd_memframe_isSome {A : Type} {m m' : mem A} {b : block} {fr : memframe A}
    (h : Memory.upd_memframe m b fr = some m') : ∃ fr0, Memory.get_memframe m b = some fr0 := by
  obtain ⟨i, s⟩ := b
  simp only [Memory.upd_memframe] at h
  split at h
  · cases h
  · rename_i l hf
    split at h
    · rename_i l' hu
      obtain ⟨h0, hlt, -⟩ := update_list_Z_some hu
      refine (get_memframe_isSome_iff m (i, s)).2 ⟨h0, ?_⟩
      simp only [Memory_next_eq, hf]; omega
    · cases h

theorem Memory_alloc_eq {A : Type} {m m' : mem A} {s : Label} {fr : memframe A} {b : block}
    (h : Memory.alloc m s fr = (b, m')) :
    b = (Memory.next m s, s) ∧ Memory.get_memframe m b = none ∧
      ∀ b', Memory.get_memframe m' b' = if b' = b then some fr else Memory.get_memframe m b' := by
  simp only [Memory.alloc] at h
  split at h
  · rename_i l hf
    cases h
    refine ⟨by simp [Memory_next_eq, hf], by simp [get_memframe_eq, hf, nth_error_Z_eq], ?_⟩
    intro b'
    obtain ⟨i', s'⟩ := b'
    rw [get_memframe_add]
    by_cases hs : s' = s
    · subst hs
      simp only [ite_true, get_memframe_eq, hf, Prod.mk.injEq, and_true]
      rw [nth_error_Z_eq, nth_error_Z_eq]
      by_cases hi : i' = (l.length : Int)
      · subst hi; simp
      · simp only [hi, ite_false]
        by_cases h0 : 0 ≤ i'
        · simp only [h0, ite_true, List.getElem?_append]
          have : i'.toNat ≠ l.length := by omega
          split
          · rfl
          · rename_i hlt
            rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
        · simp [h0]
    · simp [hs]
  · rename_i hf
    cases h
    refine ⟨by simp [Memory_next_eq, hf], by simp [get_memframe_eq, hf], ?_⟩
    intro b'
    obtain ⟨i', s'⟩ := b'
    rw [get_memframe_add]
    by_cases hs : s' = s
    · subst hs
      simp only [ite_true, get_memframe_eq, hf, Prod.mk.injEq, and_true]
      rw [nth_error_Z_eq]
      by_cases hi : i' = 0
      · subst hi; simp
      · simp only [hi, ite_false]
        by_cases h0 : 0 ≤ i'
        · simp only [h0, ite_true]
          rw [List.getElem?_eq_none]; simp; omega
        · simp [h0]
    · simp [hs]

/-! ## The machine's memory operations -/

theorem load_some {m : memory} {p : Pointer} {a : Atom} (h : load m p = some a) :
    ∃ lab data, Memory.get_memframe m (match p with | Ptr f _ => f) = some (.Fr lab data) ∧
      nth_error_Z data (match p with | Ptr _ i => i) = some a := by
  obtain ⟨f, addr⟩ := p
  simp only [load] at h
  split at h
  · cases h
  · rename_i lab fr hf
    exact ⟨lab, fr, hf, h⟩

theorem mlab_some {m : memory} {p : Pointer} {C : Label} (h : mlab m p = some C) :
    ∃ data, Memory.get_memframe m (match p with | Ptr f _ => f) = some (.Fr C data) := by
  obtain ⟨f, addr⟩ := p
  simp only [mlab] at h
  split at h
  · rename_i l d hf; cases h; exact ⟨d, hf⟩
  · cases h

theorem msize_some {m : memory} {p : Pointer} {n : Nat} (h : msize m p = some n) :
    ∃ lab data, Memory.get_memframe m (match p with | Ptr f _ => f) = some (.Fr lab data) ∧
      n = data.length := by
  obtain ⟨f, addr⟩ := p
  simp only [msize] at h
  split at h
  · rename_i l d hf; cases h; exact ⟨l, d, hf, rfl⟩
  · cases h

theorem store_some {m m' : memory} {p : Pointer} {a : Atom} (h : store m p a = some m') :
    ∃ lab data data', Memory.get_memframe m (match p with | Ptr f _ => f) = some (.Fr lab data) ∧
      update_list_Z data (match p with | Ptr _ i => i) a = some data' ∧
      ∀ b, Memory.get_memframe m' b =
        if b = (match p with | Ptr f _ => f) then some (.Fr lab data') else Memory.get_memframe m b := by
  obtain ⟨f, addr⟩ := p
  simp only [store] at h
  split at h
  · cases h
  · rename_i lab data hf
    split at h
    · cases h
    · rename_i data' hu
      exact ⟨lab, data, data', hf, hu, upd_memframe_some h⟩

theorem alloc_some {size : Int} {lab stamp : Label} {a : Atom} {m m' : memory} {b : mframe}
    (h : alloc size lab stamp a m = some (b, m')) :
    0 ≤ size ∧ b = (Memory.next m stamp, stamp) ∧ Memory.get_memframe m b = none ∧
      ∀ b', Memory.get_memframe m' b' =
        if b' = b then some (.Fr lab (List.replicate size.toNat a)) else Memory.get_memframe m b' := by
  simp only [alloc, zreplicate] at h
  split at h
  · rename_i fr hz
    split at hz
    · cases hz
    · rename_i hs
      cases hz
      simp only [Option.some.injEq] at h
      obtain ⟨h1, h2, h3⟩ := Memory_alloc_eq h
      exact ⟨by omega, h1, h2, h3⟩
  · cases h

end IFC.Lib
