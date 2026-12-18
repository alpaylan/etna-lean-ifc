import EtnaLean.IFC.Indist
/-!
# IFC correctness: the list helpers

`nth_error_Z` / `update_list_Z` (index access and update at an `Int` index), and the pointwise
lifting `indist_list` of a relation: its equations, and how it commutes with access and update.
-/

namespace IFC.Lib
open IFC

/-! ## `update_list` and `nth_error_Z` -/

theorem update_list_eq {A : Type} (l : List A) (n : Nat) (y : A) :
    update_list l n y = if n < l.length then some (l.set n y) else none := by
  induction l generalizing n with
  | nil => simp [update_list]
  | cons a l ih =>
    cases n with
    | zero => simp [update_list]
    | succ n =>
      simp only [update_list, ih, List.length_cons, List.set_cons_succ]
      by_cases h : n < l.length
      · simp [h]
      · simp [h]

theorem update_list_Z_eq {A : Type} (l : List A) (i : Int) (y : A) :
    update_list_Z l i y = if 0 ≤ i ∧ i.toNat < l.length then some (l.set i.toNat y) else none := by
  unfold update_list_Z
  rw [update_list_eq]
  by_cases h : i < 0
  · simp [h]; omega
  · have : 0 ≤ i := by omega
    simp [h, this]

theorem update_list_Z_some {A : Type} {l l' : List A} {i : Int} {y : A}
    (h : update_list_Z l i y = some l') : 0 ≤ i ∧ i.toNat < l.length ∧ l' = l.set i.toNat y := by
  rw [update_list_Z_eq] at h
  split at h
  · rename_i hc; cases h; exact ⟨hc.1, hc.2, rfl⟩
  · cases h

theorem update_list_Z_length {A : Type} {l l' : List A} {i : Int} {y : A}
    (h : update_list_Z l i y = some l') : l'.length = l.length := by
  obtain ⟨_, _, rfl⟩ := update_list_Z_some h
  simp

theorem nth_error_Z_eq {A : Type} (l : List A) (n : Int) :
    nth_error_Z l n = if 0 ≤ n then l[n.toNat]? else none := by
  unfold nth_error_Z
  by_cases h : n < 0
  · have : ¬ 0 ≤ n := by omega
    simp [h, this]
  · have : 0 ≤ n := by omega
    simp [h, this]

theorem nth_error_Z_update {A : Type} {l l' : List A} {i : Int} {y : A}
    (h : update_list_Z l i y = some l') (k : Int) :
    nth_error_Z l' k = if k = i then some y else nth_error_Z l k := by
  obtain ⟨hi, hlt, rfl⟩ := update_list_Z_some h
  rw [nth_error_Z_eq, nth_error_Z_eq]
  by_cases hk : k = i
  · subst hk; simp [hi, hlt]
  · simp only [hk, ite_false]
    by_cases h0 : 0 ≤ k
    · simp only [h0, ite_true, List.getElem?_set]
      have : i.toNat ≠ k.toNat := by omega
      simp [this]
    · simp [h0]

theorem mem_of_nth_error_Z {A : Type} {l : List A} {n : Int} {a : A}
    (h : nth_error_Z l n = some a) : a ∈ l := by
  rw [nth_error_Z_eq] at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

theorem mem_of_update_list_Z {A : Type} {l l' : List A} {i : Int} {y a : A}
    (h : update_list_Z l i y = some l') (ha : a ∈ l') : a ∈ l ∨ a = y := by
  obtain ⟨_, _, rfl⟩ := update_list_Z_some h
  rcases List.mem_or_eq_of_mem_set ha with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem nth_error_Z_some_iff {A : Type} {l : List A} {n : Int} :
    (∃ a, nth_error_Z l n = some a) ↔ 0 ≤ n ∧ n < l.length := by
  rw [nth_error_Z_eq]
  by_cases h : 0 ≤ n
  · simp only [h, ite_true, true_and]
    constructor
    · rintro ⟨a, ha⟩
      have := (List.getElem?_eq_some_iff.1 ha).1
      omega
    · intro hl
      exact ⟨l[n.toNat]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  · simp [h]

/-! ## `indist_list` -/

section IndistList
variable {A : Type} (ind : Label → A → A → Bool) (lab : Label)

@[simp] theorem indist_list_nil : indist_list ind lab [] [] = true := rfl

@[simp] theorem indist_list_nil_cons (b : A) (l : List A) :
    indist_list ind lab [] (b :: l) = false := rfl

@[simp] theorem indist_list_cons_nil (a : A) (l : List A) :
    indist_list ind lab (a :: l) [] = false := rfl

@[simp] theorem indist_list_cons (a b : A) (l1 l2 : List A) :
    indist_list ind lab (a :: l1) (b :: l2) = (ind lab a b && indist_list ind lab l1 l2) := by
  simp only [indist_list, List.length_cons, List.zip_cons_cons, List.all_cons]
  cases ind lab a b <;> simp

variable {ind lab}

theorem indist_list_length {l1 l2 : List A} (h : indist_list ind lab l1 l2 = true) :
    l1.length = l2.length := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all
  | cons a l1 ih =>
    cases l2 with
    | nil => simp_all
    | cons b l2 => simp only [indist_list_cons, Bool.and_eq_true] at h; simp [ih h.2]

theorem indist_list_refl (hr : ∀ a, ind lab a a = true) (l : List A) :
    indist_list ind lab l l = true := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hr, ih]

theorem indist_list_symm (hs : ∀ a b, ind lab a b = true → ind lab b a = true) {l1 l2 : List A}
    (h : indist_list ind lab l1 l2 = true) : indist_list ind lab l2 l1 = true := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all
  | cons a l1 ih =>
    cases l2 with
    | nil => simp_all
    | cons b l2 => simp_all

theorem indist_list_trans (ht : ∀ a b c, ind lab a b = true → ind lab b c = true → ind lab a c = true)
    {l1 l2 l3 : List A} (h1 : indist_list ind lab l1 l2 = true)
    (h2 : indist_list ind lab l2 l3 = true) : indist_list ind lab l1 l3 = true := by
  induction l1 generalizing l2 l3 with
  | nil => cases l2 <;> cases l3 <;> simp_all
  | cons a l1 ih =>
    cases l2 with
    | nil => simp_all
    | cons b l2 =>
      cases l3 with
      | nil => simp_all
      | cons c l3 =>
        simp only [indist_list_cons, Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨ht _ _ _ h1.1 h2.1, ih h1.2 h2.2⟩

theorem indist_list_getElem? {l1 l2 : List A} (h : indist_list ind lab l1 l2 = true) (n : Nat) :
    indist_option ind lab l1[n]? l2[n]? = true := by
  induction l1 generalizing l2 n with
  | nil => cases l2 <;> simp_all [indist_option]
  | cons a l1 ih =>
    cases l2 with
    | nil => simp_all
    | cons b l2 =>
      simp only [indist_list_cons, Bool.and_eq_true] at h
      cases n with
      | zero => simpa [indist_option] using h.1
      | succ n => simpa using ih h.2 n

theorem indist_list_nth_error_Z {l1 l2 : List A} (h : indist_list ind lab l1 l2 = true) (n : Int) :
    indist_option ind lab (nth_error_Z l1 n) (nth_error_Z l2 n) = true := by
  rw [nth_error_Z_eq, nth_error_Z_eq]
  split
  · exact indist_list_getElem? h _
  · rfl

/-- Both `some`, and the results related, from related lists. -/
theorem indist_list_nth_error_Z_some {l1 l2 : List A} (h : indist_list ind lab l1 l2 = true)
    {n : Int} {a1 a2 : A} (h1 : nth_error_Z l1 n = some a1) (h2 : nth_error_Z l2 n = some a2) :
    ind lab a1 a2 = true := by
  have := indist_list_nth_error_Z h n
  rw [h1, h2] at this
  exact this

theorem indist_list_set {l1 l2 : List A} (h : indist_list ind lab l1 l2 = true) (n : Nat)
    {a1 a2 : A} (ha : ind lab a1 a2 = true) :
    indist_list ind lab (l1.set n a1) (l2.set n a2) = true := by
  induction l1 generalizing l2 n with
  | nil => cases l2 <;> simp_all
  | cons a l1 ih =>
    cases l2 with
    | nil => simp_all
    | cons b l2 =>
      simp only [indist_list_cons, Bool.and_eq_true] at h
      cases n with
      | zero => simp [ha, h.2]
      | succ n => simp [h.1, ih h.2 n]

theorem indist_list_update_list_Z {l1 l2 l1' l2' : List A} (h : indist_list ind lab l1 l2 = true)
    {i : Int} {a1 a2 : A} (ha : ind lab a1 a2 = true) (h1 : update_list_Z l1 i a1 = some l1')
    (h2 : update_list_Z l2 i a2 = some l2') : indist_list ind lab l1' l2' = true := by
  obtain ⟨_, _, rfl⟩ := update_list_Z_some h1
  obtain ⟨_, _, rfl⟩ := update_list_Z_some h2
  exact indist_list_set h _ ha

end IndistList

end IFC.Lib
