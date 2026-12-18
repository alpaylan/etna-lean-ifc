import EtnaLean.IFC.Lib.Mem
/-!
# IFC correctness: indistinguishability

Indistinguishability of atoms and frames is an equivalence; of memories, it is pointwise on the
blocks with an observable stamp (`indist_mem_iff`), hence an equivalence too. Stack frames:
reflexive and symmetric, and `cropTop` preserves indistinguishable stacks. `indist` on states:
introduction and elimination lemmas for the two cases (some PC observable, or neither).
-/

namespace IFC.Lib
open IFC Value Atom Pointer Ptr_atom StackFrame Stack SState

variable {lab : Label}

/-! ## Atoms and frames -/

theorem indist_atom_iff {v1 v2 : Value} {l1 l2 : Label} :
    indist_atom lab (Atm v1 l1) (Atm v2 l2) = true ↔ l1 = l2 ∧ (flows l1 lab = true → v1 = v2) := by
  simp only [indist_atom, indist_value, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    rcases h2 with h2 | h2
    · simp [h] at h2
    · exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases h : flows l1 lab
    · exact Or.inl h
    · exact Or.inr (h2 h)

theorem indist_atom_refl (a : Atom) : indist_atom lab a a = true := by
  obtain ⟨v, l⟩ := a; simp [indist_atom_iff]

theorem indist_atom_symm {a b : Atom} (h : indist_atom lab a b = true) : indist_atom lab b a = true := by
  obtain ⟨v1, l1⟩ := a; obtain ⟨v2, l2⟩ := b
  rw [indist_atom_iff] at h ⊢
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, fun hl => (h hl).symm⟩

theorem indist_atom_trans {a b c : Atom} (h1 : indist_atom lab a b = true)
    (h2 : indist_atom lab b c = true) : indist_atom lab a c = true := by
  obtain ⟨v1, l1⟩ := a; obtain ⟨v2, l2⟩ := b; obtain ⟨v3, l3⟩ := c
  rw [indist_atom_iff] at h1 h2 ⊢
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨rfl, h2⟩ := h2
  exact ⟨rfl, fun hl => (h1 hl).trans (h2 hl)⟩

/-- Same label, and the label is not observable. -/
theorem indist_atom_of_high {v1 v2 : Value} {l : Label} (h : flows l lab = false) :
    indist_atom lab (Atm v1 l) (Atm v2 l) = true :=
  indist_atom_iff.2 ⟨rfl, fun h' => by simp [h] at h'⟩

theorem indist_atom_same_label {v1 v2 : Value} {l : Label} (h : flows l lab = true → v1 = v2) :
    indist_atom lab (Atm v1 l) (Atm v2 l) = true :=
  indist_atom_iff.2 ⟨rfl, h⟩

theorem indist_frame_iff {l1 l2 : Label} {d1 d2 : List Atom} :
    indist_frame lab (.Fr l1 d1) (.Fr l2 d2) = true ↔
      l1 = l2 ∧ (flows l1 lab = true → indist_list indist_atom lab d1 d2 = true) := by
  simp only [indist_frame, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    rcases h2 with h2 | h2
    · simp [h] at h2
    · exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    cases h : flows l1 lab
    · exact Or.inl h
    · exact Or.inr (h2 h)

theorem indist_frame_refl (f : frame) : indist_frame lab f f = true := by
  obtain ⟨l, d⟩ := f
  exact indist_frame_iff.2 ⟨rfl, fun _ => indist_list_refl indist_atom_refl d⟩

theorem indist_frame_symm {f g : frame} (h : indist_frame lab f g = true) : indist_frame lab g f = true := by
  obtain ⟨l1, d1⟩ := f; obtain ⟨l2, d2⟩ := g
  rw [indist_frame_iff] at h ⊢
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, fun hl => indist_list_symm (fun _ _ => indist_atom_symm) (h hl)⟩

theorem indist_frame_trans {f g k : frame} (h1 : indist_frame lab f g = true)
    (h2 : indist_frame lab g k = true) : indist_frame lab f k = true := by
  obtain ⟨l1, d1⟩ := f; obtain ⟨l2, d2⟩ := g; obtain ⟨l3, d3⟩ := k
  rw [indist_frame_iff] at h1 h2 ⊢
  obtain ⟨rfl, h1⟩ := h1
  obtain ⟨rfl, h2⟩ := h2
  exact ⟨rfl, fun hl => indist_list_trans (fun _ _ _ => indist_atom_trans) (h1 hl) (h2 hl)⟩

/-! ## Options -/

section IndistOption
variable {A : Type} {ind : Label → A → A → Bool}

theorem indist_option_symm (hs : ∀ a b, ind lab a b = true → ind lab b a = true) {o1 o2 : Option A}
    (h : indist_option ind lab o1 o2 = true) : indist_option ind lab o2 o1 = true := by
  cases o1 <;> cases o2 <;> simp_all [indist_option]

theorem indist_option_trans
    (ht : ∀ a b c, ind lab a b = true → ind lab b c = true → ind lab a c = true)
    {o1 o2 o3 : Option A} (h1 : indist_option ind lab o1 o2 = true)
    (h2 : indist_option ind lab o2 o3 = true) : indist_option ind lab o1 o3 = true := by
  cases o1 <;> cases o2 <;> cases o3 <;> simp_all [indist_option]
  exact ht _ _ _ h1 h2

theorem indist_option_refl (hr : ∀ a, ind lab a a = true) (o : Option A) :
    indist_option ind lab o o = true := by
  cases o <;> simp [indist_option, hr]

@[simp] theorem indist_option_some_some {a b : A} :
    indist_option ind lab (some a) (some b) = ind lab a b := rfl

end IndistOption

/-! ## Memories -/

/-- `indist_mem`, pointwise: on each block with an observable stamp, both memories have no frame
or indistinguishable frames. -/
def MemIndist (lab : Label) (m1 m2 : memory) : Prop :=
  ∀ b : mframe, flows b.2 lab = true →
    indist_option indist_frame lab (Memory.get_memframe m1 b) (Memory.get_memframe m2 b) = true

theorem mem_blocks_stamped_below {m : memory} {b : mframe} :
    b ∈ blocks_stamped_below lab m ↔
      flows b.2 lab = true ∧ ∃ fr, Memory.get_memframe m b = some fr := by
  rw [get_memframe_isSome_iff]
  obtain ⟨i, s⟩ := b
  simp only [blocks_stamped_below, Memory.get_blocks, List.mem_flatten, List.mem_map,
    Memory.get_blocks_at_level, mem_allThingsBelow, Memory.Z_seq]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hm⟩
    simp only [List.mem_map, List.mem_range'_1, Prod.mk.injEq] at hm
    obtain ⟨_, ⟨k, hk, rfl⟩, h1, rfl⟩ := hm
    subst h1
    simp at hk
    exact ⟨ha, by omega, by omega⟩
  · rintro ⟨hs, h0, hn⟩
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    simp only [List.mem_map, List.mem_range'_1, Prod.mk.injEq]
    exact ⟨i, ⟨i.toNat, by simp; omega, by omega⟩, rfl, trivial⟩

theorem indistMemAsym_iff {m1 m2 : memory} :
    indistMemAsym lab m1 m2 = true ↔
      ∀ b : mframe, flows b.2 lab = true → (∃ fr, Memory.get_memframe m1 b = some fr) →
        indist_option indist_frame lab (Memory.get_memframe m1 b) (Memory.get_memframe m2 b) = true := by
  simp only [indistMemAsym, List.all_eq_true, mem_blocks_stamped_below]
  constructor
  · intro h b hb hf; exact h b ⟨hb, hf⟩
  · intro h b ⟨hb, hf⟩; exact h b hb hf

theorem indist_mem_iff {m1 m2 : memory} : indist_mem lab m1 m2 = true ↔ MemIndist lab m1 m2 := by
  simp only [indist_mem, Bool.and_eq_true, indistMemAsym_iff]
  constructor
  · rintro ⟨h1, h2⟩ b hb
    cases hf1 : Memory.get_memframe m1 b with
    | some f1 => rw [← hf1]; exact h1 b hb ⟨f1, hf1⟩
    | none =>
      cases hf2 : Memory.get_memframe m2 b with
      | none => rfl
      | some f2 =>
        have := h2 b hb ⟨f2, hf2⟩
        rw [hf1, hf2] at this
        exact this
  · intro h
    exact ⟨fun b hb _ => h b hb,
      fun b hb _ => indist_option_symm (fun _ _ => indist_frame_symm) (h b hb)⟩

theorem MemIndist.refl (m : memory) : MemIndist lab m m :=
  fun _ _ => indist_option_refl (fun f => indist_frame_refl f) _

theorem MemIndist.symm {m1 m2 : memory} (h : MemIndist lab m1 m2) : MemIndist lab m2 m1 :=
  fun b hb => indist_option_symm (fun _ _ => indist_frame_symm) (h b hb)

theorem MemIndist.trans {m1 m2 m3 : memory} (h1 : MemIndist lab m1 m2) (h2 : MemIndist lab m2 m3) :
    MemIndist lab m1 m3 :=
  fun b hb => indist_option_trans (fun _ _ _ => indist_frame_trans) (h1 b hb) (h2 b hb)

/-- Frames at the same observable block of indistinguishable memories. -/
theorem MemIndist.frames {m1 m2 : memory} (h : MemIndist lab m1 m2) {b : mframe}
    (hb : flows b.2 lab = true) {f1 f2 : frame} (h1 : Memory.get_memframe m1 b = some f1)
    (h2 : Memory.get_memframe m2 b = some f2) : indist_frame lab f1 f2 = true := by
  have := h b hb
  rw [h1, h2] at this
  exact this

/-- The allocator's next index at an observable stamp is the same in indistinguishable memories. -/
theorem MemIndist.next_eq {m1 m2 : memory} (h : MemIndist lab m1 m2) {s : Label}
    (hs : flows s lab = true) : Memory.next m1 s = Memory.next m2 s := by
  have key : ∀ i : Int, 0 ≤ i → (i < Memory.next m1 s ↔ i < Memory.next m2 s) := by
    intro i hi
    have hb := h (i, s) hs
    have e1 := get_memframe_isSome_iff m1 (i, s)
    have e2 := get_memframe_isSome_iff m2 (i, s)
    simp only at e1 e2
    constructor
    · intro hl
      obtain ⟨f1, hf1⟩ := e1.2 ⟨hi, hl⟩
      cases hf2 : Memory.get_memframe m2 (i, s) with
      | none => rw [hf1, hf2] at hb; simp [indist_option] at hb
      | some f2 => exact (e2.1 ⟨f2, hf2⟩).2
    · intro hl
      obtain ⟨f2, hf2⟩ := e2.2 ⟨hi, hl⟩
      cases hf1 : Memory.get_memframe m1 (i, s) with
      | none => rw [hf1, hf2] at hb; simp [indist_option] at hb
      | some f1 => exact (e1.1 ⟨f1, hf1⟩).2
  have n1 : 0 ≤ Memory.next m1 s := by rw [Memory_next_eq]; split <;> simp
  have n2 : 0 ≤ Memory.next m2 s := by rw [Memory_next_eq]; split <;> simp
  have a := key (Memory.next m1 s) n1
  have b := key (Memory.next m2 s) n2
  omega

/-! ## Stack frames and stacks -/

theorem indist_stackFrame_iff {p1 p2 : Ptr_atom} {rs1 rs2 : regSet} {x1 x2 : regId} {l1 l2 : Label} :
    indist_stackFrame lab (SF p1 rs1 x1 l1) (SF p2 rs2 x2 l2) = true ↔
      ((flows (pc_lab p1) lab = true ∨ flows (pc_lab p2) lab = true) →
        p1 = p2 ∧ indist_list indist_atom lab rs1 rs2 = true ∧ x1 = x2 ∧ l1 = l2) := by
  simp only [indist_stackFrame, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h) hl
    · rcases hl with hl | hl
      · cases h1 : flows (pc_lab p1) lab <;> simp_all
      · cases h1 : flows (pc_lab p1) lab <;> simp_all
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · intro h
    by_cases hl : flows (pc_lab p1) lab = true ∨ flows (pc_lab p2) lab = true
    · obtain ⟨a, b, c, d⟩ := h hl
      exact Or.inr ⟨⟨⟨a, b⟩, c⟩, d⟩
    · left
      simp only [not_or, Bool.not_eq_true] at hl
      simp [hl.1, hl.2]

theorem indist_stackFrame_refl (sf : StackFrame) : indist_stackFrame lab sf sf = true := by
  obtain ⟨p, rs, x, l⟩ := sf
  exact indist_stackFrame_iff.2 fun _ => ⟨rfl, indist_list_refl indist_atom_refl rs, rfl, rfl⟩

theorem indist_stackFrame_symm {sf1 sf2 : StackFrame} (h : indist_stackFrame lab sf1 sf2 = true) :
    indist_stackFrame lab sf2 sf1 = true := by
  obtain ⟨p1, rs1, x1, l1⟩ := sf1; obtain ⟨p2, rs2, x2, l2⟩ := sf2
  rw [indist_stackFrame_iff] at h ⊢
  intro hl
  obtain ⟨a, b, c, d⟩ := h hl.symm
  exact ⟨a.symm, indist_list_symm (fun _ _ => indist_atom_symm) b, c.symm, d.symm⟩

/-- Whether a stack frame's return address is observable (`cropTop`'s `lowsf`). -/
def sfLow (lab : Label) (sf : StackFrame) : Bool :=
  match sf with
  | SF (PAtm _ lab') _ _ _ => flows lab' lab

theorem cropTop_nil : cropTop lab [] = [] := rfl

theorem cropTop_cons (sf : StackFrame) (s : List StackFrame) :
    cropTop lab (sf :: s) = if sfLow lab sf then sf :: s else cropTop lab s := by
  obtain ⟨⟨j, l'⟩, rs, x, l⟩ := sf
  simp only [cropTop, sfLow, List.findIdx_cons]
  by_cases h : flows l' lab = true <;> simp [h]

theorem sfLow_eq_of_indist {sf1 sf2 : StackFrame} (h : indist_stackFrame lab sf1 sf2 = true) :
    sfLow lab sf1 = sfLow lab sf2 := by
  obtain ⟨⟨j1, l1'⟩, rs1, x1, l1⟩ := sf1; obtain ⟨⟨j2, l2'⟩, rs2, x2, l2⟩ := sf2
  rw [indist_stackFrame_iff] at h
  simp only [sfLow, pc_lab] at h ⊢
  cases h1 : flows l1' lab
  · cases h2 : flows l2' lab
    · rfl
    · have := (h (Or.inr h2)).1
      simp only [Ptr_atom.PAtm.injEq] at this
      rw [this.2] at h1; simp_all
  · have := (h (Or.inl h1)).1
    simp only [Ptr_atom.PAtm.injEq] at this
    rw [← this.2, h1]

theorem indist_cropTop {s1 s2 : List StackFrame}
    (h : indist_list indist_stackFrame lab s1 s2 = true) :
    indist_list indist_stackFrame lab (cropTop lab s1) (cropTop lab s2) = true := by
  induction s1 generalizing s2 with
  | nil => cases s2 <;> simp_all [cropTop_nil]
  | cons sf1 s1 ih =>
    cases s2 with
    | nil => simp_all
    | cons sf2 s2 =>
      simp only [indist_list_cons, Bool.and_eq_true] at h
      rw [cropTop_cons, cropTop_cons, sfLow_eq_of_indist h.1]
      split
      · simp [h.1, h.2]
      · exact ih h.2

theorem indist_stack_iff {s1 s2 : List StackFrame} :
    indist_stack lab (.ST s1) (.ST s2) = indist_list indist_stackFrame lab s1 s2 := rfl

theorem indist_stackFrames_refl (s : List StackFrame) : indist_list indist_stackFrame lab s s = true :=
  indist_list_refl indist_stackFrame_refl s

/-! ## States -/

theorem indist_St {im1 im2 : imem} {m1 m2 : memory} {s1 s2 : List StackFrame} {r1 r2 : regSet}
    {pc1 pc2 : Ptr_atom} :
    indist lab (St im1 m1 (.ST s1) r1 pc1) (St im2 m2 (.ST s2) r2 pc2) = true ↔
      im1 = im2 ∧ MemIndist lab m1 m2 ∧
      (if flows (pc_lab pc1) lab = true ∨ flows (pc_lab pc2) lab = true then
        pc1 = pc2 ∧ indist_list indist_stackFrame lab s1 s2 = true ∧
          indist_list indist_atom lab r1 r2 = true
      else indist_list indist_stackFrame lab (cropTop lab s1) (cropTop lab s2) = true) := by
  by_cases hc : flows (pc_lab pc1) lab = true ∨ flows (pc_lab pc2) lab = true
  · have hc' : (isLow (pc_lab pc1) lab || isLow (pc_lab pc2) lab) = true := by simpa using hc
    simp only [indist, indist_imem, st_imem, st_mem, st_pc, st_stack, st_regs, unStack, hc', hc,
      ite_true, Bool.and_eq_true, beq_iff_eq, ← indist_mem_iff, indist_stack_iff, and_assoc]
  · have hc' : (isLow (pc_lab pc1) lab || isLow (pc_lab pc2) lab) = false := by simpa using hc
    simp only [indist, indist_imem, st_imem, st_mem, st_pc, st_stack, st_regs, unStack, hc', hc,
      ite_false, Bool.and_eq_true, beq_iff_eq, ← indist_mem_iff, Bool.false_eq_true, and_assoc]

/-- Indistinguishable states with an observable PC: equal PCs, stacks and registers related. -/
theorem indist_St_low {im1 im2 : imem} {m1 m2 : memory} {s1 s2 : List StackFrame}
    {r1 r2 : regSet} {pc1 pc2 : Ptr_atom}
    (h : indist lab (St im1 m1 (.ST s1) r1 pc1) (St im2 m2 (.ST s2) r2 pc2) = true)
    (hl : flows (pc_lab pc1) lab = true) :
    im1 = im2 ∧ MemIndist lab m1 m2 ∧ pc1 = pc2 ∧
      indist_list indist_stackFrame lab s1 s2 = true ∧ indist_list indist_atom lab r1 r2 = true := by
  obtain ⟨a, b, c⟩ := indist_St.1 h
  rw [ite_eq_left (Or.inl hl)] at c
  exact ⟨a, b, c⟩

/-- Indistinguishable states, the first PC not observable: then neither is, and the cropped
stacks are related. -/
theorem indist_St_high {im1 im2 : imem} {m1 m2 : memory} {s1 s2 : List StackFrame}
    {r1 r2 : regSet} {pc1 pc2 : Ptr_atom}
    (h : indist lab (St im1 m1 (.ST s1) r1 pc1) (St im2 m2 (.ST s2) r2 pc2) = true)
    (hl : flows (pc_lab pc1) lab = false) :
    im1 = im2 ∧ MemIndist lab m1 m2 ∧ flows (pc_lab pc2) lab = false ∧
      indist_list indist_stackFrame lab (cropTop lab s1) (cropTop lab s2) = true := by
  obtain ⟨a, b, c⟩ := indist_St.1 h
  by_cases h2 : flows (pc_lab pc2) lab = true
  · rw [ite_eq_left (Or.inr h2)] at c
    rw [c.1] at hl; simp [hl] at h2
  · rw [ite_eq_right (by simp [hl, h2])] at c
    exact ⟨a, b, by simpa using h2, c⟩

end IFC.Lib
