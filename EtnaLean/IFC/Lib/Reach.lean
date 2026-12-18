import EtnaLean.IFC.Lib.Indist
import EtnaLean.IFC.Reachability
/-!
# IFC correctness: reachability and well-formedness, fuel-free

`Reach obs st b`: the frame `b` is reachable at the observer `obs` (an inductive relation, one rule
for the roots and one for an edge: an observable pointer in an observable frame). `reachable` is
sound for it (`reach_of_mem_reachable`) and complete (`mem_reachable_of_reach`): its fuel bound
(`1 +` the root set + the atoms of the memory) never runs out, since every call either drops a
visited frame from the worklist or visits a new frame, whose atoms (at most its pointers) are
counted once. Hence `well_formed st` iff every reachable frame at every label has a stamp that
flows to that label (`well_formed_iff`).
-/

namespace IFC.Lib
open IFC Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## Pointers, roots and edges -/

/-- `a` is an observable pointer into the frame `b`. -/
def PtrTo (obs : Label) (a : Atom) (b : mframe) : Prop :=
  ∃ i l, a = Atm (Vptr (Ptr b i)) l ∧ flows l obs = true

/-- The saved registers of a stack frame. -/
def sfRegs (sf : StackFrame) : regSet :=
  match sf with
  | SF _ rs _ _ => rs

/-- A root atom: a register when the PC is observable, or a saved register of a stack frame whose
return address is observable. -/
@[simp] theorem sfRegs_SF (p : Ptr_atom) (rs : regSet) (x : regId) (B : Label) :
    sfRegs (SF p rs x B) = rs := rfl

@[simp] theorem sfLow_SF (obs : Label) (j : Int) (l : Label) (rs : regSet) (x : regId) (B : Label) :
    sfLow obs (SF (PAtm j l) rs x B) = flows l obs := rfl

def RootAtom (obs : Label) (st : SState) (a : Atom) : Prop :=
  (flows (pc_lab (st_pc st)) obs = true ∧ a ∈ st_regs st) ∨
    ∃ sf ∈ unStack (st_stack st), sfLow obs sf = true ∧ a ∈ sfRegs sf

/-- An edge: `b'` is pointed to by an observable pointer of the observable frame at `b`. -/
def Succ (obs : Label) (m : memory) (b b' : mframe) : Prop :=
  ∃ l atoms a, Memory.get_memframe m b = some (.Fr l atoms) ∧ flows l obs = true ∧ a ∈ atoms ∧
    PtrTo obs a b'

inductive Reach (obs : Label) (st : SState) : mframe → Prop where
  | root {a : Atom} {b : mframe} : RootAtom obs st a → PtrTo obs a b → Reach obs st b
  | step {b0 b : mframe} : Reach obs st b0 → Succ obs (st_mem st) b0 b → Reach obs st b

/-! ## The list helpers -/

theorem mem_nub_by_aux {A : Type} [DecidableEq A] {x : A} (l acc : List A) :
    x ∈ nub_by_aux l acc ↔ x ∈ l ∨ x ∈ acc := by
  induction l generalizing acc with
  | nil => simp [nub_by_aux]
  | cons h t ih =>
    simp only [nub_by_aux]
    split
    · rename_i hm
      rw [ih]
      simp only [List.mem_cons]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
      · rintro ((rfl | h1) | h1)
        · exact Or.inr hm
        · exact Or.inl h1
        · exact Or.inr h1
    · rw [ih]
      simp only [List.mem_cons]
      constructor
      · rintro (h1 | rfl | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h1
      · rintro ((rfl | h1) | h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)

theorem length_nub_by_aux {A : Type} [DecidableEq A] (l acc : List A) :
    (nub_by_aux l acc).length ≤ l.length + acc.length := by
  induction l generalizing acc with
  | nil => simp [nub_by_aux]
  | cons h t ih =>
    simp only [nub_by_aux]
    split
    · have := ih acc; simp; omega
    · have := ih (h :: acc); simp at this ⊢; omega

theorem ptrTo_iff {obs : Label} {a : Atom} {b : mframe} :
    PtrTo obs a b ↔ is_low_pointer obs a = true ∧ extract_mframe a = some b := by
  constructor
  · rintro ⟨i, l, rfl, hl⟩
    exact ⟨hl, rfl⟩
  · intro ⟨h1, h2⟩
    obtain ⟨v, l⟩ := a
    cases v with
    | Vptr p =>
      obtain ⟨fp, i⟩ := p
      simp only [extract_mframe, Option.some.injEq] at h2
      exact ⟨i, l, by rw [h2], h1⟩
    | Vint _ => simp [extract_mframe] at h2
    | Vlab _ => simp [extract_mframe] at h2

theorem mem_get_mframes_from_atoms {obs : Label} {atoms : List Atom} {b : mframe} :
    b ∈ get_mframes_from_atoms obs atoms ↔ ∃ a ∈ atoms, PtrTo obs a b := by
  simp only [get_mframes_from_atoms, nub_by, mem_nub_by_aux, List.not_mem_nil, or_false,
    List.mem_filterMap, List.mem_filter, ptrTo_iff]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, ⟨h1, h2⟩, h3⟩

theorem length_get_mframes_from_atoms (obs : Label) (atoms : List Atom) :
    (get_mframes_from_atoms obs atoms).length ≤ atoms.length := by
  simp only [get_mframes_from_atoms, nub_by]
  refine Nat.le_trans (length_nub_by_aux _ _) ?_
  simp only [List.length_nil, Nat.add_zero]
  exact Nat.le_trans (List.length_filterMap_le _ _) (List.length_filter_le _ _)

theorem mem_newCands {obs l : Label} {atoms : List Atom} {b : mframe} :
    b ∈ (if isLow l obs then get_mframes_from_atoms obs atoms else []) ↔
      flows l obs = true ∧ ∃ a ∈ atoms, PtrTo obs a b := by
  by_cases h : flows l obs = true
  · simp [h, mem_get_mframes_from_atoms]
  · simp [h]

theorem mem_get_root_set_stack {obs : Label} {b : mframe} (acc : List mframe) (s : List StackFrame) :
    b ∈ get_root_set_stack obs acc s ↔
      b ∈ acc ∨ ∃ sf ∈ s, sfLow obs sf = true ∧ ∃ a ∈ sfRegs sf, PtrTo obs a b := by
  induction s generalizing acc with
  | nil => simp [get_root_set_stack]
  | cons sf s ih =>
    obtain ⟨⟨j, l⟩, rs, x, B⟩ := sf
    simp only [get_root_set_stack, ih, mem_nub_by_aux]
    rw [mem_newCands]
    simp only [List.mem_cons, pc_lab]
    constructor
    · rintro ((⟨h1, h2⟩ | h1) | ⟨sf, h1, h2⟩)
      · exact Or.inr ⟨_, Or.inl rfl, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨sf, Or.inr h1, h2⟩
    · rintro (h1 | ⟨sf, (rfl | h1), h2⟩)
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h2)
      · exact Or.inr ⟨sf, h1, h2⟩

theorem mem_get_root_set {obs : Label} {st : SState} {b : mframe} :
    b ∈ get_root_set obs st ↔ ∃ a, RootAtom obs st a ∧ PtrTo obs a b := by
  obtain ⟨im, m, ⟨s⟩, r, pc⟩ := st
  simp only [get_root_set, unStack, mem_get_root_set_stack, RootAtom, st_pc, st_regs, st_stack]
  have : b ∈ (if isLow (pc_lab pc) obs then get_mframes_from_atoms obs r else []) ↔
      flows (pc_lab pc) obs = true ∧ ∃ a ∈ r, PtrTo obs a b := by
    by_cases h : flows (pc_lab pc) obs = true
    · simp [h, mem_get_mframes_from_atoms]
    · simp [h]
  rw [this]
  constructor
  · rintro (⟨h1, a, h2, h3⟩ | ⟨sf, h1, h2, a, h3, h4⟩)
    · exact ⟨a, Or.inl ⟨h1, h2⟩, h3⟩
    · exact ⟨a, Or.inr ⟨sf, h1, h2, h3⟩, h4⟩
  · rintro ⟨a, (⟨h1, h2⟩ | ⟨sf, h1, h2, h3⟩), h4⟩
    · exact Or.inl ⟨h1, a, h2, h4⟩
    · exact Or.inr ⟨sf, h1, h2, a, h3, h4⟩

/-! ## Soundness of `reachable_from_root_set` -/

theorem reachable_from_root_set_sound {obs : Label} {st : SState} (fuel : Nat)
    (visited worklist : List mframe) (hv : ∀ b ∈ visited, Reach obs st b)
    (hw : ∀ b ∈ worklist, Reach obs st b) :
    ∀ b ∈ reachable_from_root_set obs st fuel visited worklist, Reach obs st b := by
  induction fuel generalizing visited worklist with
  | zero => simpa [reachable_from_root_set] using hv
  | succ fuel ih =>
    cases worklist with
    | nil => simpa [reachable_from_root_set] using hv
    | cons h t =>
      have hh := hw h (List.mem_cons_self ..)
      have ht : ∀ b ∈ t, Reach obs st b := fun b hb => hw b (List.mem_cons_of_mem _ hb)
      simp only [reachable_from_root_set]
      split
      · exact ih _ _ hv ht
      · split
        · rename_i l atoms hf
          refine ih _ _ ?_ ?_
          · intro b hb
            rcases List.mem_cons.1 hb with rfl | hb
            · exact hh
            · exact hv b hb
          · intro b hb
            rcases (mem_nub_by_aux _ _).1 hb with hb | hb
            · obtain ⟨hl, a, ha, hp⟩ := mem_newCands.1 hb
              exact Reach.step hh ⟨l, atoms, a, hf, hl, ha, hp⟩
            · exact ht b hb
        · refine ih _ _ ?_ ht
          intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact hh
          · exact hv b hb

theorem reach_of_mem_reachable {obs : Label} {st : SState} {b : mframe}
    (h : b ∈ reachable obs st) : Reach obs st b :=
  reachable_from_root_set_sound _ [] _ (by simp) (fun b hb => by
    obtain ⟨a, h1, h2⟩ := mem_get_root_set.1 hb
    exact Reach.root h1 h2) b h

/-! ## Completeness: the fuel suffices -/

/-- A frame's size (its number of atoms). -/
def fsize (fr : frame) : Nat :=
  match fr with
  | .Fr _ d => d.length

/-- The atoms of the frames `frs` (indices from `i`, stamp `k`) whose block is not in `V`. -/
def auFrames (k : Label) (V : List mframe) : Nat → List frame → Nat
  | _, [] => 0
  | i, fr :: frs => (if ((i : Int), k) ∈ V then 0 else fsize fr) + auFrames k V (i + 1) frs

/-- The atoms of the memory (as an association list) in frames whose block is not in `V`. -/
def au (V : List mframe) : List (Label × List frame) → Nat
  | [] => 0
  | (k, frs) :: rest => auFrames k V 0 frs + au V rest

theorem auFrames_le_sum (k : Label) (V : List mframe) (i : Nat) (frs : List frame) :
    auFrames k V i frs ≤ (frs.map fsize).sum := by
  induction frs generalizing i with
  | nil => simp [auFrames]
  | cons fr frs ih =>
    simp only [auFrames, List.map_cons, List.sum_cons]
    have := ih (i + 1)
    split <;> omega

theorem au_le_sum (V : List mframe) (l : List (Label × List frame)) :
    au V l ≤ (l.map fun p => (p.2.map fsize).sum).sum := by
  induction l with
  | nil => simp [au]
  | cons p rest ih =>
    obtain ⟨k, frs⟩ := p
    simp only [au, List.map_cons, List.sum_cons]
    have := auFrames_le_sum k V 0 frs
    omega

theorem mem_atoms_eq (m : memory) :
    mem_atoms m = (m.this.map fun p => (p.2.map fsize).sum).sum := rfl

theorem au_le_mem_atoms (V : List mframe) (m : memory) : au V m.this ≤ mem_atoms m := by
  rw [mem_atoms_eq]; exact au_le_sum V m.this

theorem auFrames_mono (k : Label) (h : mframe) (V : List mframe) (i : Nat) (frs : List frame) :
    auFrames k (h :: V) i frs ≤ auFrames k V i frs := by
  induction frs generalizing i with
  | nil => simp [auFrames]
  | cons fr frs ih =>
    simp only [auFrames]
    have := ih (i + 1)
    by_cases h1 : ((i : Int), k) ∈ V
    · have h2 : ((i : Int), k) ∈ h :: V := List.mem_cons_of_mem _ h1
      simp only [h1, h2, ite_true]; omega
    · rw [ite_eq_right h1]
      split <;> omega

theorem au_mono (h : mframe) (V : List mframe) (l : List (Label × List frame)) :
    au (h :: V) l ≤ au V l := by
  induction l with
  | nil => simp [au]
  | cons p rest ih =>
    obtain ⟨k, frs⟩ := p
    simp only [au]
    have := auFrames_mono k h V 0 frs
    omega

theorem auFrames_visit {k : Label} {h : mframe} {V : List mframe} (hV : h ∉ V) (hk : h.2 = k)
    {fr : frame} (frs : List frame) (i n : Nat) (hi : h.1 = ((i + n : Nat) : Int))
    (hn : frs[n]? = some fr) : auFrames k (h :: V) i frs + fsize fr ≤ auFrames k V i frs := by
  induction frs generalizing i n with
  | nil => simp at hn
  | cons f frs ih =>
    simp only [auFrames]
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      have hh : ((i : Int), k) = h := by
        obtain ⟨h1, h2⟩ := h
        subst hk
        simp only [Prod.mk.injEq, and_true]
        simp at hi
        omega
      have : ((i : Int), k) ∈ h :: V := by rw [hh]; exact List.mem_cons_self ..
      have hnot : ((i : Int), k) ∉ V := by rw [hh]; exact hV
      simp only [this, hnot, ite_true, ite_false]
      have := auFrames_mono k h V (i + 1) frs
      omega
    | succ n =>
      simp only [List.getElem?_cons_succ] at hn
      have := ih (i + 1) n (by rw [hi]; congr 1; omega) hn
      have hmono : (if ((i : Int), k) ∈ h :: V then 0 else fsize f) ≤
          (if ((i : Int), k) ∈ V then 0 else fsize f) := by
        by_cases h1 : ((i : Int), k) ∈ V
        · simp [h1, List.mem_cons_of_mem _ h1]
        · split <;> simp
      omega

theorem au_visit {h : mframe} {V : List mframe} (hV : h ∉ V) {fr : frame}
    (l : List (Label × List frame)) {frs : List frame} (hf : Map.findRaw h.2 l = some frs)
    (hn : nth_error_Z frs h.1 = some fr) : au (h :: V) l + fsize fr ≤ au V l := by
  induction l with
  | nil => simp [Map.findRaw] at hf
  | cons p rest ih =>
    obtain ⟨k, frs'⟩ := p
    simp only [au]
    simp only [Map.findRaw] at hf
    split at hf
    · rename_i hk
      cases hf
      rw [nth_error_Z_eq] at hn
      split at hn
      · rename_i h0
        have := auFrames_visit hV hk frs 0 h.1.toNat (by simp; omega) hn
        have := au_mono h V rest
        omega
      · cases hn
    · have := ih hf
      have := auFrames_mono k h V 0 frs'
      omega

/-- The worklist invariant: every edge out of a visited frame ends in a visited frame or in the
worklist. -/
def WorkInv (obs : Label) (m : memory) (V W : List mframe) : Prop :=
  ∀ b ∈ V, ∀ b', Succ obs m b b' → b' ∈ V ∨ b' ∈ W

theorem reachable_from_root_set_complete {obs : Label} {st : SState} (fuel : Nat)
    (V W : List mframe) (hfuel : W.length + au V (st_mem st).this < fuel)
    (hinv : WorkInv obs (st_mem st) V W) :
    let R := reachable_from_root_set obs st fuel V W
    (∀ b ∈ V, b ∈ R) ∧ (∀ b ∈ W, b ∈ R) ∧ ∀ b ∈ R, ∀ b', Succ obs (st_mem st) b b' → b' ∈ R := by
  induction fuel generalizing V W with
  | zero => omega
  | succ fuel ih =>
    cases W with
    | nil =>
      simp only [reachable_from_root_set]
      refine ⟨fun b hb => hb, by simp, fun b hb b' hs => ?_⟩
      rcases hinv b hb b' hs with h | h
      · exact h
      · simp at h
    | cons h t =>
      simp only [reachable_from_root_set]
      simp only [List.length_cons] at hfuel
      split
      · rename_i hV
        have hinv' : WorkInv obs (st_mem st) V t := by
          intro b hb b' hs
          rcases hinv b hb b' hs with h1 | h1
          · exact Or.inl h1
          · rcases List.mem_cons.1 h1 with rfl | h1
            · exact Or.inl hV
            · exact Or.inr h1
        obtain ⟨r1, r2, r3⟩ := ih V t (by omega) hinv'
        refine ⟨r1, fun b hb => ?_, r3⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact r1 _ hV
        · exact r2 b hb
      · rename_i hV
        split
        · rename_i l atoms hf
          have hcands := length_get_mframes_from_atoms obs atoms
          have hlen := length_nub_by_aux
            (if isLow l obs then get_mframes_from_atoms obs atoms else []) t
          have hc : (if isLow l obs then get_mframes_from_atoms obs atoms else []).length ≤
              atoms.length := by
            split
            · exact hcands
            · simp
          have hau : au (h :: V) (st_mem st).this + atoms.length ≤ au V (st_mem st).this := by
            rw [get_memframe_eq] at hf
            split at hf
            · rename_i frs hfr
              exact au_visit hV _ hfr hf
            · cases hf
          have hinv' : WorkInv obs (st_mem st) (h :: V)
              (nub_by_aux (if isLow l obs then get_mframes_from_atoms obs atoms else []) t) := by
            intro b hb b' hs
            rcases List.mem_cons.1 hb with rfl | hb
            · obtain ⟨l', atoms', a, hf', hl', ha, hp⟩ := hs
              rw [hf] at hf'
              cases hf'
              exact Or.inr ((mem_nub_by_aux _ _).2 (Or.inl (mem_newCands.2 ⟨hl', a, ha, hp⟩)))
            · rcases hinv b hb b' hs with h1 | h1
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · rcases List.mem_cons.1 h1 with rfl | h1
                · exact Or.inl (List.mem_cons_self ..)
                · exact Or.inr ((mem_nub_by_aux _ _).2 (Or.inr h1))
          obtain ⟨r1, r2, r3⟩ := ih (h :: V) _ (by omega) hinv'
          refine ⟨fun b hb => r1 b (List.mem_cons_of_mem _ hb), fun b hb => ?_, r3⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · exact r1 _ (List.mem_cons_self ..)
          · exact r2 b ((mem_nub_by_aux _ _).2 (Or.inr hb))
        · rename_i hf
          have hinv' : WorkInv obs (st_mem st) (h :: V) t := by
            intro b hb b' hs
            rcases List.mem_cons.1 hb with rfl | hb
            · obtain ⟨l', atoms', a, hf', -⟩ := hs
              exact absurd hf' (hf l' atoms')
            · rcases hinv b hb b' hs with h1 | h1
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · rcases List.mem_cons.1 h1 with rfl | h1
                · exact Or.inl (List.mem_cons_self ..)
                · exact Or.inr h1
          have := au_mono h V (st_mem st).this
          obtain ⟨r1, r2, r3⟩ := ih (h :: V) t (by omega) hinv'
          refine ⟨fun b hb => r1 b (List.mem_cons_of_mem _ hb), fun b hb => ?_, r3⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · exact r1 _ (List.mem_cons_self ..)
          · exact r2 b hb

theorem mem_reachable_of_reach {obs : Label} {st : SState} {b : mframe} (h : Reach obs st b) :
    b ∈ reachable obs st := by
  have hfuel : (get_root_set obs st).length + au [] (st_mem st).this <
      1 + (get_root_set obs st).length + mem_atoms (st_mem st) := by
    have := au_le_mem_atoms [] (st_mem st)
    omega
  obtain ⟨-, r2, r3⟩ := reachable_from_root_set_complete (obs := obs) (st := st) _ [] _ hfuel
    (fun b hb => by simp at hb)
  induction h with
  | root h1 h2 => exact r2 _ (mem_get_root_set.2 ⟨_, h1, h2⟩)
  | step _ hs ih => exact r3 _ ih _ hs

theorem mem_reachable_iff {obs : Label} {st : SState} {b : mframe} :
    b ∈ reachable obs st ↔ Reach obs st b :=
  ⟨reach_of_mem_reachable, mem_reachable_of_reach⟩

/-! ## Well-formedness -/

/-- Well-formedness, fuel-free: every frame reachable at a label has a stamp below it. -/
def WF (st : SState) : Prop := ∀ l b, Reach l st b → flows b.2 l = true

theorem well_formed_iff {st : SState} : well_formed st = true ↔ WF st := by
  simp only [well_formed, well_formed_label, List.all_eq_true, Memory.stamp, isLow,
    mem_reachable_iff, WF]
  constructor
  · intro h l b hb; exact h l (mem_all_labels l) b hb
  · intro h l _ b hb; exact h l b hb

end IFC.Lib
