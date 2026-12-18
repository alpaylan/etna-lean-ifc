import EtnaLean.IFC.Lib.Step
/-!
# IFC correctness: steps preserve well-formedness

`Step.wf`: a `Step` from a well-formed state gives a well-formed state. For each label `l`, every
frame reachable in the new state is reachable in the old one, except, for `Alloc`, the new frame,
whose stamp joins the labels the new pointer is observable through. The cases: the new register
atom is not a pointer, or is (a copy of) a root of the old state; a stored atom is a root of the
old state whenever the frame and the atom are observable (the side condition of `Store` and
`Write`); `BCall` saves the registers in a frame whose return label is above the PC label; `BRet`
restores registers that were roots of the old stack, and the returned atom's observable label
makes the old PC and register observable (the side condition of `BRet`).
-/

namespace IFC.Lib
open IFC Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## Helpers -/

theorem reach_induction {l : Label} {st' : SState} (P : mframe → Prop)
    (hroot : ∀ a b, RootAtom l st' a → PtrTo l a b → P b)
    (hedge : ∀ b0 b, P b0 → Succ l (st_mem st') b0 b → P b) :
    ∀ b, Reach l st' b → P b := by
  intro b h
  induction h with
  | root h1 h2 => exact hroot _ _ h1 h2
  | step _ hs ih => exact hedge _ _ ih hs

theorem Reach.induct' {l : Label} {st' : SState} {b : mframe} (hb : Reach l st' b)
    (P : mframe → Prop) (hroot : ∀ a b, RootAtom l st' a → PtrTo l a b → P b)
    (hedge : ∀ b0 b, P b0 → Succ l (st_mem st') b0 b → P b) : P b :=
  reach_induction P hroot hedge b hb

theorem reach_root_reg {l : Label} {im : imem} {μ : memory} {s : List StackFrame} {r : regSet}
    {j : Int} {LPC : Label} {a : Atom} {b : mframe} (hl : flows LPC l = true) (ha : a ∈ r)
    (hp : PtrTo l a b) : Reach l (St im μ (.ST s) r (PAtm j LPC)) b :=
  Reach.root (Or.inl ⟨hl, ha⟩) hp

theorem reach_root_stack {l : Label} {im : imem} {μ : memory} {s : List StackFrame} {r : regSet}
    {pc : Ptr_atom} {sf : StackFrame} {a : Atom} {b : mframe} (hsf : sf ∈ s)
    (hl : sfLow l sf = true) (ha : a ∈ sfRegs sf) (hp : PtrTo l a b) :
    Reach l (St im μ (.ST s) r pc) b :=
  Reach.root (Or.inr ⟨sf, hsf, hl, ha⟩) hp

theorem mem_of_registerContent {r : regSet} {i : regId} {a : Atom}
    (h : registerContent r i = some a) : a ∈ r :=
  mem_of_nth_error_Z h

theorem mem_of_registerUpdate {r r' : regSet} {i : regId} {x a : Atom}
    (h : registerUpdate r i x = some r') (ha : a ∈ r') : a ∈ r ∨ a = x :=
  mem_of_update_list_Z h ha

theorem not_ptrTo_int {l : Label} {n : Int} {K : Label} {b : mframe} :
    ¬ PtrTo l (Atm (Vint n) K) b := by
  rintro ⟨i, l', h, -⟩; cases h

theorem not_ptrTo_lab {l : Label} {C K : Label} {b : mframe} :
    ¬ PtrTo l (Atm (Vlab C) K) b := by
  rintro ⟨i, l', h, -⟩; cases h

theorem ptrTo_inv {l : Label} {fp : mframe} {o : Int} {K : Label} {b : mframe}
    (h : PtrTo l (Atm (Vptr (Ptr fp o)) K) b) : b = fp ∧ flows K l = true := by
  obtain ⟨i, l', h1, h2⟩ := h
  cases h1
  exact ⟨rfl, h2⟩

theorem ptrTo_relabel {l : Label} {v : Value} {K K' : Label} {b : mframe}
    (h : PtrTo l (Atm v K) b) (hK : flows K' l = true) : PtrTo l (Atm v K') b := by
  obtain ⟨i, l', h1, h2⟩ := h
  cases h1
  exact ⟨i, K', rfl, hK⟩

theorem ptrTo_label {l : Label} {v : Value} {K : Label} {b : mframe}
    (h : PtrTo l (Atm v K) b) : flows K l = true := by
  obtain ⟨i, l', h1, h2⟩ := h
  cases h1
  exact h2

theorem eval_binop_not_ptr {o : BinOpT} {v1 v2 v : Value} (h : eval_binop o v1 v2 = some v)
    (p : Pointer) : v ≠ Vptr p := by
  intro hv
  subst hv
  cases o <;> cases v1 <;> cases v2 <;> simp [eval_binop, val_eq_val] at h

theorem WF.of_reach {st st' : SState} (h : WF st)
    (H : ∀ l b, Reach l st' b → Reach l st b ∨ flows b.2 l = true) : WF st' := by
  intro l b hb
  rcases H l b hb with h1 | h1
  · exact h l b h1
  · exact h1

/-- A step that keeps the memory and the stack and changes only registers and PC: if the new PC
label is observable only when the old one is, and each new register atom that points somewhere
observably (under an observable new PC) points into a frame reachable in the old state. -/
theorem reach_regs_step {l : Label} {im : imem} {μ : memory} {s : List StackFrame}
    {r r' : regSet} {j j' : Int} {LPC LPC' : Label}
    (hr : ∀ a ∈ r', flows LPC' l = true → ∀ b, PtrTo l a b →
      Reach l (St im μ (.ST s) r (PAtm j LPC)) b) :
    ∀ b, Reach l (St im μ (.ST s) r' (PAtm j' LPC')) b →
      Reach l (St im μ (.ST s) r (PAtm j LPC)) b := by
  refine reach_induction _ ?_ ?_
  · rintro a b (⟨h1, h2⟩ | ⟨sf, h1, h2, h3⟩) hp
    · exact hr a h2 h1 b hp
    · exact reach_root_stack h1 h2 h3 hp
  · intro b0 b h0 hs
    exact Reach.step h0 hs

/-- `reach_regs_step` for a register update by a new atom `x`. -/
theorem reach_update_step {l : Label} {im : imem} {μ : memory} {s : List StackFrame}
    {r r' : regSet} {j j' : Int} {LPC LPC' : Label} {i : regId} {x : Atom}
    (hu : registerUpdate r i x = some r') (hpc : flows LPC' l = true → flows LPC l = true)
    (hx : flows LPC' l = true → ∀ b, PtrTo l x b → Reach l (St im μ (.ST s) r (PAtm j LPC)) b) :
    ∀ b, Reach l (St im μ (.ST s) r' (PAtm j' LPC')) b →
      Reach l (St im μ (.ST s) r (PAtm j LPC)) b := by
  refine reach_regs_step fun a ha hl b hp => ?_
  rcases mem_of_registerUpdate hu ha with ha | rfl
  · exact reach_root_reg (hpc hl) ha hp
  · exact hx hl b hp

/-- `reach_regs_step` with the registers unchanged. -/
theorem reach_pc_step {l : Label} {im : imem} {μ : memory} {s : List StackFrame}
    {r : regSet} {j j' : Int} {LPC LPC' : Label} (hpc : flows LPC' l = true → flows LPC l = true) :
    ∀ b, Reach l (St im μ (.ST s) r (PAtm j' LPC')) b →
      Reach l (St im μ (.ST s) r (PAtm j LPC)) b :=
  reach_regs_step fun _ ha hl _ hp => reach_root_reg (hpc hl) ha hp

/-! ## Preservation -/

theorem Step.wf {st st' : SState} (hs : Step st st') (h : WF st) : WF st' := by
  cases hs with
  | lab hi h1 h2 =>
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h2 id
      (fun _ _ hp => absurd hp not_ptrTo_lab) b hb)
  | pcLab hi h1 =>
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h1 id
      (fun _ _ hp => absurd hp not_ptrTo_lab) b hb)
  | mLab hi h1 h2 h3 =>
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h3 id
      (fun _ _ hp => absurd hp not_ptrTo_lab) b hb)
  | putLab hi h1 =>
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h1 id
      (fun _ _ hp => absurd hp not_ptrTo_lab) b hb)
  | put hi h1 =>
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h1 id
      (fun _ _ hp => absurd hp not_ptrTo_int) b hb)
  | mSize hi h1 h2 h3 h4 =>
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h4
      (fun hl => flows_of_join_left hl) (fun _ _ hp => absurd hp not_ptrTo_int) b hb)
  | pGetOff hi h1 h2 =>
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h2 id
      (fun _ _ hp => absurd hp not_ptrTo_int) b hb)
  | binOp hi h1 h2 h3 h4 =>
    rename_i v _
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h4 id (fun _ _ hp => by
      obtain ⟨i, l', he, -⟩ := hp
      cases he
      exact absurd rfl (eval_binop_not_ptr h3 _)) b hb)
  | mov hi h1 h2 =>
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h2 id
      (fun hl _ hp => reach_root_reg hl (mem_of_registerContent h1) hp) b hb)
  | pSetOff hi h1 h2 h3 =>
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h3 id (fun hl b hp => by
      obtain ⟨rfl, hK⟩ := ptrTo_inv hp
      exact reach_root_reg hl (mem_of_registerContent h1) ⟨_, _, rfl, flows_of_join_left hK⟩) b hb)
  | load hi h1 h2 h3 h4 =>
    rename_i im μ s r j LPC r1 r2 p K v Ll C r'
    obtain ⟨fp, addr⟩ := p
    obtain ⟨lab, data, hf, hn⟩ := load_some h2
    obtain ⟨data', hf'⟩ := mlab_some h3
    simp only at hf hn hf'
    rw [hf] at hf'
    cases hf'
    exact h.of_reach fun l b hb => Or.inl (reach_update_step h4 (fun hl => flows_of_join_left hl)
      (fun hl b hp => by
        have hLPC := flows_of_join_left hl
        have hK := flows_of_join_left (flows_of_join_right hl)
        have hC := flows_of_join_right (flows_of_join_right hl)
        have hroot : Reach l (St im μ (.ST s) r (PAtm j LPC)) fp := reach_root_reg hLPC (mem_of_registerContent h1) ⟨addr, K, rfl, hK⟩
        exact Reach.step hroot ⟨C, data, _, hf, hC, mem_of_nth_error_Z hn, hp⟩) b hb)
  | jump hi h1 =>
    exact h.of_reach fun l b hb => Or.inl (reach_pc_step (fun hl => flows_of_join_left hl) b hb)
  | bnz hi h1 =>
    exact h.of_reach fun l b hb => Or.inl (reach_pc_step (fun hl => flows_of_join_right hl) b hb)
  | nop hi =>
    exact h.of_reach fun l b hb => Or.inl (reach_pc_step id b hb)
  | bCall hi h1 h2 =>
    refine h.of_reach fun l b hb => Or.inl ?_
    refine hb.induct' (Reach l _) ?_ (fun b0 b h0 hs => Reach.step h0 hs)
    rintro a b (⟨h1, h2⟩ | ⟨sf, h1, h2, h3⟩) hp
    · exact reach_root_reg (flows_of_join_right h1) h2 hp
    · rcases List.mem_cons.1 h1 with rfl | h1
      · simp only [sfLow_SF, sfRegs_SF] at h2 h3
        exact reach_root_reg (flows_of_join_right h2) h3 hp
      · exact reach_root_stack h1 h2 h3 hp
  | bRet hi h1 hf h2 =>
    rename_i im μ s r j LPC jp LPC' saved r1 B a R r'
    refine h.of_reach fun l b hb => Or.inl ?_
    refine hb.induct' (Reach l _) ?_ (fun b0 b h0 hs => Reach.step h0 hs)
    rintro x b (⟨hl, hx⟩ | ⟨sf, hsf, hl, hx⟩) hp
    · simp only [st_pc, pc_lab] at hl
      rcases mem_of_registerUpdate h2 hx with hx | rfl
      · exact reach_root_stack (List.mem_cons_self ..) (by simpa using hl) (by simpa using hx) hp
      · have hB := ptrTo_label hp
        have hall := flows_trans hf (flows_join_of hB hl)
        exact reach_root_reg (flows_of_join_right hall) (mem_of_registerContent h1)
          (ptrTo_relabel hp (flows_of_join_left hall))
    · exact reach_root_stack (List.mem_cons_of_mem _ hsf) hl hx hp
  | alloc hi h1 h2 h3 h4 =>
    rename_i im μ s r j LPC r1 r2 r3 i K Ll K' dfp μ' r'
    obtain ⟨-, hdfp, -, hm⟩ := alloc_some h3
    refine h.of_reach fun l b hb => ?_
    suffices H : Reach l (St im μ (.ST s) r (PAtm j LPC)) b ∨ (b = dfp ∧ flows b.2 l = true) by
      rcases H with H | ⟨-, H⟩
      · exact Or.inl H
      · exact Or.inr H
    refine reach_induction (fun b => Reach l (St im μ (.ST s) r (PAtm j LPC)) b ∨
      (b = dfp ∧ flows b.2 l = true)) ?_ ?_ b hb
    · rintro x b (⟨hl, hx⟩ | ⟨sf, hsf, hl, hx⟩) hp
      · simp only [st_pc, pc_lab] at hl
        rcases mem_of_registerUpdate h4 hx with hx | rfl
        · exact Or.inl (reach_root_reg hl hx hp)
        · obtain ⟨rfl, hK⟩ := ptrTo_inv hp
          refine Or.inr ⟨rfl, ?_⟩
          rw [hdfp]
          exact flows_join_of (flows_of_join_left hK) (flows_join_of (flows_of_join_right hK) hl)
      · exact Or.inl (reach_root_stack hsf hl hx hp)
    · rintro b0 b h0 ⟨lab, atoms, x, hf, hl, hx, hp⟩
      simp only [st_mem] at hf
      rw [hm] at hf
      split at hf
      · simp only [Option.some.injEq, memframe.Fr.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨-, rfl⟩ := List.eq_of_mem_replicate hx
        exact absurd hp not_ptrTo_int
      · rename_i hne
        rcases h0 with h0 | ⟨rfl, -⟩
        · exact Or.inl (Reach.step h0 ⟨lab, atoms, x, hf, hl, hx, hp⟩)
        · exact absurd rfl hne
  | store hi h1 h2 h3 hf h4 =>
    rename_i im μ s r j LPC r1 r2 p lp v lv lf μ'
    obtain ⟨fp, addr⟩ := p
    obtain ⟨lab, data, data', hfr, hu, hm⟩ := store_some h4
    obtain ⟨d0, hfr'⟩ := mlab_some h3
    simp only at hfr hu hm hfr'
    rw [hfr] at hfr'
    simp only [Option.some.injEq, memframe.Fr.injEq] at hfr'
    obtain ⟨rfl, rfl⟩ := hfr'
    refine h.of_reach fun l b hb => Or.inl ?_
    refine reach_induction (Reach l (St im μ (.ST s) r (PAtm j LPC))) ?_ ?_ b hb
    · intro x b hx hp
      exact Reach.root hx hp
    · rintro b0 b h0 ⟨lab', atoms, x, hf', hl, hx, hp⟩
      simp only [st_mem] at hf'
      rw [hm] at hf'
      split at hf'
      · rename_i he
        subst he
        simp only [Option.some.injEq, memframe.Fr.injEq] at hf'
        obtain ⟨rfl, rfl⟩ := hf'
        rcases mem_of_update_list_Z hu hx with hx | rfl
        · exact Reach.step h0 ⟨lab, data, x, hfr, hl, hx, hp⟩
        · exact reach_root_reg (flows_of_join_right (flows_trans hf hl))
            (mem_of_registerContent h2) hp
      · exact Reach.step h0 ⟨lab', atoms, x, hf', hl, hx, hp⟩
  | write hi h1 h2 h3 h4 hf h5 =>
    rename_i im μ s r j LPC r1 r2 p lp v lv v0 lv' lf μ'
    obtain ⟨fp, addr⟩ := p
    obtain ⟨lab, data, data', hfr, hu, hm⟩ := store_some h5
    obtain ⟨d0, hfr'⟩ := mlab_some h4
    simp only at hfr hu hm hfr'
    rw [hfr] at hfr'
    simp only [Option.some.injEq, memframe.Fr.injEq] at hfr'
    obtain ⟨rfl, rfl⟩ := hfr'
    refine h.of_reach fun l b hb => Or.inl ?_
    refine reach_induction (Reach l (St im μ (.ST s) r (PAtm j LPC))) ?_ ?_ b hb
    · intro x b hx hp
      exact Reach.root hx hp
    · rintro b0 b h0 ⟨lab', atoms, x, hf', hl, hx, hp⟩
      simp only [st_mem] at hf'
      rw [hm] at hf'
      split at hf'
      · rename_i he
        subst he
        simp only [Option.some.injEq, memframe.Fr.injEq] at hf'
        obtain ⟨rfl, rfl⟩ := hf'
        rcases mem_of_update_list_Z hu hx with hx | rfl
        · exact Reach.step h0 ⟨lab, data, x, hfr, hl, hx, hp⟩
        · have hall := flows_trans hf (flows_join_of hl (ptrTo_label hp))
          exact reach_root_reg (flows_of_join_left (flows_of_join_left hall))
            (mem_of_registerContent h2) (ptrTo_relabel hp (flows_of_join_right hall))
      · exact Reach.step h0 ⟨lab', atoms, x, hf', hl, hx, hp⟩

end IFC.Lib
