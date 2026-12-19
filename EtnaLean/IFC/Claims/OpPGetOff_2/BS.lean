import EtnaLean.IFC.Claims.OpPGetOff_2.Step
import EtnaLean.IFC.Lib.Indist
import EtnaLean.IFC.Lib.Lattice
/-!
# IFC/OpPGetOff_2: bug soundness

On a member both buggy steps run and set the PC label to `L`, which every observer sees, so
`propSSNI_smart` takes the "st1 high, st1' low, st2' low" branch and answers
`some (indist lab st1' st2' && …)`. If `indist lab st1' st2'` held, the PCs would be equal (same
index, and with the same instruction memory, the same `PGetOff r1 r2` in both states), the full
stacks related, and the registers after writing `r2` related: everywhere but `r2`
(`regsAgreeExcept_of_indist_set`) and at `r2`, where the two written atoms `Vint off_i @ K_i` give
`offsetsAgree`. That is exactly the conjunction `member` negates.
-/

namespace IFC.Claims.OpPGetOff_2
open IFC Etna Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-! ## `regsAgreeExcept` from related lists -/

theorem regsAgreeExcept_of_indist {lab : Label} {skip : Int} :
    ∀ (n : Int) (l1 l2 : regSet), indist_list indist_atom lab l1 l2 = true →
      regsAgreeExcept lab skip n l1 l2 = true
  | _, [], [], _ => rfl
  | n, a1 :: l1, a2 :: l2, h => by
    rw [Lib.indist_list_cons, Bool.and_eq_true] at h
    simp only [regsAgreeExcept, h.1, Bool.or_true, Bool.true_and]
    exact regsAgreeExcept_of_indist (n + 1) l1 l2 h.2
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h

/-- Lists related after both are set at position `k` agree everywhere but `k` (positions counted
from `n`). -/
theorem regsAgreeExcept_of_indist_set {lab : Label} {x1 x2 : Atom} :
    ∀ (k : Nat) (n : Int) (l1 l2 : regSet),
      indist_list indist_atom lab (l1.set k x1) (l2.set k x2) = true →
      regsAgreeExcept lab (n + k) n l1 l2 = true
  | _, _, [], [], _ => rfl
  | 0, n, a1 :: l1, a2 :: l2, h => by
    simp only [List.set_cons_zero, Lib.indist_list_cons, Bool.and_eq_true] at h
    simp only [regsAgreeExcept, Int.natCast_zero, Int.add_zero, beq_self_eq_true, Bool.true_or,
      Bool.true_and]
    exact regsAgreeExcept_of_indist (n + 1) l1 l2 h.2
  | k + 1, n, a1 :: l1, a2 :: l2, h => by
    simp only [List.set_cons_succ, Lib.indist_list_cons, Bool.and_eq_true] at h
    simp only [regsAgreeExcept, h.1, Bool.or_true, Bool.true_and]
    have hk : n + ((k + 1 : Nat) : Int) = (n + 1) + (k : Int) := by omega
    rw [hk]
    exact regsAgreeExcept_of_indist_set k (n + 1) l1 l2 h.2
  | _, _, [], _ :: _, h => by have := Lib.indist_list_length h; simp at this
  | _, _, _ :: _, [], h => by have := Lib.indist_list_length h; simp at this

/-- The two written atoms `Vint off_i @ K_i` are related exactly when `offsetsAgree`. -/
theorem offsetsAgree_of_indist_atom {lab K1 K2 : Label} {o1 o2 : Int}
    (h : indist_atom lab (Atm (Vint o1) K1) (Atm (Vint o2) K2) = true) :
    offsetsAgree lab (o1, K1) (o2, K2) = true := by
  simpa [indist_atom, indist_value, offsetsAgree] using h

/-! ## The blind predicate, unpacked -/

theorem pgetoffAt_spec {st : SState} {a b : regId} (h : pgetoffAt st = some (a, b)) :
    SState_instr_lookup st = some (PGetOff a b) := by
  unfold pgetoffAt at h
  split at h
  · cases h; assumption
  · cases h

theorem ptrOffsetIn_spec {r : regSet} {a : regId} {p : Int × Label} (h : ptrOffsetIn r a = some p) :
    ∃ fp, registerContent r a = some (Atm (Vptr (Ptr fp p.1)) p.2) := by
  unfold ptrOffsetIn at h
  split at h
  · cases h; exact ⟨_, by assumption⟩
  · cases h

theorem member_spec {lab : Label} {st1 st2 : SState} (h : member (.Var lab st1 st2) = true) :
    ∃ a1 b1 a2 b2 p1 p2, flows (pc_lab (st_pc st1)) lab = false ∧
      pgetoffAt st1 = some (a1, b1) ∧ pgetoffAt st2 = some (a2, b2) ∧
      ptrOffsetIn (st_regs st1) a1 = some p1 ∧ ptrOffsetIn (st_regs st2) a2 = some p2 ∧
      regInRange (st_regs st1) b1 = true ∧ regInRange (st_regs st2) b2 = true ∧
      (pcIndex st1 == pcIndex st2 && indist_stack lab (st_stack st1) (st_stack st2) &&
        regsAgreeExcept lab b1 0 (st_regs st1) (st_regs st2) && offsetsAgree lab p1 p2) = false := by
  simp only [member, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hhigh, h⟩ := h
  cases h1 : pgetoffAt st1 with
  | none => simp [h1] at h
  | some ab1 =>
    cases h2 : pgetoffAt st2 with
    | none => simp [h1, h2] at h
    | some ab2 =>
      obtain ⟨a1, b1⟩ := ab1
      obtain ⟨a2, b2⟩ := ab2
      simp only [h1, h2] at h
      cases h3 : ptrOffsetIn (st_regs st1) a1 with
      | none => simp [h3] at h
      | some p1 =>
        cases h4 : ptrOffsetIn (st_regs st2) a2 with
        | none => simp [h3, h4] at h
        | some p2 =>
          simp only [h3, h4, Bool.and_eq_true, Bool.not_eq_true'] at h
          obtain ⟨⟨hb1, hb2⟩, hd⟩ := h
          exact ⟨a1, b1, a2, b2, p1, p2, hhigh, rfl, rfl, h3, h4, hb1, hb2, hd⟩

/-! ## BS -/

/-- A `PGetOff` that can run steps, under the buggy table, to PC `(j + 1, L)` with `r2` set. -/
theorem fstep_Sb_enabled {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {a b : regId} {p : Int × Label}
    (hi : nth_error_Z im j = some (PGetOff a b)) (hp : ptrOffsetIn r a = some p)
    (hb : regInRange r b = true) :
    fstep IFC.Sb_OpPGetOff_2.rules (St im μ σ r (PAtm j LPC)) =
      some (St im μ σ (r.set b.toNat (Atm (Vint p.1) p.2)) (PAtm (j + 1) bot)) := by
  obtain ⟨fp, hc⟩ := ptrOffsetIn_spec hp
  obtain ⟨_, _, hu⟩ := registerUpdate_of_regInRange (Atm (Vint p.1) p.2) hb
  rw [fstep_pgetoff_Sb hi, pgetoffStep, hc]
  simp [hu]

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  intro x hv hm
  obtain ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ := x
  obtain ⟨a1, b1, a2, b2, p1, p2, hhigh, hi1, hi2, hp1, hp2, hb1, hb2, hd⟩ := member_spec hm
  have hi1 := pgetoffAt_spec hi1
  have hi2 := pgetoffAt_spec hi2
  simp only [SState_instr_lookup, instr_lookup, st_imem, st_pc, st_regs, st_stack, pcIndex,
    pc_lab] at hi1 hi2 hp1 hp2 hb1 hb2 hd hhigh
  have hs1 := fstep_Sb_enabled (μ := μ1) (σ := .ST s1) (LPC := LPC1) hi1 hp1 hb1
  have hs2 := fstep_Sb_enabled (μ := μ2) (σ := .ST s2) (LPC := LPC2) hi2 hp2 hb2
  -- the results are distinguishable: their PCs are observable, so `indist` would give back
  -- the conjunction that `member` negates
  have hind : indist lab (St im1 μ1 (.ST s1) (rs1.set b1.toNat (Atm (Vint p1.1) p1.2))
      (PAtm (j1 + 1) bot)) (St im2 μ2 (.ST s2) (rs2.set b2.toNat (Atm (Vint p2.1) p2.2))
      (PAtm (j2 + 1) bot)) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨him, _, hpc, hst, hrg⟩ := Lib.indist_St_low h (Lib.flows_L lab)
    have hj : j1 = j2 := by injection hpc with hj; omega
    subst him hj
    rw [hi1] at hi2
    injection hi2 with hi2
    injection hi2 with ha hb
    subst ha hb
    obtain ⟨hb0, hblt, _⟩ := registerUpdate_of_regInRange (Atm (Vint p1.1) p1.2) hb1
    obtain ⟨_, hblt2, _⟩ := registerUpdate_of_regInRange (Atm (Vint p2.1) p2.2) hb2
    have hagree := regsAgreeExcept_of_indist_set b1.toNat 0 rs1 rs2 hrg
    rw [Int.zero_add, Int.toNat_of_nonneg hb0] at hagree
    have hat := Lib.indist_list_getElem? hrg b1.toNat
    rw [List.getElem?_set_self hblt, List.getElem?_set_self hblt2] at hat
    have hoff := offsetsAgree_of_indist_atom hat
    rw [Lib.indist_stack_iff, hst, hagree, beq_self_eq_true, hoff] at hd
    cases hd
  intro hP
  apply hP
  simp only [Valid, validB] at hv
  have hl1 : is_low_SState (St im1 μ1 (.ST s1) (rs1.set b1.toNat (Atm (Vint p1.1) p1.2))
      (PAtm (j1 + 1) bot)) lab = true := Lib.flows_L lab
  have hl2 : is_low_SState (St im2 μ2 (.ST s2) (rs2.set b2.toNat (Atm (Vint p2.1) p2.2))
      (PAtm (j2 + 1) bot)) lab = true := Lib.flows_L lab
  have hh : is_low_SState (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) lab = false := hhigh
  simp only [propSSNI_smart, hv, hs1, hs2, hh, hl1, hl2, hind, ite_true, Bool.false_and,
    Bool.false_eq_true, ite_false]

end IFC.Claims.OpPGetOff_2
