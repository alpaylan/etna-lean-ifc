import EtnaLean.IFC.Claims.OpAlloc_4.Pred
import EtnaLean.IFC.Lib.Mem
/-!
# IFC/OpAlloc_4: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpAlloc_4.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the
PC label after `Alloc`: `BOT` (buggy) against `LabPC` (base). `fstep_alloc` gives both steps of
an `Alloc r1 r2 r3` whose operands fit (b's `allocOperandLabels`): the same memory, the same
registers (r3 set to a pointer labelled `K ⊔ K'` to a new frame stamped `K ⊔ K' ⊔ LPC`), and the
PC `(j + 1, bot)` under the buggy table, `(j + 1, LPC)` under the base table.
-/

namespace IFC.Claims.OpAlloc_4
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpAlloc_4.rules st1, fstep IFC.Sb_OpAlloc_4.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_alloc_Sb (K K' Ll pc : Label) :
    run_tmr IFC.Sb_OpAlloc_4.rules .OpAlloc #v[K, K', Ll] pc = some (some (join K K'), bot) := rfl

theorem run_tmr_alloc_Sf (K K' Ll pc : Label) :
    run_tmr IFC.Sf.rules .OpAlloc #v[K, K', Ll] pc = some (some (join K K'), pc) := rfl

/-- `alloc` succeeds on a non-negative size, at a block of the requested stamp. -/
theorem alloc_of_nonneg {i : Int} (hi : 0 ≤ i) (lab stamp : Label) (a : Atom) (m : memory) :
    ∃ dfp m', alloc i lab stamp a m = some (dfp, m') ∧ dfp.2 = stamp := by
  cases h : alloc i lab stamp a m with
  | none =>
    simp [alloc, zreplicate, Int.not_lt.2 hi] at h
  | some p =>
    obtain ⟨dfp, m'⟩ := p
    exact ⟨dfp, m', rfl, by rw [(alloc_some h).2.1]⟩

theorem alloc_of_neg {i : Int} (hi : i < 0) (lab stamp : Label) (a : Atom) (m : memory) :
    alloc i lab stamp a m = none := by
  simp [alloc, zreplicate, hi]

/-- A register exists iff its index is in range. -/
theorem registerContent_isSome_iff {r : regSet} {n : regId} :
    (registerContent r n).isSome ↔ 0 ≤ n ∧ n.toNat < r.length := by
  simp only [registerContent, nth_error_Z_eq]
  by_cases h0 : 0 ≤ n <;> simp [h0]

/-- Updating an existing register. -/
theorem registerUpdate_of_isSome {r : regSet} {n : regId} (h : (registerContent r n).isSome)
    (a : Atom) : registerUpdate r n a = some (r.set n.toNat a) := by
  simp [registerUpdate, update_list_Z_eq, registerContent_isSome_iff.1 h]

theorem registerUpdate_of_none {r : regSet} {n : regId} (h : registerContent r n = none)
    (a : Atom) : registerUpdate r n a = none := by
  have : ¬ (0 ≤ n ∧ n.toNat < r.length) := fun hc => by
    have := registerContent_isSome_iff.2 hc
    rw [h] at this; cases this
  simp [registerUpdate, update_list_Z_eq, this]

/-- The operands of an `Alloc` that b's `allocOperandLabels` accepts. -/
theorem of_allocOperandLabels {st : SState} {r1 r2 r3 : regId} {K K' : Label}
    (h : allocOperandLabels st r1 r2 r3 = some (K, K')) :
    ∃ i Ll, registerContent (st_regs st) r1 = some (Atm (Vint i) K) ∧ 0 ≤ i ∧
      registerContent (st_regs st) r2 = some (Atm (Vlab Ll) K') ∧
      (registerContent (st_regs st) r3).isSome := by
  unfold allocOperandLabels at h
  split at h
  · rename_i i k _ k' _ h1 h2 h3
    by_cases hi : 0 ≤ i
    · simp only [hi, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨i, _, h1, hi, h2, by simp [h3]⟩
    · simp [hi] at h
  · cases h

/-- Both steps of an `Alloc` whose operands fit: they differ only in the new PC label. -/
theorem fstep_alloc {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int} {LPC : Label}
    {r1 r2 r3 : regId} {K K' : Label}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (Alloc r1 r2 r3))
    (ho : allocOperandLabels (St im μ σ r (PAtm j LPC)) r1 r2 r3 = some (K, K')) :
    ∃ dfp μ', dfp.2 = join K (join K' LPC) ∧ (r3.toNat < r.length) ∧
      fstep IFC.Sb_OpAlloc_4.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ' σ (r.set r3.toNat (Atm (Vptr (Ptr dfp 0)) (join K K'))) (PAtm (j + 1) bot)) ∧
      fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
        some (St im μ' σ (r.set r3.toNat (Atm (Vptr (Ptr dfp 0)) (join K K'))) (PAtm (j + 1) LPC)) := by
  obtain ⟨i, Ll, h1, hi0, h2, h3⟩ := of_allocOperandLabels ho
  simp only [st_regs] at h1 h2 h3
  obtain ⟨dfp, μ', ha, hd⟩ :=
    alloc_of_nonneg hi0 Ll (join K (join K' LPC)) (Atm (Vint 0) bot) μ
  refine ⟨dfp, μ', hd, (registerContent_isSome_iff.1 h3).2, ?_, ?_⟩ <;>
    simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, h1, h2, run_tmr_alloc_Sb,
      run_tmr_alloc_Sf, ha, registerUpdate_of_isSome h3]

end IFC.Claims.OpAlloc_4
