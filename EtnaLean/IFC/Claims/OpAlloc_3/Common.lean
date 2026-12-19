import EtnaLean.IFC.Claims.OpAlloc_3.Pred
import EtnaLean.IFC.Lib.Mem
/-!
# IFC/OpAlloc_3: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpAlloc_3.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the
result label of `Alloc`: `Lab2` (buggy, the label `K'` of the frame-label register) against
`JOIN Lab1 Lab2` (base, `K ⊔ K'`, with `K` the label of the size register). The helpers here
unfold `Alloc`'s step: its rule under both tables (`run_tmr_alloc_Sb`, `run_tmr_alloc_Sf`),
`alloc` for a non-negative size, the register update of an existing register, and the operands
b's `allocOperandLabels` names (`of_allocOperandLabels`).
-/

namespace IFC.Claims.OpAlloc_3
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpAlloc_3.rules st1, fstep IFC.Sb_OpAlloc_3.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_alloc_Sb (K K' Ll pc : Label) :
    run_tmr IFC.Sb_OpAlloc_3.rules .OpAlloc #v[K, K', Ll] pc = some (some K', pc) := rfl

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

/-- The operands of a well-typed `Alloc`, as b's `allocOperandLabels` reads them. -/
theorem of_allocOperandLabels {st : SState} {K K' : Label}
    (h : allocOperandLabels st = some (K, K')) :
    ∃ r1 r2 r3 i Ll, SState_instr_lookup st = some (Alloc r1 r2 r3) ∧
      registerContent (st_regs st) r1 = some (Atm (Vint i) K) ∧ 0 ≤ i ∧
      registerContent (st_regs st) r2 = some (Atm (Vlab Ll) K') ∧
      (registerContent (st_regs st) r3).isSome := by
  unfold allocOperandLabels at h
  split at h
  · rename_i r1 r2 r3 hi
    split at h
    · rename_i i k _ k' _ h1 h2 h3
      split at h
      · rename_i hi0
        cases h
        exact ⟨r1, r2, r3, i, _, hi, h1, hi0, h2, by simp [h3]⟩
      · cases h
    · cases h
  · cases h

end IFC.Claims.OpAlloc_3
