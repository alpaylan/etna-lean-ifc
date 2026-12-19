import EtnaLean.IFC.Claims.OpAlloc_1.Pred
import EtnaLean.IFC.Lib.Mem
/-!
# IFC/OpAlloc_1: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpAlloc_1.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the
result label of `Alloc`: `BOT` (buggy) against `JOIN Lab1 Lab2` (base), the labels of the size
and of the frame-label registers. The helpers here unfold `Alloc`'s step: its rule under both
tables (`run_tmr_alloc_Sb`, `run_tmr_alloc_Sf`), `alloc` for a non-negative size, the register
update of an existing register, and the operands `allocReady` names (`of_allocReady`).
-/

namespace IFC.Claims.OpAlloc_1
open IFC IFC.Lib Instr Value Atom Pointer Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpAlloc_1.rules st1, fstep IFC.Sb_OpAlloc_1.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_alloc_Sb (K K' Ll pc : Label) :
    run_tmr IFC.Sb_OpAlloc_1.rules .OpAlloc #v[K, K', Ll] pc = some (some bot, pc) := rfl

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

/-- The operands of a usable `Alloc`. -/
theorem of_allocReady {st : SState} (h : allocReady st = true) :
    ∃ r1 r2 r3 i K Ll K', SState_instr_lookup st = some (Alloc r1 r2 r3) ∧
      registerContent (st_regs st) r1 = some (Atm (Vint i) K) ∧ 0 ≤ i ∧
      registerContent (st_regs st) r2 = some (Atm (Vlab Ll) K') ∧
      (registerContent (st_regs st) r3).isSome := by
  unfold allocReady at h
  split at h
  · rename_i r1 r2 r3 hi
    simp only [Bool.and_eq_true, holdsSize, holdsLabel, isRegister] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    split at h1 <;> rename_i h1c
    · split at h2 <;> rename_i h2c
      · exact ⟨r1, r2, r3, _, _, _, _, hi, h1c, by simpa using h1, h2c, h3⟩
      · cases h2
    · cases h1
  · cases h

end IFC.Claims.OpAlloc_1
