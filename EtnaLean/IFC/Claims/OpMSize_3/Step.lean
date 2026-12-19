import EtnaLean.IFC.Claims.OpMSize_3.Pred
/-!
# IFC/OpMSize_3: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpMSize_3.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the PC
label of `MSize`: `LabPC` (buggy) against `JOIN LabPC Lab1` (base). So an `MSize ra rb` through a
pointer register `ra` (label `K`) to an existing frame (label `C`) steps to the same state under
both tables except for the new PC label, `LPC` against `LPC ⊔ K` (`fstep_msize_Sb`,
`fstep_msize_Sf`), and every other state steps the same (`fstep_Sb_eq_Sf_of_msizePointer_none`).
-/

namespace IFC.Claims.OpMSize_3
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpMSize_3.rules st1, fstep IFC.Sb_OpMSize_3.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_msize_Sb (k c pc : Label) :
    run_tmr IFC.Sb_OpMSize_3.rules .OpMSize #v[k, c] pc = some (some c, pc) := rfl

theorem run_tmr_msize_Sf (k c pc : Label) :
    run_tmr IFC.Sf.rules .OpMSize #v[k, c] pc = some (some c, join pc k) := rfl

/-- When the state's instruction is `MSize ra rb`, register `ra` holds a pointer `p` at label
`k`, and `p`'s frame exists with label `c`: `(rb, p, k, c)`. -/
def msizePointer (st : SState) : Option (regId × Pointer × Label × Label) :=
  match SState_instr_lookup st with
  | some (.MSize ra rb) =>
    match registerContent (st_regs st) ra with
    | some (.Atm (.Vptr p) k) =>
      match mlab (st_mem st) p with
      | some c => some (rb, p, k, c)
      | none => none
    | _ => none
  | _ => none

theorem msizePointer_eq_some {st : SState} {rb : regId} {p : Pointer} {k c : Label}
    (h : msizePointer st = some (rb, p, k, c)) :
    ∃ ra, SState_instr_lookup st = some (MSize ra rb) ∧
      registerContent (st_regs st) ra = some (Atm (Vptr p) k) ∧ mlab (st_mem st) p = some c := by
  unfold msizePointer at h
  split at h
  · rename_i ra rb' hi
    split at h
    · rename_i p' k' hr
      split at h
      · rename_i c' hc
        cases h
        exact ⟨ra, hi, hr, hc⟩
      · cases h
    · cases h
  · cases h

/-- A frame with a label has a size. -/
theorem msize_of_mlab {μ : memory} {p : Pointer} {c : Label} (h : mlab μ p = some c) :
    ∃ n, msize μ p = some n := by
  obtain ⟨fp, i⟩ := p
  cases hf : Memory.get_memframe μ fp with
  | none => simp [mlab, hf] at h
  | some f => obtain ⟨l, data⟩ := f; simp [msize, hf]

/-- The successor of an `MSize` step whose rule gives the PC label `rpc`. -/
def msizeResult (im : imem) (μ : memory) (σ : Stack) (r : regSet) (j : Int) (rb : regId)
    (p : Pointer) (c rpc : Label) : Option SState :=
  (msize μ p).bind fun n =>
    (registerUpdate r rb (Atm (Vint n) c)).bind fun r' => some (St im μ σ r' (PAtm (j + 1) rpc))

theorem fstep_msize_Sb {im μ σ r j LPC ra rb p k c}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (MSize ra rb))
    (hr : registerContent r ra = some (Atm (Vptr p) k)) (hc : mlab μ p = some c) :
    fstep IFC.Sb_OpMSize_3.rules (St im μ σ r (PAtm j LPC)) =
      msizeResult im μ σ r j rb p c LPC := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, hc, run_tmr_msize_Sb,
    msizeResult]

theorem fstep_msize_Sf {im μ σ r j LPC ra rb p k c}
    (hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) = some (MSize ra rb))
    (hr : registerContent r ra = some (Atm (Vptr p) k)) (hc : mlab μ p = some c) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      msizeResult im μ σ r j rb p c (join LPC k) := by
  simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some, hr, hc, run_tmr_msize_Sf,
    msizeResult]

/-- Off the changed `MSize` branch, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_msizePointer_none {st : SState} (h : msizePointer st = none) :
    fstep IFC.Sb_OpMSize_3.rules st = fstep IFC.Sf.rules st := by
  obtain ⟨im, μ, σ, r, ⟨j, LPC⟩⟩ := st
  cases hi : SState_instr_lookup (St im μ σ r (PAtm j LPC)) with
  | none => simp only [fstep, hi, Option.bind_eq_bind, Option.bind_none]
  | some instr =>
    cases instr
    case MSize ra rb =>
      simp only [msizePointer, hi, st_regs, st_mem] at h
      simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some]
      split
      · rename_i p k hr
        rw [hr] at h
        simp only at h
        cases hc : mlab μ p with
        | none => simp only [Option.bind_none]
        | some c => rw [hc] at h; cases h
      · rfl
    all_goals simp only [fstep, hi, Option.bind_eq_bind, Option.bind_some] <;> rfl

end IFC.Claims.OpMSize_3
