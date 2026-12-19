import EtnaLean.IFC.Claims.OpMSize_1.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpMSize_1: one step of the buggy and the base table

`Sb` / `Sf`: one `fstep` of both states of an input under the buggy table
(`IFC.Sb_OpMSize_1.rules`) and the base table (`IFC.Sf.rules`). The tables differ only in the
result label of `MSize`: `bot` (buggy) against the frame label `C` (base, `Lab2`); the new PC
label `LPC ⊔ K` is the same. So at an enabled `MSize r1 r2` (a pointer `p @ K` in `r1`, a frame
at `p` of label `C` and size `n`, an existing `r2`), both tables write `Vint n` into `r2`, with
label `bot` (buggy) or `C` (base) (`fstep_msize_Sb`, `fstep_msize_Sf`); everywhere else they step
the same.
-/

namespace IFC.Claims.OpMSize_1
open IFC Instr Value Atom Ptr_atom SState

/-- One step of both states under the buggy table. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpMSize_1.rules st1, fstep IFC.Sb_OpMSize_1.rules st2)

/-- One step of both states under the base table. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

theorem run_tmr_msize_Sb (K C LPC : Label) :
    run_tmr IFC.Sb_OpMSize_1.rules .OpMSize #v[K, C] LPC = some (some bot, join LPC K) := rfl

theorem run_tmr_msize_Sf (K C LPC : Label) :
    run_tmr IFC.Sf.rules .OpMSize #v[K, C] LPC = some (some C, join LPC K) := rfl

/-- `msize` and `mlab` read the same frame: one exists iff the other does. -/
theorem mlab_of_msize {μ : memory} {p : Pointer} {n : Nat} (h : msize μ p = some n) :
    ∃ C, mlab μ p = some C := by
  obtain ⟨fp, i⟩ := p
  simp only [msize, mlab] at h ⊢
  split at h
  · rename_i l _ _; exact ⟨l, rfl⟩
  · cases h

theorem msize_of_mlab {μ : memory} {p : Pointer} {C : Label} (h : mlab μ p = some C) :
    ∃ n, msize μ p = some n := by
  obtain ⟨fp, i⟩ := p
  simp only [msize, mlab] at h ⊢
  split at h
  · rename_i _ d _; exact ⟨d.length, rfl⟩
  · cases h

/-- An `MSize r1 r2` through a pointer register into an existing frame, under a table whose
`MSize` rule gives the result label `rl` and the new PC label `pcl`. -/
theorem fstep_msize {t : table} {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K C rl pcl : Label} {r1 r2 : regId} {p : Pointer} {n : Nat}
    (hi : nth_error_Z im j = some (MSize r1 r2)) (hr : registerContent r r1 = some (Atm (Vptr p) K))
    (hc : mlab μ p = some C) (hn : msize μ p = some n)
    (ht : run_tmr t .OpMSize #v[K, C] LPC = some (some rl, pcl)) :
    fstep t (St im μ σ r (PAtm j LPC)) =
      (registerUpdate r r2 (Atm (Vint n) rl)).map fun r' => St im μ σ r' (PAtm (j + 1) pcl) := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, hr, hc, ht, hn]
  cases registerUpdate r r2 (Atm (Vint n) rl) <;> rfl

theorem fstep_msize_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K C : Label} {r1 r2 : regId} {p : Pointer} {n : Nat}
    (hi : nth_error_Z im j = some (MSize r1 r2)) (hr : registerContent r r1 = some (Atm (Vptr p) K))
    (hc : mlab μ p = some C) (hn : msize μ p = some n) :
    fstep IFC.Sb_OpMSize_1.rules (St im μ σ r (PAtm j LPC)) =
      (registerUpdate r r2 (Atm (Vint n) bot)).map
        fun r' => St im μ σ r' (PAtm (j + 1) (join LPC K)) :=
  fstep_msize hi hr hc hn (run_tmr_msize_Sb K C LPC)

theorem fstep_msize_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC K C : Label} {r1 r2 : regId} {p : Pointer} {n : Nat}
    (hi : nth_error_Z im j = some (MSize r1 r2)) (hr : registerContent r r1 = some (Atm (Vptr p) K))
    (hc : mlab μ p = some C) (hn : msize μ p = some n) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) =
      (registerUpdate r r2 (Atm (Vint n) C)).map
        fun r' => St im μ σ r' (PAtm (j + 1) (join LPC K)) :=
  fstep_msize hi hr hc hn (run_tmr_msize_Sf K C LPC)

/-- Off `MSize`, the two tables step the same. -/
theorem fstep_Sb_eq_Sf_of_instr {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {instr : Instr} (hi : nth_error_Z im j = some instr)
    (hne : ∀ r1 r2, instr ≠ MSize r1 r2) :
    fstep IFC.Sb_OpMSize_1.rules (St im μ σ r (PAtm j LPC)) =
      fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) := by
  cases instr
  case MSize => exact absurd rfl (hne _ _)
  all_goals
    simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi,
      Option.bind_eq_bind, Option.bind_some]
  all_goals rfl

theorem registerUpdate_some {r : regSet} {d : regId} {b : Atom} (x : Atom)
    (h : registerContent r d = some b) : ∃ r', registerUpdate r d x = some r' := by
  obtain ⟨h0, hlt⟩ := IFC.Lib.nth_error_Z_some_iff.1 ⟨b, h⟩
  exact ⟨_, by unfold registerUpdate; rw [IFC.Lib.update_list_Z_eq, ite_eq_left ⟨h0, by omega⟩]⟩

theorem registerUpdate_none {r : regSet} {d : regId} (x : Atom)
    (h : registerContent r d = none) : registerUpdate r d x = none := by
  unfold registerUpdate
  rw [IFC.Lib.update_list_Z_eq, ite_eq_right]
  rintro ⟨h0, hlt⟩
  obtain ⟨b, hb⟩ := (IFC.Lib.nth_error_Z_some_iff (l := r) (n := d)).2 ⟨h0, by omega⟩
  unfold registerContent at h
  rw [h] at hb
  cases hb

end IFC.Claims.OpMSize_1
