import EtnaLean.IFC.Claims.OpPGetOff_2.Pred
import EtnaLean.IFC.Lib.Lists
/-!
# IFC/OpPGetOff_2: S, and the `PGetOff` step under either table

The mutant's `PGetOff` rule is `≪ TRUE , Lab1 , BOT ≫` (base: `≪ TRUE , Lab1 , LabPC ≫`): the
step writes the same atom `Vint off @ K` into `r2` in both tables, and sets the new PC label to
`L` (buggy) instead of keeping `LPC` (base). `fstep_pgetoff_Sb` / `fstep_pgetoff_Sf` give both
steps as `pgetoffStep` with the new PC label as a parameter.
-/

namespace IFC.Claims.OpPGetOff_2
open IFC Etna Instr Value Atom Pointer Ptr_atom StackFrame Stack SState

/-- S under the buggy table: one step of both states. -/
def Sb : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sb_OpPGetOff_2.rules st1, fstep IFC.Sb_OpPGetOff_2.rules st2)

/-- S under the base table: one step of both states. -/
def Sf : Input → Option SState × Option SState
  | .Var _ st1 st2 => (fstep IFC.Sf.rules st1, fstep IFC.Sf.rules st2)

/-- A `PGetOff r1 r2` step whose new PC label is `pcl`: `r1` must hold a pointer `Ptr _ off`
labelled `K`, and `r2` is set to `Vint off @ K`. -/
def pgetoffStep (im : imem) (μ : memory) (σ : Stack) (r : regSet) (j : Int) (r1 r2 : regId)
    (pcl : Label) : Option SState :=
  match registerContent r r1 with
  | some (Atm (Vptr (Ptr _ off)) K) =>
    (registerUpdate r r2 (Atm (Vint off) K)).map fun r' => St im μ σ r' (PAtm (j + 1) pcl)
  | _ => none

theorem fstep_pgetoff_Sb {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} (hi : nth_error_Z im j = some (PGetOff r1 r2)) :
    fstep IFC.Sb_OpPGetOff_2.rules (St im μ σ r (PAtm j LPC)) =
      pgetoffStep im μ σ r j r1 r2 bot := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, pgetoffStep]
  have hrt : ∀ K, run_tmr IFC.Sb_OpPGetOff_2.rules .OpPGetOff #v[K] LPC = some (some K, bot) :=
    fun _ => rfl
  cases registerContent r r1 with
  | none => rfl
  | some a =>
    obtain ⟨v, K⟩ := a
    cases v with
    | Vptr p =>
      obtain ⟨fp, off⟩ := p
      simp only [hrt]
      cases registerUpdate r r2 (Atm (Vint off) K) <;> rfl
    | _ => rfl

theorem fstep_pgetoff_Sf {im : imem} {μ : memory} {σ : Stack} {r : regSet} {j : Int}
    {LPC : Label} {r1 r2 : regId} (hi : nth_error_Z im j = some (PGetOff r1 r2)) :
    fstep IFC.Sf.rules (St im μ σ r (PAtm j LPC)) = pgetoffStep im μ σ r j r1 r2 LPC := by
  simp only [fstep, SState_instr_lookup, instr_lookup, st_imem, st_pc, hi, Option.bind_eq_bind,
    Option.bind_some, pgetoffStep]
  have hrt : ∀ K, run_tmr IFC.Sf.rules .OpPGetOff #v[K] LPC = some (some K, LPC) :=
    fun _ => rfl
  cases registerContent r r1 with
  | none => rfl
  | some a =>
    obtain ⟨v, K⟩ := a
    cases v with
    | Vptr p =>
      obtain ⟨fp, off⟩ := p
      simp only [hrt]
      cases registerUpdate r r2 (Atm (Vint off) K) <;> rfl
    | _ => rfl

/-- `regInRange` is exactly "`registerUpdate` succeeds", and then the update is `List.set`. -/
theorem registerUpdate_of_regInRange {r : regSet} {r2 : regId} (a : Atom)
    (h : regInRange r r2 = true) :
    0 ≤ r2 ∧ r2.toNat < r.length ∧ registerUpdate r r2 a = some (r.set r2.toNat a) := by
  simp only [regInRange, registerContent, Option.isSome_iff_exists] at h
  obtain ⟨h0, hlt⟩ := Lib.nth_error_Z_some_iff.1 h
  have hlt' : r2.toNat < r.length := by omega
  refine ⟨h0, hlt', ?_⟩
  simp [registerUpdate, Lib.update_list_Z_eq, h0, hlt']

theorem regInRange_of_registerUpdate {r r' : regSet} {r2 : regId} {a : Atom}
    (h : registerUpdate r r2 a = some r') : regInRange r r2 = true := by
  obtain ⟨h0, hlt, _⟩ := Lib.update_list_Z_some h
  simp only [regInRange, registerContent, Option.isSome_iff_exists]
  exact Lib.nth_error_Z_some_iff.2 ⟨h0, by omega⟩

end IFC.Claims.OpPGetOff_2
