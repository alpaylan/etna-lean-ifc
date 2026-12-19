import EtnaLean.IFC.Claims.OpMSize_1.Step
import EtnaLean.IFC.Lib.Indist
/-!
# IFC/OpMSize_1: bug soundness

On a valid member, st1's PC is observable, so `indist` makes st2's PC, instruction memory and the
pointer register `r1` equal to st1's, and its register list as long (`member_spec`,
`Lib.indist_St_low`). Both buggy steps run (`fstep_msize_Sb`) to the same observable PC
`(j + 1) @ LPC ⊔ K` and write `Vint n1 @ bot` / `Vint n2 @ bot` into `r2`. So `propSSNI_smart`
takes its "st1 low" branch and answers `indist lab st1' st2' && …`, and `indist` fails at `r2`:
a `bot`-labelled atom is observable and `n1 ≠ n2`.
-/

namespace IFC.Claims.OpMSize_1
open IFC Etna Instr Value Atom Ptr_atom SState

/-- What a member says about its two states. -/
theorem member_spec {lab : Label} {st1 st2 : SState} (hm : member (.Var lab st1 st2) = true) :
    ∃ r1 r2 p K b n1 n2, flows (pc_lab (st_pc st1)) lab = true ∧
      SState_instr_lookup st1 = some (MSize r1 r2) ∧
      registerContent (st_regs st1) r1 = some (Atm (Vptr p) K) ∧ flows K lab = true ∧
      registerContent (st_regs st1) r2 = some b ∧
      msize (st_mem st1) p = some n1 ∧ msize (st_mem st2) p = some n2 ∧ n1 ≠ n2 := by
  simp only [member, Bool.and_eq_true, is_low_SState, isLow] at hm
  obtain ⟨hlow, hm⟩ := hm
  cases ho : msizeOperands st1 with
  | none => simp [ho] at hm
  | some rr =>
    obtain ⟨r1, r2⟩ := rr
    cases hp : lowPointerIn lab st1 r1 with
    | none => simp [ho, hp] at hm
    | some p =>
      simp only [ho, hp, Bool.and_eq_true] at hm
      obtain ⟨hreg, hdiff⟩ := hm
      unfold msizeOperands at ho
      split at ho
      · rename_i r1' r2' hi
        simp only [Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        unfold lowPointerIn at hp
        split at hp
        · rename_i p' K hr
          split at hp
          · rename_i hK
            cases hp
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hreg
            unfold frameSizesDiffer at hdiff
            split at hdiff
            · rename_i n1 n2 h1 h2
              exact ⟨_, _, _, K, b, n1, n2, hlow, hi, hr, hK, hb, h1, h2,
                by simpa using hdiff⟩
            · cases hdiff
          · cases hp
        · cases hp
      · cases ho

theorem bug_soundness : ∀ x, Valid x → member x = true → ¬ P x := by
  rintro ⟨lab, ⟨im1, μ1, ⟨s1⟩, rs1, ⟨j1, LPC1⟩⟩, ⟨im2, μ2, ⟨s2⟩, rs2, ⟨j2, LPC2⟩⟩⟩ hv hm hP
  obtain ⟨r1, r2, p, K, b, n1, n2, hlow, hi, hr, hK, hb, hn1, hn2, hne⟩ := member_spec hm
  simp only [st_pc, pc_lab, SState_instr_lookup, instr_lookup, st_imem, st_regs, st_mem]
    at hlow hi hr hb hn1 hn2
  have hv' : (indist lab (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1))
      (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2)) &&
      well_formed (St im1 μ1 (.ST s1) rs1 (PAtm j1 LPC1)) &&
      well_formed (St im2 μ2 (.ST s2) rs2 (PAtm j2 LPC2))) = true := hv
  have hind0 := (Bool.and_eq_true _ _ ▸ (Bool.and_eq_true _ _ ▸ hv').1).1
  obtain ⟨rfl, -, hpc, -, hregs⟩ := Lib.indist_St_low hind0 hlow
  injection hpc with hj hL
  subst hj hL
  -- st2's pointer register holds the same observable pointer, and `r2` exists in st2
  have hr2 : registerContent rs2 r1 = some (Atm (Vptr p) K) := by
    have h := Lib.indist_list_nth_error_Z hregs r1
    unfold registerContent at hr ⊢
    rw [hr] at h
    cases e : nth_error_Z rs2 r1 with
    | none => rw [e] at h; cases h
    | some a =>
      rw [e] at h
      obtain ⟨v, l⟩ := a
      obtain ⟨rfl, hv⟩ := Lib.indist_atom_iff.1 h
      rw [hv hK]
  have hb2 : ∃ b2, registerContent rs2 r2 = some b2 := by
    obtain ⟨h0, hlt⟩ := Lib.nth_error_Z_some_iff.1 ⟨b, hb⟩
    exact Lib.nth_error_Z_some_iff.2 ⟨h0, by rw [← Lib.indist_list_length hregs]; exact hlt⟩
  obtain ⟨b2, hb2⟩ := hb2
  obtain ⟨C1, hc1⟩ := mlab_of_msize hn1
  obtain ⟨C2, hc2⟩ := mlab_of_msize hn2
  obtain ⟨rs1', hu1⟩ := registerUpdate_some (Atm (Vint n1) bot) hb
  obtain ⟨rs2', hu2⟩ := registerUpdate_some (Atm (Vint n2) bot) hb2
  have hs1 := fstep_msize_Sb (σ := .ST s1) (LPC := LPC1) hi hr hc1 hn1
  have hs2 := fstep_msize_Sb (σ := .ST s2) (LPC := LPC1) hi hr2 hc2 hn2
  rw [hu1] at hs1
  rw [hu2] at hs2
  have hlow' : flows (join LPC1 K) lab = true := Lib.flows_join_of hlow hK
  -- the results differ observably at `r2`
  have hind : indist lab (St im1 μ1 (.ST s1) rs1' (PAtm (j1 + 1) (join LPC1 K)))
      (St im1 μ2 (.ST s2) rs2' (PAtm (j1 + 1) (join LPC1 K))) = false := by
    cases h : indist lab _ _
    · rfl
    obtain ⟨-, -, -, -, hrg⟩ := Lib.indist_St_low h hlow'
    have e1 : nth_error_Z rs1' r2 = some (Atm (Vint n1) bot) := by
      rw [Lib.nth_error_Z_update hu1]; simp
    have e2 : nth_error_Z rs2' r2 = some (Atm (Vint n2) bot) := by
      rw [Lib.nth_error_Z_update hu2]; simp
    have ha := Lib.indist_list_nth_error_Z_some hrg e1 e2
    obtain ⟨-, hval⟩ := Lib.indist_atom_iff.1 ha
    cases hval (Lib.flows_bot lab)
    exact absurd rfl hne
  unfold P Holds at hP
  apply hP
  simp only [propSSNI_smart, hv', ite_true, Option.map_some, hs1, hs2, is_low_SState, st_pc,
    pc_lab, isLow, hlow, hind, Bool.false_and]

end IFC.Claims.OpMSize_1
