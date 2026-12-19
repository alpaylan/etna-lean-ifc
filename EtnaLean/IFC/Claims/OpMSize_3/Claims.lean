import EtnaLean.IFC.Claims.OpMSize_3.BS
import EtnaLean.IFC.Claims.OpMSize_3.FS
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpMSize_3: bug soundness, fix correctness, fix soundness

- BS (`bug_soundness`, PROVED, `BS.lean`): on a valid member, the buggy `MSize` keeps both PC
  labels observable while register `rb` of the two results holds distinguishable atoms (the sizes
  and labels of the two frames), so `indist` of the results fails on the registers. Non-vacuity:
  `bs_witness`.
- FC (`fix_correctness`, PROVED): `IFC.Lib.ssni_smart_correct`, for every input.
- FS (`fix_soundness_refuted`, REFUTED, `FS.lean`), quantified by an exact footprint (`changed`:
  some state's `MSize ra rb` steps through a pointer at label `k` with `k ⋢ pc_lab`), a pure input
  condition (`fs_footprint_same`, `fs_footprint_changed`), with `member ⊆ changed`
  (`member_changed`). P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so outside the
  footprint P holds (`P_of_not_changed`). Inside `changed ∖ member` there is collateral change
  (`collateral_witness`: S changes, P holds).
-/

namespace IFC.Claims.OpMSize_3
open IFC Etna Instr Value Atom Ptr_atom SState Stack

/-! ## BS: non-vacuity -/

/-- Two frames at stamp `L`: `(0, L)` labelled `L` and `(1, L)` labelled `H`, both empty. -/
def bsMem : memory := ⟨[(.L, [.Fr .L [], .Fr .H []])]⟩

/-- `MSize 0 0` from PC `0@L` with register `0` a pointer at `H` to frame `(i, L)`. -/
def bsState (i : Int) : SState :=
  St [MSize 0 0] bsMem (ST []) [Atm (Vptr (.Ptr (i, .L) 0)) .H] (PAtm 0 .L)

/-- Observed at `L`, the secret pointer names the `L` frame in one state and the `H` frame in the
other: the results hold `0@L` against `0@H` at an observable PC. -/
def bsWitness : Input := .Var .L (bsState 0) (bsState 1)

theorem bs_witness :
    Valid bsWitness ∧ member bsWitness = true ∧
      propSSNI_smart IFC.Sb_OpMSize_3.rules bsWitness = some false :=
  ⟨(by decide : validB bsWitness = true), by decide, by decide⟩

/-! ## FC -/

/-- `Pf` holds for every input: the base table is `default_table`. -/
theorem Pf_holds (x : Input) : Pf x := IFC.Lib.ssni_smart_correct x

theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => Pf_holds x

/-! ## FS quantified: outside the footprint P holds -/

/-- Outside the footprint P holds, so every failure of P lies in `changed`. -/
theorem P_of_not_changed (x : Input) (h : changed x = false) : P x :=
  (P_iff_Pf_of_Sb_eq_Sf x ((Sb_eq_Sf_iff x).2 h)).2 (Pf_holds x)

end IFC.Claims.OpMSize_3
