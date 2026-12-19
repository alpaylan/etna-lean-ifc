import EtnaLean.IFC.Claims.OpBCall_4.Pred
import EtnaLean.IFC.Lib.SSNI
/-!
# IFC/OpBCall_4: fix correctness

`Pf x` for every `x`, from `IFC.Lib.ssni_smart_correct` (`IFC.Sf.rules = default_table` by `rfl`).
-/

namespace IFC.Claims.OpBCall_4

/-- The base table satisfies SSNI_smart on every input. -/
theorem pf_holds (x : Input) : Pf x := by
  have h : IFC.Sf.rules = default_table := rfl
  unfold Pf Etna.Holds
  rw [h]
  exact IFC.Lib.ssni_smart_correct x

/-- **FC, PROVED** (unconditionally; the hypotheses are unused). -/
theorem fix_correctness : ∀ x, Valid x → member x = true → Pf x :=
  fun x _ _ => pf_holds x

end IFC.Claims.OpBCall_4
