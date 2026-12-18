import EtnaLean.IFC.Lib.Mutants
/-!
# IFC correctness: summary

For the correct code (`Impl` with no mutant active):

**PROVED.** `Spec.prop_SSNI_smart` (`propSSNI_smart default_table`, the property the workload
tests) never answers `some false`: `ssni_smart_correct_spec`. The proof is about the actual
definitions (`fstep`, `indist`, `well_formed` with its fuelled `reachable_from_root_set`,
`propSSNI_smart`), in the standard unwinding of Hriţcu et al. ("Testing Noninterference,
Quickly"):

- `Lib/Lattice.lean`: `flows` is a partial order with `join` as least upper bound.
- `Lib/Lists.lean`, `Lib/Mem.lean`: the list helpers and the memory operations (frames after
  `store` / `alloc`).
- `Lib/Indist.lean`: indistinguishability of atoms, frames, memories (pointwise on blocks with an
  observable stamp, `indist_mem_iff`) is an equivalence; `cropTop` preserves related stacks.
- `Lib/Reach.lean`: a fuel-free reachability relation `Reach`, for which `reachable` is sound and
  complete (its fuel never runs out), so `well_formed` is `WF` (`well_formed_iff`).
- `Lib/Step.lean`: the step relation `Step` of the correct table, one rule per instruction;
  every `fstep default_table` step is one (`step_of_fstep`).
- `Lib/WF.lean`: steps preserve well-formedness (`Step.wf`).
- `Lib/MemIndist.lean`: stores and allocations versus indistinguishability.
- `Lib/Steps/Low.lean`: an observable PC (`ssni_low`); `Lib/Steps/High.lean`: a non-observable
  PC that stays so (`ssni_high_stay`) or returns to an observable one (`ssni_high_ret`).
- `Lib/SSNI.lean`: the three branches of `propSSNI_smart` (`ssni_smart_correct`).

**The four mutants no test finds satisfy the property too.** A table whose rules have the
result and PC labels of `default_table` and stronger side conditions refines it
(`TableRefines`), and every `some b` answer of its `propSSNI_smart` is one of `default_table`'s
(`Lib/Refine.lean`). `OpBRet_8`, `OpBRet_9`, `OpWrite_8`, `OpWrite_9` are such tables
(`Lib/Mutants.lean`: copies of `default_table` with the mutant active, the text checked against
`marauders set`), so `propSSNI_smart` under each never answers `some false`
(`ssni_smart_OpBRet_8` ... `ssni_smart_OpWrite_9`): they are equivalent mutants for SSNI_smart.

Non-vacuity: the property does answer `some true` (`prop_SSNI_smart_nop`, a `Nop` at an
observable PC, checked by `rfl`). Axioms: `Lib/Axioms.lean`.
-/

namespace IFC.Lib
open IFC Instr Ptr_atom SState

theorem ssni_smart_correct_spec : ∀ v, Spec.prop_SSNI_smart v ≠ some false :=
  ssni_smart_correct

/-- One `Nop` at an observable PC, empty memory, stack and registers, against itself. -/
def nopVariation : Variation SState :=
  .Var .L (St [Nop] (Memory.empty Atom) (.ST []) [] (PAtm 0 .L))
    (St [Nop] (Memory.empty Atom) (.ST []) [] (PAtm 0 .L))

theorem prop_SSNI_smart_nop : Spec.prop_SSNI_smart nopVariation = some true := by rfl

end IFC.Lib
