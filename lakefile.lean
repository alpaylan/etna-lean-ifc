import Lake
open Lake DSL

package «etna-lean-ifc» where

require «etna-lean-lib» from git "https://github.com/alpaylan/etna-lean-lib" @ "2b07cafe303a10f11518c58ab7f6f67503208d73"

/-- The IFC workload: the machine, the rule table with its mutants (marauders variations), the
property, the strategies, and the runner's workload value. -/
@[default_target] lean_lib EtnaLean where
  roots := #[`EtnaLean.IFC.Labels, `EtnaLean.IFC.Instructions, `EtnaLean.IFC.Utils,
    `EtnaLean.IFC.Rules, `EtnaLean.IFC.Memory, `EtnaLean.IFC.Machine, `EtnaLean.IFC.Impl, `EtnaLean.IFC.Indist, `EtnaLean.IFC.Reachability, `EtnaLean.IFC.SSNI, `EtnaLean.IFC.Shrinking, `EtnaLean.IFC.Props, `EtnaLean.IFC.Spec,
    `EtnaLean.IFC.Strategies, `EtnaLean.IFC.Registry]

/-- The ETNA runner: `lake exe etna IFC active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna where
  root := `Main

/-- The correctness proofs about the correct rule table (`Lib/`). The `Axioms.lean` file is not
built; `lake lean EtnaLean/IFC/Lib/Axioms.lean` prints the axioms. -/
@[default_target] lean_lib IFCProofs where
  roots := #[`EtnaLean.IFC.Lib.Lattice, `EtnaLean.IFC.Lib.Lists, `EtnaLean.IFC.Lib.Mem, `EtnaLean.IFC.Lib.Indist, `EtnaLean.IFC.Lib.Reach, `EtnaLean.IFC.Lib.Step, `EtnaLean.IFC.Lib.WF, `EtnaLean.IFC.Lib.MemIndist, `EtnaLean.IFC.Lib.Steps.Common, `EtnaLean.IFC.Lib.Steps.Low, `EtnaLean.IFC.Lib.Steps.High, `EtnaLean.IFC.Lib.SSNI, `EtnaLean.IFC.Lib.Refine, `EtnaLean.IFC.Lib.Mutants, `EtnaLean.IFC.Lib.Summary]

/-- The bug-quantification proofs: the rule table of the base code and of each of the 66 active
mutants as a module of its own (`Variants/`, generated from the marauders variations; the tables
of the four equivalent mutants are in `Lib/Mutants.lean`), and the per-mutant blind predicates and
claims (`Claims/<m>/`). Each module builds on its own (no root imports them together). -/
@[default_target] lean_lib IFCBugQuantification where
  globs := #[.submodules `EtnaLean.IFC.Variants, .submodules `EtnaLean.IFC.Claims]
