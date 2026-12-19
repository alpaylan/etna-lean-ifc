import Lake
open Lake DSL

package «etna-lean-ifc-basalt» where

require «etna-lean-ifc» from ".."

require basalt from git "https://github.com/hgoldstein95/basalt" @ "ffca97ec79534b2f75b50058cfb8655a24416920"

/-- The IFC workload's property under a Basalt generator (`BasaltIFC.Gen`, `BasaltIFC.Props`). -/
@[default_target] lean_lib BasaltIFC where
  roots := #[`BasaltIFC.Gen, `BasaltIFC.Props]

/-- `lake exe etna_basalt IFC active <property|all> <strategy> [options]`. -/
@[default_target] lean_exe etna_basalt where
  root := `BasaltIFC.Main
