import EtnaLean.IFC.Spec
import EtnaLean.IFC.Strategies
/-!
# ETNA IFC: the workload, for the runner

The workload has one variant, `active`: the rule table currently active in `Impl.lean`. The correct
table is active by default; `marauders set <mutant>` (or etna-cli, before it builds) activates a
mutant.
-/

namespace IFC

def workload : Etna.Workload where
  name := "IFC"
  variants := ["active"]
  strategies := Strategies.strategies.map (·.name)
  tests v s := do
    if v != "active" then none
    let st ← Strategies.strategies.find? (·.name == s)
    pure (Strategies.tests st Spec.props)

end IFC
