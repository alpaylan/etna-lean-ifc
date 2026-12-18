import EtnaLean.IFC.Props
import EtnaLean.IFC.Impl
/-!
# ETNA IFC: the property

`propSSNI_smart` (`etna-rocq-ifc/Src/SSNI.v`) at the rule table `default_table` of `Impl`, i.e.
whichever variant is active there (Rocq's `test_propSSNI_smart`).
-/

namespace IFC.Spec
open IFC

def prop_SSNI_smart (v : Variation SState) : Option Bool := propSSNI_smart default_table v

/-- The variant's properties, for the runner and the strategies. -/
def props : Props where
  SSNI_smart := prop_SSNI_smart

end IFC.Spec
