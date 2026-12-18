import EtnaLean.IFC.SSNI
/-!
# ETNA IFC: the properties of one variant, as a record
-/

namespace IFC

structure Props where
  SSNI_smart : Variation SState → Option Bool

end IFC
