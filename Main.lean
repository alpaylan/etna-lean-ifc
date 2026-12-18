import EtnaLean.IFC.Registry
import EtnaLean.Runner

def main (args : List String) : IO UInt32 := Etna.runMain [IFC.workload] args
