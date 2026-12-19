import EtnaLean.IFC.Machine
-- GENERATED from marauders output: marauders variant `OpWrite_10` active (`marauders set OpWrite_10`). Do not edit.
/-!
# IFC: `IFC.Sb_OpWrite_10.rules`

The active lines of `default_table` (`EtnaLean/IFC/Impl.lean`) with marauders variant `OpWrite_10` active (`marauders set OpWrite_10`),
as a table of its own, so that the claims can state the base code and every mutant side by side.
The machine (`fstep`), `indist`, `well_formed` and `propSSNI_smart` take the table as a parameter
and are shared.
-/

namespace IFC.Sb_OpWrite_10
open IFC OpCode IFC.Rules

def rules : table := fun op =>
  match op with
  | .OpLab => ≪ TRUE , BOT , LabPC ≫
  | .OpMLab => ≪ TRUE , Lab1 , LabPC ≫
  | .OpPcLab => ≪ TRUE , BOT , LabPC ≫
  | .OpBCall => ≪ TRUE , JOIN (Lab2) (LabPC) , JOIN (Lab1) (LabPC) ≫
  | .OpBRet => ≪ LE (JOIN (Lab1) (LabPC)) (JOIN (Lab2) (Lab3)) , Lab2 , Lab3 ≫
  | .OpPutLab => ≪ TRUE , BOT , LabPC ≫
  | .OpNop => ≪ TRUE , __ , LabPC ≫
  | .OpPut => ≪ TRUE , BOT , LabPC ≫
  | .OpBinOp => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpJump => ≪ TRUE , __ , JOIN (LabPC) (Lab1) ≫
  | .OpBNZ => ≪ TRUE , __ , JOIN (Lab1) (LabPC) ≫
  | .OpLoad => ≪ TRUE , Lab3 , JOIN (LabPC) (JOIN (Lab1) (Lab2)) ≫
  | .OpStore => ≪ LE (JOIN (Lab1) (LabPC)) (Lab2) , Lab3 , LabPC ≫
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (JOIN (Lab2) (Lab4)) , BOT , LabPC ≫
  | .OpAlloc => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPSetOff => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPGetOff => ≪ TRUE , Lab1 , LabPC ≫
  | .OpMSize => ≪ TRUE , Lab2 , JOIN (LabPC) (Lab1) ≫
  | .OpMov => ≪ TRUE , Lab1 , LabPC ≫

end IFC.Sb_OpWrite_10
