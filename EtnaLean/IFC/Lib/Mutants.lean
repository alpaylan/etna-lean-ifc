import EtnaLean.IFC.Lib.Refine
/-!
# IFC correctness: the four mutants that only strengthen a side condition

`OpBRet_8`, `OpBRet_9`, `OpWrite_8` and `OpWrite_9` replace the side condition of `BRet` or
`Write` by a stronger one (the right-hand join loses one of its labels) and keep the result and
PC labels. Their tables are copies of `default_table` with the mutant active (`table_<m>`; the
text of each is checked line by line against the active code of `Impl.lean` after
`marauders set <m>`, outside the repository). Each refines `default_table`, so it satisfies
SSNI_smart (`ssni_smart_<m>`): no test can find these mutants, by a theorem.
-/

namespace IFC.Lib
open IFC OpCode IFC.Rules

/-- `default_table` with `OpBRet_8` active (`marauders set OpBRet_8`). -/
def table_OpBRet_8 : table := fun op =>
  match op with
  | .OpLab => ≪ TRUE , BOT , LabPC ≫
  | .OpMLab => ≪ TRUE , Lab1 , LabPC ≫
  | .OpPcLab => ≪ TRUE , BOT , LabPC ≫
  | .OpBCall => ≪ TRUE , JOIN (Lab2) (LabPC) , JOIN (Lab1) (LabPC) ≫
  | .OpBRet => ≪ LE (JOIN (Lab1) (LabPC)) (Lab2) , Lab2 , Lab3 ≫
  | .OpPutLab => ≪ TRUE , BOT , LabPC ≫
  | .OpNop => ≪ TRUE , __ , LabPC ≫
  | .OpPut => ≪ TRUE , BOT , LabPC ≫
  | .OpBinOp => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpJump => ≪ TRUE , __ , JOIN (LabPC) (Lab1) ≫
  | .OpBNZ => ≪ TRUE , __ , JOIN (Lab1) (LabPC) ≫
  | .OpLoad => ≪ TRUE , Lab3 , JOIN (LabPC) (JOIN (Lab1) (Lab2)) ≫
  | .OpStore => ≪ LE (JOIN (Lab1) (LabPC)) (Lab2) , Lab3 , LabPC ≫
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (JOIN (Lab2) (Lab4)) , Lab4 , LabPC ≫
  | .OpAlloc => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPSetOff => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPGetOff => ≪ TRUE , Lab1 , LabPC ≫
  | .OpMSize => ≪ TRUE , Lab2 , JOIN (LabPC) (Lab1) ≫
  | .OpMov => ≪ TRUE , Lab1 , LabPC ≫

/-- `default_table` with `OpBRet_9` active (`marauders set OpBRet_9`). -/
def table_OpBRet_9 : table := fun op =>
  match op with
  | .OpLab => ≪ TRUE , BOT , LabPC ≫
  | .OpMLab => ≪ TRUE , Lab1 , LabPC ≫
  | .OpPcLab => ≪ TRUE , BOT , LabPC ≫
  | .OpBCall => ≪ TRUE , JOIN (Lab2) (LabPC) , JOIN (Lab1) (LabPC) ≫
  | .OpBRet => ≪ LE (JOIN (Lab1) (LabPC)) (Lab3) , Lab2 , Lab3 ≫
  | .OpPutLab => ≪ TRUE , BOT , LabPC ≫
  | .OpNop => ≪ TRUE , __ , LabPC ≫
  | .OpPut => ≪ TRUE , BOT , LabPC ≫
  | .OpBinOp => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpJump => ≪ TRUE , __ , JOIN (LabPC) (Lab1) ≫
  | .OpBNZ => ≪ TRUE , __ , JOIN (Lab1) (LabPC) ≫
  | .OpLoad => ≪ TRUE , Lab3 , JOIN (LabPC) (JOIN (Lab1) (Lab2)) ≫
  | .OpStore => ≪ LE (JOIN (Lab1) (LabPC)) (Lab2) , Lab3 , LabPC ≫
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (JOIN (Lab2) (Lab4)) , Lab4 , LabPC ≫
  | .OpAlloc => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPSetOff => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPGetOff => ≪ TRUE , Lab1 , LabPC ≫
  | .OpMSize => ≪ TRUE , Lab2 , JOIN (LabPC) (Lab1) ≫
  | .OpMov => ≪ TRUE , Lab1 , LabPC ≫

/-- `default_table` with `OpWrite_8` active (`marauders set OpWrite_8`). -/
def table_OpWrite_8 : table := fun op =>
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
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (Lab2) , Lab4 , LabPC ≫
  | .OpAlloc => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPSetOff => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPGetOff => ≪ TRUE , Lab1 , LabPC ≫
  | .OpMSize => ≪ TRUE , Lab2 , JOIN (LabPC) (Lab1) ≫
  | .OpMov => ≪ TRUE , Lab1 , LabPC ≫

/-- `default_table` with `OpWrite_9` active (`marauders set OpWrite_9`). -/
def table_OpWrite_9 : table := fun op =>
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
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (Lab4) , Lab4 , LabPC ≫
  | .OpAlloc => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPSetOff => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  | .OpPGetOff => ≪ TRUE , Lab1 , LabPC ≫
  | .OpMSize => ≪ TRUE , Lab2 , JOIN (LabPC) (Lab1) ≫
  | .OpMov => ≪ TRUE , Lab1 , LabPC ≫

theorem table_OpBRet_8_refines : TableRefines table_OpBRet_8 default_table := by
  intro op
  cases op
  case OpBRet =>
    refine ⟨rfl, rfl, fun ev h => ?_⟩
    change flows _ _ = true at h
    change flows _ (join _ _) = true
    exact flows_trans h (flows_join_left _ _)
  all_goals exact RuleRefines.refl _

theorem table_OpBRet_9_refines : TableRefines table_OpBRet_9 default_table := by
  intro op
  cases op
  case OpBRet =>
    refine ⟨rfl, rfl, fun ev h => ?_⟩
    change flows _ _ = true at h
    change flows _ (join _ _) = true
    exact flows_trans h (flows_join_right _ _)
  all_goals exact RuleRefines.refl _

theorem table_OpWrite_8_refines : TableRefines table_OpWrite_8 default_table := by
  intro op
  cases op
  case OpWrite =>
    refine ⟨rfl, rfl, fun ev h => ?_⟩
    change flows _ _ = true at h
    change flows _ (join _ _) = true
    exact flows_trans h (flows_join_left _ _)
  all_goals exact RuleRefines.refl _

theorem table_OpWrite_9_refines : TableRefines table_OpWrite_9 default_table := by
  intro op
  cases op
  case OpWrite =>
    refine ⟨rfl, rfl, fun ev h => ?_⟩
    change flows _ _ = true at h
    change flows _ (join _ _) = true
    exact flows_trans h (flows_join_right _ _)
  all_goals exact RuleRefines.refl _

theorem ssni_smart_OpBRet_8 (v : Variation SState) : propSSNI_smart table_OpBRet_8 v ≠ some false :=
  ssni_smart_of_refines table_OpBRet_8_refines v

theorem ssni_smart_OpBRet_9 (v : Variation SState) : propSSNI_smart table_OpBRet_9 v ≠ some false :=
  ssni_smart_of_refines table_OpBRet_9_refines v

theorem ssni_smart_OpWrite_8 (v : Variation SState) : propSSNI_smart table_OpWrite_8 v ≠ some false :=
  ssni_smart_of_refines table_OpWrite_8_refines v

theorem ssni_smart_OpWrite_9 (v : Variation SState) : propSSNI_smart table_OpWrite_9 v ≠ some false :=
  ssni_smart_of_refines table_OpWrite_9_refines v

end IFC.Lib
