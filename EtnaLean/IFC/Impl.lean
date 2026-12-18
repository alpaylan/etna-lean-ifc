import EtnaLean.IFC.Machine
/-!
# ETNA IFC: the rule table, with its mutants

The correct rule table `default_table` of `etna-rocq-ifc/Src/Machine.v` (QuickChick's IFC machine,
"Testing Noninterference, Quickly"), with all 70 of its mutants, in the Rocq order and under the
Rocq names (`OpLab_1` ... `OpMov_2`). Each mutant replaces the rule of one instruction: it drops
or changes a part of the side condition (`allow`), of the result label or of the PC label.

Mutants are marauders variations (github.com/alpaylan/marauders, Lean syntax; markers are comments
with the `|` marker), one per instruction, named after its opcode. The correct code is active;
`marauders set <mutant>` activates a mutant in place and `marauders reset` restores the correct
code. Only the table is mutated: the machine (`fstep`), the indistinguishability relation, the
well-formedness check and the generators are shared by every variant.
-/

namespace IFC
open OpCode Rules

def default_table : table := fun op =>
  match op with
  /-| OpLab -/
  | .OpLab => ≪ TRUE , BOT , LabPC ≫
  /-|| OpLab_1 -/
  /-|
  | .OpLab => ≪ TRUE , BOT , BOT ≫
  -/
  /- |-/
  /-| OpMLab -/
  | .OpMLab => ≪ TRUE , Lab1 , LabPC ≫
  /-|| OpMLab_1 -/
  /-|
  | .OpMLab => ≪ TRUE , BOT , LabPC ≫
  -/
  /-|| OpMLab_2 -/
  /-|
  | .OpMLab => ≪ TRUE , Lab1 , BOT ≫
  -/
  /- |-/
  /-| OpPcLab -/
  | .OpPcLab => ≪ TRUE , BOT , LabPC ≫
  /-|| OpPcLab_1 -/
  /-|
  | .OpPcLab => ≪ TRUE , BOT , BOT ≫
  -/
  /- |-/
  /-| OpBCall -/
  | .OpBCall => ≪ TRUE , JOIN (Lab2) (LabPC) , JOIN (Lab1) (LabPC) ≫
  /-|| OpBCall_1 -/
  /-|
  | .OpBCall => ≪ TRUE , BOT , JOIN (Lab1) (LabPC) ≫
  -/
  /-|| OpBCall_2 -/
  /-|
  | .OpBCall => ≪ TRUE , Lab2 , JOIN (Lab1) (LabPC) ≫
  -/
  /-|| OpBCall_3 -/
  /-|
  | .OpBCall => ≪ TRUE , LabPC , JOIN (Lab1) (LabPC) ≫
  -/
  /-|| OpBCall_4 -/
  /-|
  | .OpBCall => ≪ TRUE , JOIN (Lab2) (LabPC) , BOT ≫
  -/
  /-|| OpBCall_5 -/
  /-|
  | .OpBCall => ≪ TRUE , JOIN (Lab2) (LabPC) , Lab1 ≫
  -/
  /-|| OpBCall_6 -/
  /-|
  | .OpBCall => ≪ TRUE , JOIN (Lab2) (LabPC) , LabPC ≫
  -/
  /- |-/
  /-| OpBRet -/
  | .OpBRet => ≪ LE (JOIN (Lab1) (LabPC)) (JOIN (Lab2) (Lab3)) , Lab2 , Lab3 ≫
  /-|| OpBRet_1 -/
  /-|
  | .OpBRet => ≪ TRUE , Lab2 , Lab3 ≫
  -/
  /-|| OpBRet_2 -/
  /-|
  | .OpBRet => ≪ LE (Lab1) (Lab2) , Lab2 , Lab3 ≫
  -/
  /-|| OpBRet_3 -/
  /-|
  | .OpBRet => ≪ LE (Lab1) (Lab3) , Lab2 , Lab3 ≫
  -/
  /-|| OpBRet_4 -/
  /-|
  | .OpBRet => ≪ LE (Lab1) (JOIN (Lab2) (Lab3)) , Lab2 , Lab3 ≫
  -/
  /-|| OpBRet_5 -/
  /-|
  | .OpBRet => ≪ LE (LabPC) (Lab2) , Lab2 , Lab3 ≫
  -/
  /-|| OpBRet_6 -/
  /-|
  | .OpBRet => ≪ LE (LabPC) (Lab3) , Lab2 , Lab3 ≫
  -/
  /-|| OpBRet_7 -/
  /-|
  | .OpBRet => ≪ LE (LabPC) (JOIN (Lab2) (Lab3)) , Lab2 , Lab3 ≫
  -/
  /-|| OpBRet_8 -/
  /-|
  | .OpBRet => ≪ LE (JOIN (Lab1) (LabPC)) (Lab2) , Lab2 , Lab3 ≫
  -/
  /-|| OpBRet_9 -/
  /-|
  | .OpBRet => ≪ LE (JOIN (Lab1) (LabPC)) (Lab3) , Lab2 , Lab3 ≫
  -/
  /-|| OpBRet_10 -/
  /-|
  | .OpBRet => ≪ LE (JOIN (Lab1) (LabPC)) (JOIN (Lab2) (Lab3)) , BOT , Lab3 ≫
  -/
  /-|| OpBRet_11 -/
  /-|
  | .OpBRet => ≪ LE (JOIN (Lab1) (LabPC)) (JOIN (Lab2) (Lab3)) , Lab2 , BOT ≫
  -/
  /- |-/
  /-| OpPutLab -/
  | .OpPutLab => ≪ TRUE , BOT , LabPC ≫
  /-|| OpPutLab_1 -/
  /-|
  | .OpPutLab => ≪ TRUE , BOT , BOT ≫
  -/
  /- |-/
  /-| OpNop -/
  | .OpNop => ≪ TRUE , __ , LabPC ≫
  /-|| OpNop_1 -/
  /-|
  | .OpNop => ≪ TRUE , __ , BOT ≫
  -/
  /- |-/
  /-| OpPut -/
  | .OpPut => ≪ TRUE , BOT , LabPC ≫
  /-|| OpPut_1 -/
  /-|
  | .OpPut => ≪ TRUE , BOT , BOT ≫
  -/
  /- |-/
  /-| OpBinOp -/
  | .OpBinOp => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  /-|| OpBinOp_1 -/
  /-|
  | .OpBinOp => ≪ TRUE , BOT , LabPC ≫
  -/
  /-|| OpBinOp_2 -/
  /-|
  | .OpBinOp => ≪ TRUE , Lab1 , LabPC ≫
  -/
  /-|| OpBinOp_3 -/
  /-|
  | .OpBinOp => ≪ TRUE , Lab2 , LabPC ≫
  -/
  /-|| OpBinOp_4 -/
  /-|
  | .OpBinOp => ≪ TRUE , JOIN (Lab1) (Lab2) , BOT ≫
  -/
  /- |-/
  /-| OpJump -/
  | .OpJump => ≪ TRUE , __ , JOIN (LabPC) (Lab1) ≫
  /-|| OpJump_1 -/
  /-|
  | .OpJump => ≪ TRUE , __ , BOT ≫
  -/
  /-|| OpJump_2 -/
  /-|
  | .OpJump => ≪ TRUE , __ , LabPC ≫
  -/
  /-|| OpJump_3 -/
  /-|
  | .OpJump => ≪ TRUE , __ , Lab1 ≫
  -/
  /- |-/
  /-| OpBNZ -/
  | .OpBNZ => ≪ TRUE , __ , JOIN (Lab1) (LabPC) ≫
  /-|| OpBNZ_1 -/
  /-|
  | .OpBNZ => ≪ TRUE , __ , BOT ≫
  -/
  /-|| OpBNZ_2 -/
  /-|
  | .OpBNZ => ≪ TRUE , __ , Lab1 ≫
  -/
  /-|| OpBNZ_3 -/
  /-|
  | .OpBNZ => ≪ TRUE , __ , LabPC ≫
  -/
  /- |-/
  /-| OpLoad -/
  | .OpLoad => ≪ TRUE , Lab3 , JOIN (LabPC) (JOIN (Lab1) (Lab2)) ≫
  /-|| OpLoad_1 -/
  /-|
  | .OpLoad => ≪ TRUE , BOT , JOIN (LabPC) (JOIN (Lab1) (Lab2)) ≫
  -/
  /-|| OpLoad_2 -/
  /-|
  | .OpLoad => ≪ TRUE , Lab3 , BOT ≫
  -/
  /-|| OpLoad_3 -/
  /-|
  | .OpLoad => ≪ TRUE , Lab3 , LabPC ≫
  -/
  /-|| OpLoad_4 -/
  /-|
  | .OpLoad => ≪ TRUE , Lab3 , JOIN (Lab1) (Lab2) ≫
  -/
  /- |-/
  /-| OpStore -/
  | .OpStore => ≪ LE (JOIN (Lab1) (LabPC)) (Lab2) , Lab3 , LabPC ≫
  /-|| OpStore_1 -/
  /-|
  | .OpStore => ≪ TRUE , Lab3 , LabPC ≫
  -/
  /-|| OpStore_2 -/
  /-|
  | .OpStore => ≪ LE (Lab1) (Lab2) , Lab3 , LabPC ≫
  -/
  /-|| OpStore_3 -/
  /-|
  | .OpStore => ≪ LE (LabPC) (Lab2) , Lab3 , LabPC ≫
  -/
  /-|| OpStore_4 -/
  /-|
  | .OpStore => ≪ LE (JOIN (Lab1) (LabPC)) (Lab2) , BOT , LabPC ≫
  -/
  /-|| OpStore_5 -/
  /-|
  | .OpStore => ≪ LE (JOIN (Lab1) (LabPC)) (Lab2) , Lab3 , BOT ≫
  -/
  /- |-/
  /-| OpWrite -/
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (JOIN (Lab2) (Lab4)) , Lab4 , LabPC ≫
  /-|| OpWrite_1 -/
  /-|
  | .OpWrite => ≪ TRUE , Lab4 , LabPC ≫
  -/
  /-|| OpWrite_2 -/
  /-|
  | .OpWrite => ≪ LE (JOIN (LabPC) (Lab1)) (Lab2) , Lab4 , LabPC ≫
  -/
  /-|| OpWrite_3 -/
  /-|
  | .OpWrite => ≪ LE (JOIN (LabPC) (Lab1)) (Lab4) , Lab4 , LabPC ≫
  -/
  /-|| OpWrite_4 -/
  /-|
  | .OpWrite => ≪ LE (JOIN (LabPC) (Lab1)) (JOIN (Lab2) (Lab4)) , Lab4 , LabPC ≫
  -/
  /-|| OpWrite_5 -/
  /-|
  | .OpWrite => ≪ LE (Lab3) (Lab2) , Lab4 , LabPC ≫
  -/
  /-|| OpWrite_6 -/
  /-|
  | .OpWrite => ≪ LE (Lab3) (Lab4) , Lab4 , LabPC ≫
  -/
  /-|| OpWrite_7 -/
  /-|
  | .OpWrite => ≪ LE (Lab3) (JOIN (Lab2) (Lab4)) , Lab4 , LabPC ≫
  -/
  /-|| OpWrite_8 -/
  /-|
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (Lab2) , Lab4 , LabPC ≫
  -/
  /-|| OpWrite_9 -/
  /-|
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (Lab4) , Lab4 , LabPC ≫
  -/
  /-|| OpWrite_10 -/
  /-|
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (JOIN (Lab2) (Lab4)) , BOT , LabPC ≫
  -/
  /-|| OpWrite_11 -/
  /-|
  | .OpWrite => ≪ LE (JOIN (JOIN (LabPC) (Lab1)) (Lab3)) (JOIN (Lab2) (Lab4)) , Lab4 , BOT ≫
  -/
  /- |-/
  /-| OpAlloc -/
  | .OpAlloc => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  /-|| OpAlloc_1 -/
  /-|
  | .OpAlloc => ≪ TRUE , BOT , LabPC ≫
  -/
  /-|| OpAlloc_2 -/
  /-|
  | .OpAlloc => ≪ TRUE , Lab1 , LabPC ≫
  -/
  /-|| OpAlloc_3 -/
  /-|
  | .OpAlloc => ≪ TRUE , Lab2 , LabPC ≫
  -/
  /-|| OpAlloc_4 -/
  /-|
  | .OpAlloc => ≪ TRUE , JOIN (Lab1) (Lab2) , BOT ≫
  -/
  /- |-/
  /-| OpPSetOff -/
  | .OpPSetOff => ≪ TRUE , JOIN (Lab1) (Lab2) , LabPC ≫
  /-|| OpPSetOff_1 -/
  /-|
  | .OpPSetOff => ≪ TRUE , BOT , LabPC ≫
  -/
  /-|| OpPSetOff_2 -/
  /-|
  | .OpPSetOff => ≪ TRUE , Lab1 , LabPC ≫
  -/
  /-|| OpPSetOff_3 -/
  /-|
  | .OpPSetOff => ≪ TRUE , Lab2 , LabPC ≫
  -/
  /-|| OpPSetOff_4 -/
  /-|
  | .OpPSetOff => ≪ TRUE , JOIN (Lab1) (Lab2) , BOT ≫
  -/
  /- |-/
  /-| OpPGetOff -/
  | .OpPGetOff => ≪ TRUE , Lab1 , LabPC ≫
  /-|| OpPGetOff_1 -/
  /-|
  | .OpPGetOff => ≪ TRUE , BOT , LabPC ≫
  -/
  /-|| OpPGetOff_2 -/
  /-|
  | .OpPGetOff => ≪ TRUE , Lab1 , BOT ≫
  -/
  /- |-/
  /-| OpMSize -/
  | .OpMSize => ≪ TRUE , Lab2 , JOIN (LabPC) (Lab1) ≫
  /-|| OpMSize_1 -/
  /-|
  | .OpMSize => ≪ TRUE , BOT , JOIN (LabPC) (Lab1) ≫
  -/
  /-|| OpMSize_2 -/
  /-|
  | .OpMSize => ≪ TRUE , Lab2 , BOT ≫
  -/
  /-|| OpMSize_3 -/
  /-|
  | .OpMSize => ≪ TRUE , Lab2 , LabPC ≫
  -/
  /-|| OpMSize_4 -/
  /-|
  | .OpMSize => ≪ TRUE , Lab2 , Lab1 ≫
  -/
  /- |-/
  /-| OpMov -/
  | .OpMov => ≪ TRUE , Lab1 , LabPC ≫
  /-|| OpMov_1 -/
  /-|
  | .OpMov => ≪ TRUE , BOT , LabPC ≫
  -/
  /-|| OpMov_2 -/
  /-|
  | .OpMov => ≪ TRUE , Lab1 , BOT ≫
  -/
  /- |-/

end IFC
