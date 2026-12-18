import EtnaLean.IFC.Labels
/-!
# ETNA IFC: the machine instructions

Port of `etna-rocq-ifc/Src/Instructions.v`. Registers are `Int`s (Coq's `regId := Z`). Coq's
`Instr` is parameterised by the label type; the workload only uses it at `Label`.
-/

namespace IFC

abbrev regId := Int

inductive BinOpT where
  | BAdd
  | BMult
  | BJoin
  | BFlowsTo
  | BEq
  deriving Repr, DecidableEq, Inhabited

inductive Instr where
  -- basic instructions
  | Put (n : Int) : regId → Instr
  | Mov : regId → regId → Instr
  | Load : regId → regId → Instr
  | Store : regId → regId → Instr
  | Write : regId → regId → Instr
  | BinOp (o : BinOpT) : regId → regId → regId → Instr
  | Nop : Instr
  | Halt : Instr
  | Jump : regId → Instr
  | BNZ (n : Int) : regId → Instr
  | BCall : regId → regId → regId → Instr
  | BRet : Instr
  -- public first-class labels
  | Lab : regId → regId → Instr
  | PcLab : regId → Instr
  | PutLab : Label → regId → Instr
  -- dynamic memory allocation
  | Alloc : regId → regId → regId → Instr
  | PGetOff : regId → regId → Instr
  | PSetOff : regId → regId → regId → Instr
  | MSize : regId → regId → Instr
  | MLab : regId → regId → Instr
  deriving Repr, DecidableEq, Inhabited

/-- The rule-table entries (`Halt` has none). -/
inductive OpCode where
  | OpPut
  | OpMov
  | OpLoad
  | OpStore
  | OpWrite
  | OpBinOp
  | OpNop
  | OpJump
  | OpBNZ
  | OpBCall
  | OpBRet
  | OpLab
  | OpPcLab
  | OpPutLab
  | OpAlloc
  | OpPGetOff
  | OpPSetOff
  | OpMSize
  | OpMLab
  deriving Repr, DecidableEq, Inhabited

end IFC
