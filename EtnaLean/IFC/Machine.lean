import EtnaLean.IFC.Instructions
import EtnaLean.IFC.Rules
import EtnaLean.IFC.Memory
/-!
# ETNA IFC: the machine

Port of `etna-rocq-ifc/Src/Machine.v`, except `default_table` (the correct rule table, with the
mutants), which is in `Impl.lean`: values, atoms, the machine state, the memory operations and the
executable semantics `fstep t`, a single step under the rule table `t` (`none`: the machine is
stuck or halted). Coq's declarative `step` relation is not ported (nothing executable uses it).
-/

namespace IFC
open Instr OpCode

/-! ## The rule table -/

/-- The number of input labels of each instruction's rule. -/
def labelCount (c : OpCode) : Nat :=
  match c with
  | OpLab => 0
  | OpMLab => 2
  | OpPcLab => 0
  | OpBCall => 2
  | OpBRet => 3
  | OpPutLab => 0
  | OpNop => 0
  | OpPut => 0
  | OpBinOp => 2
  | OpJump => 1
  | OpBNZ => 1
  | OpLoad => 3
  | OpStore => 3
  | OpWrite => 4
  | OpAlloc => 3
  | OpPSetOff => 2
  | OpPGetOff => 1
  | OpMSize => 2
  | OpMov => 1

def table := (op : OpCode) → AllowModify (labelCount op)

/-! ## Values, atoms and states -/

/-- Memory frame pointers (Coq's notation `mframe := block`). -/
abbrev mframe := block

inductive Pointer where
  | Ptr (fp : mframe) (i : Int)
  deriving Repr, DecidableEq, Inhabited

inductive Value where
  | Vint (n : Int)
  | Vptr (p : Pointer)
  | Vlab (l : Label)
  deriving Repr, DecidableEq, Inhabited

/-- A labelled value (Coq's `v @ l`). -/
inductive Atom where
  | Atm (v : Value) (l : Label)
  deriving Repr, DecidableEq, Inhabited

inductive Ptr_atom where
  | PAtm (i : Int) (l : Label)
  deriving Repr, DecidableEq, Inhabited

open Value Atom Ptr_atom Pointer

abbrev imem := List Instr

def instr_lookup (m : imem) (pc : Ptr_atom) : Option Instr :=
  let ⟨i, _⟩ := pc
  nth_error_Z m i

def pc_lab (pc : Ptr_atom) : Label :=
  let ⟨_, l⟩ := pc
  l

def atom_lab (a : Atom) : Label :=
  let ⟨_, l⟩ := a
  l

abbrev register := Atom
abbrev regSet := List register

/-- A stack frame: return address, saved registers, the register for the result, and the label
of the result. -/
inductive StackFrame where
  | SF : Ptr_atom → regSet → regId → Label → StackFrame
  deriving Repr, DecidableEq, Inhabited

inductive Stack where
  | ST : List StackFrame → Stack
  deriving Repr, DecidableEq, Inhabited

open StackFrame Stack

def unStack (s : Stack) : List StackFrame :=
  let ⟨xs⟩ := s
  xs

def val_eq (v1 v2 : Value) : Bool :=
  match v1, v2 with
  | Vint i1, Vint i2 => i1 == i2
  | Vlab l1, Vlab l2 => l1 == l2
  | Vptr (Ptr mf1 i1), Vptr (Ptr mf2 i2) => mf1 == mf2 && i1 == i2
  | _, _ => false

def val_eq_val (v1 v2 : Value) : Value :=
  Vint (if val_eq v1 v2 then 1 else 0)

def eval_binop (b : BinOpT) (v1 v2 : Value) : Option Value :=
  match b, v1, v2 with
  | .BAdd, Vint z1, Vint z2 => some (Vint (z1 + z2))
  | .BMult, Vint z1, Vint z2 => some (Vint (z1 * z2))
  | .BFlowsTo, Vlab l1, Vlab l2 => some (Vint (flows_to l1 l2))
  | .BJoin, Vlab l1, Vlab l2 => some (Vlab (join l1 l2))
  | .BEq, v1, v2 => some (val_eq_val v1 v2)
  | _, _, _ => none

abbrev memory := mem Atom
abbrev frame := memframe Atom

/-! ## Memory operations -/

def alloc (size : Int) (lab stamp : Label) (a : Atom) (m : memory) : Option (mframe × memory) :=
  match zreplicate size a with
  | some fr => some (Memory.alloc m stamp (.Fr lab fr))
  | none => none

def load (m : memory) (p : Pointer) : Option Atom :=
  let ⟨f, addr⟩ := p
  match Memory.get_memframe m f with
  | none => none
  | some (.Fr _ fr) => nth_error_Z fr addr

def store (m : memory) (p : Pointer) (a : Atom) : Option memory :=
  let ⟨f, addr⟩ := p
  match Memory.get_memframe m f with
  | none => none
  | some (.Fr lab data) =>
    match update_list_Z data addr a with
    | none => none
    | some data' => Memory.upd_memframe m f (.Fr lab data')

def msize (m : memory) (p : Pointer) : Option Nat :=
  let ⟨fp, _⟩ := p
  match Memory.get_memframe m fp with
  | some (.Fr _ data) => some data.length
  | _ => none

def mlab (m : memory) (p : Pointer) : Option Label :=
  let ⟨fp, _⟩ := p
  match Memory.get_memframe m fp with
  | some (.Fr l _) => some l
  | _ => none

/-! ## Machine states -/

inductive SState where
  | St : imem → memory → Stack → regSet → Ptr_atom → SState
  deriving Repr, DecidableEq, Inhabited

open SState

def st_imem (st : SState) : imem := let ⟨x, _, _, _, _⟩ := st; x
def st_mem (st : SState) : memory := let ⟨_, x, _, _, _⟩ := st; x
def st_stack (st : SState) : Stack := let ⟨_, _, x, _, _⟩ := st; x
def st_regs (st : SState) : regSet := let ⟨_, _, _, x, _⟩ := st; x
def st_pc (st : SState) : Ptr_atom := let ⟨_, _, _, _, x⟩ := st; x

def registerUpdate (rs : regSet) (r : regId) (a : Atom) : Option regSet :=
  update_list_Z rs r a

def registerContent (rs : regSet) (r : regId) : Option Atom :=
  nth_error_Z rs r

def run_tmr (t : table) (op : OpCode) (labs : Vector Label (labelCount op)) (pc : Label) :
    Option (Option Label × Label) :=
  let r := t op
  apply_rule r labs pc

/-! ## Executable semantics -/

def SState_instr_lookup (st : SState) : Option Instr :=
  instr_lookup (st_imem st) (st_pc st)

def fstep (t : table) (st : SState) : Option SState := do
  let instr ← SState_instr_lookup st
  let ⟨im, μ, σ, r, pc⟩ := st
  let ⟨j, LPC⟩ := pc
  match instr with
  | Lab r1 r2 =>
    match registerContent r r1 with
    | some (Atm _ K) =>
      match run_tmr t OpLab #v[] LPC with
      | some (some rl, rpcl) =>
        let r' ← registerUpdate r r2 (Atm (Vlab K) rl)
        some (St im μ σ r' (PAtm (j + 1) rpcl))
      | _ => none
    | none => none
  | PcLab r1 =>
    match run_tmr t OpPcLab #v[] LPC with
    | some (some rl, rpcl) =>
      let r' ← registerUpdate r r1 (Atm (Vlab (pc_lab pc)) rl)
      some (St im μ σ r' (PAtm (j + 1) rpcl))
    | _ => none
  | MLab r1 r2 =>
    match registerContent r r1 with
    | some (Atm (Vptr p) K) =>
      let C ← mlab μ p
      match run_tmr t OpMLab #v[K, C] LPC with
      | some (some rl, rpcl) =>
        let r' ← registerUpdate r r2 (Atm (Vlab C) rl)
        some (St im μ σ r' (PAtm (j + 1) rpcl))
      | _ => none
    | _ => none
  | PutLab l r1 =>
    match run_tmr t OpPutLab #v[] LPC with
    | some (some rl, rpcl) =>
      let r' ← registerUpdate r r1 (Atm (Vlab l) rl)
      some (St im μ σ r' (PAtm (j + 1) rpcl))
    | _ => none
  | BCall r1 r2 r3 =>
    match registerContent r r1, registerContent r r2 with
    | some (Atm (Vint addr) Ll), some (Atm (Vlab B) K) =>
      match run_tmr t OpBCall #v[Ll, K] LPC with
      | some (some rl, rpcl) =>
        some (St im μ (.ST (SF (PAtm (j + 1) rl) r r3 B :: unStack σ)) r (PAtm addr rpcl))
      | _ => none
    | _, _ => none
  | BRet =>
    match σ with
    | .ST (SF (PAtm jp' LPC') savedRegs r1 B :: σ') =>
      let r1Cont ← registerContent r r1
      let ⟨a, R⟩ := r1Cont
      match run_tmr t OpBRet #v[R, B, LPC'] LPC with
      | some (some rl, rpcl) =>
        let r' ← registerUpdate savedRegs r1 (Atm a rl)
        some (St im μ (.ST σ') r' (PAtm jp' rpcl))
      | _ => none
    | _ => none
  | Alloc r1 r2 r3 =>
    match registerContent r r1, registerContent r r2 with
    | some (Atm (Vint i) K), some (Atm (Vlab Ll) K') =>
      match run_tmr t OpAlloc #v[K, K', Ll] LPC with
      | some (some rl, rpcl) =>
        -- the stamp is instrumentation; it does not go through the rule table
        let stmp := join K (join K' LPC)
        match alloc i Ll stmp (Atm (Vint 0) bot) μ with
        | some (dfp, μ') =>
          let r' ← registerUpdate r r3 (Atm (Vptr (Ptr dfp 0)) rl)
          some (St im μ' σ r' (PAtm (j + 1) rpcl))
        | _ => none
      | _ => none
    | _, _ => none
  | Load r1 r2 =>
    match registerContent r r1 with
    | some (Atm (Vptr p) K) =>
      let a ← load μ p
      let ⟨v, Ll⟩ := a
      let C ← mlab μ p
      match run_tmr t OpLoad #v[K, C, Ll] LPC with
      | some (some rl, rpcl) =>
        let r' ← registerUpdate r r2 (Atm v rl)
        some (St im μ σ r' (PAtm (j + 1) rpcl))
      | _ => none
    | _ => none
  | Store r1 r2 =>
    match registerContent r r1, registerContent r r2 with
    | some (Atm (Vptr p) lp), some (Atm v lv) =>
      let lf ← mlab μ p
      match run_tmr t OpStore #v[lp, lf, lv] LPC with
      | some (some rl, rpcl) =>
        let μ' ← store μ p (Atm v rl)
        some (St im μ' σ r (PAtm (j + 1) rpcl))
      | _ => none
    | _, _ => none
  | Write r1 r2 =>
    match registerContent r r1, registerContent r r2 with
    | some (Atm (Vptr p) lp), some (Atm v lv) =>
      let a ← load μ p
      let ⟨_, lv'⟩ := a
      let lf ← mlab μ p
      match run_tmr t OpWrite #v[lp, lf, lv, lv'] LPC with
      | some (some rl, rpcl) =>
        let μ' ← store μ p (Atm v rl)
        some (St im μ' σ r (PAtm (j + 1) rpcl))
      | _ => none
    | _, _ => none
  | Jump r1 =>
    match registerContent r r1 with
    | some (Atm (Vint addr) Ll) =>
      match run_tmr t OpJump #v[Ll] LPC with
      | some (none, rpcl) => some (St im μ σ r (PAtm addr rpcl))
      | _ => none
    | _ => none
  | BNZ n r1 =>
    match registerContent r r1 with
    | some (Atm (Vint m) K) =>
      match run_tmr t OpBNZ #v[K] LPC with
      | some (none, rpcl) =>
        let new_pc := if m == 0 then j + 1 else j + n
        some (St im μ σ r (PAtm new_pc rpcl))
      | _ => none
    | _ => none
  | PSetOff r1 r2 r3 =>
    match registerContent r r1, registerContent r r2 with
    | some (Atm (Vptr (Ptr fp' _)) K1), some (Atm (Vint n) K2) =>
      match run_tmr t OpPSetOff #v[K1, K2] LPC with
      | some (some rl, rpcl) =>
        let r' ← registerUpdate r r3 (Atm (Vptr (Ptr fp' n)) rl)
        some (St im μ σ r' (PAtm (j + 1) rpcl))
      | _ => none
    | _, _ => none
  | Put x r1 =>
    match run_tmr t OpPut #v[] LPC with
    | some (some rl, rpcl) =>
      let r' ← registerUpdate r r1 (Atm (Vint x) rl)
      some (St im μ σ r' (PAtm (j + 1) rpcl))
    | _ => none
  | BinOp o r1 r2 r3 =>
    match registerContent r r1, registerContent r r2 with
    | some (Atm v1 L1), some (Atm v2 L2) =>
      match run_tmr t OpBinOp #v[L1, L2] LPC with
      | some (some rl, rpcl) =>
        let v ← eval_binop o v1 v2
        let r' ← registerUpdate r r3 (Atm v rl)
        some (St im μ σ r' (PAtm (j + 1) rpcl))
      | _ => none
    | _, _ => none
  | Nop =>
    match run_tmr t OpNop #v[] LPC with
    | some (none, rpcl) => some (St im μ σ r (PAtm (j + 1) rpcl))
    | _ => none
  | MSize r1 r2 =>
    match registerContent r r1 with
    | some (Atm (Vptr p) K) =>
      let C ← mlab μ p
      match run_tmr t OpMSize #v[K, C] LPC with
      | some (some rl, rpcl) =>
        let n ← msize μ p
        let r' ← registerUpdate r r2 (Atm (Vint n) rl)
        some (St im μ σ r' (PAtm (j + 1) rpcl))
      | _ => none
    | _ => none
  | PGetOff r1 r2 =>
    match registerContent r r1 with
    | some (Atm (Vptr (Ptr _ j')) K) =>
      match run_tmr t OpPGetOff #v[K] LPC with
      | some (some rl, rpcl) =>
        let r' ← registerUpdate r r2 (Atm (Vint j') rl)
        some (St im μ σ r' (PAtm (j + 1) rpcl))
      | _ => none
    | _ => none
  | Mov r1 r2 =>
    match registerContent r r1 with
    | some (Atm v K) =>
      match run_tmr t OpMov #v[K] LPC with
      | some (some rl, rpcl) =>
        let r' ← registerUpdate r r2 (Atm v rl)
        some (St im μ σ r' (PAtm (j + 1) rpcl))
      | _ => none
    | none => none
  | Halt => none

end IFC
