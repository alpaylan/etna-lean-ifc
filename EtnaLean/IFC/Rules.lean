import EtnaLean.IFC.Labels
/-!
# ETNA IFC: the rule language

Port of `etna-rocq-ifc/Src/Rules.v`. A rule (`AllowModify n`, for an instruction with `n` input
labels) is a side condition (`allow`), the label of the result value (`labRes`, `none` for an
instruction without a result) and the label of the new PC (`labResPC`), all over the input labels
`Lab1` ... `Lab4` and the PC label `LabPC`. `apply_rule` evaluates a rule.

The notations are Rocq's: `≪ c , e , pc ≫` (with a result label) and `≪ c , __ , pc ≫` (without),
`TRUE`, `LE`, `AND`, `OR`, `BOT`, `JOIN`, `Lab1` ... `Lab4`, `LabPC` (scoped in `IFC.Rules`). The
bound proofs of `Lab1` ... `Lab4` are found by `decide` (Rocq: `nlem`).
-/

namespace IFC

/-- Label variables: an input label (which must exist, `k ≤ n`) or the PC label. -/
inductive LAB (n : Nat) where
  | lab1 : 1 ≤ n → LAB n
  | lab2 : 2 ≤ n → LAB n
  | lab3 : 3 ≤ n → LAB n
  | lab4 : 4 ≤ n → LAB n
  | labpc : LAB n

inductive rule_expr (n : Nat) where
  | L_Bot : rule_expr n
  | L_Var : LAB n → rule_expr n
  | L_Join : rule_expr n → rule_expr n → rule_expr n

/-- Side conditions of rules (the "allow" part). -/
inductive rule_scond (n : Nat) where
  | A_True : rule_scond n
  | A_LE : rule_expr n → rule_expr n → rule_scond n
  | A_And : rule_scond n → rule_scond n → rule_scond n
  | A_Or : rule_scond n → rule_scond n → rule_scond n

structure AllowModify (n : Nat) where
  almod ::
  allow : rule_scond n
  /-- The label of the result value. -/
  labRes : Option (rule_expr n)
  /-- The label of the result PC. -/
  labResPC : rule_expr n

def mk_eval_var {n : Nat} (vs : Vector Label n) (pc : Label) : LAB n → Label
  | .lab1 p => vs[0]'(by omega)
  | .lab2 p => vs[1]'(by omega)
  | .lab3 p => vs[2]'(by omega)
  | .lab4 p => vs[3]'(by omega)
  | .labpc => pc

def eval_expr {n : Nat} (eval_var : LAB n → Label) : rule_expr n → Label
  | .L_Bot => bot
  | .L_Var labv => eval_var labv
  | .L_Join e1 e2 => join (eval_expr eval_var e1) (eval_expr eval_var e2)

def eval_cond {n : Nat} (eval_var : LAB n → Label) : rule_scond n → Bool
  | .A_True => true
  | .A_And c1 c2 => eval_cond eval_var c1 && eval_cond eval_var c2
  | .A_Or c1 c2 => eval_cond eval_var c1 || eval_cond eval_var c2
  | .A_LE e1 e2 => flows (eval_expr eval_var e1) (eval_expr eval_var e2)

/-- Apply a rule to the input labels and the PC label: the (optional) result label and the result
PC label, or `none` when the side condition fails. -/
def apply_rule {n : Nat} (r : AllowModify n) (vlabs : Vector Label n) (pclab : Label) :
    Option (Option Label × Label) :=
  let eval_var := mk_eval_var vlabs pclab
  match eval_cond eval_var r.allow with
  | false => none
  | true =>
    let rpc := eval_expr eval_var r.labResPC
    let rres :=
      match r.labRes with
      | some lres => some (eval_expr eval_var lres)
      | none => none
    some (rres, rpc)

namespace Rules

/-! Rocq's cosmetic notations for writing rules. -/

scoped notation "≪ " c " , " e " , " lpc " ≫" => AllowModify.almod c (some e) lpc
scoped notation "≪ " c " , " "__" " , " lpc " ≫" => AllowModify.almod c none lpc

abbrev LabPC {n : Nat} : rule_expr n := .L_Var .labpc
abbrev Lab1 {n : Nat} (h : 1 ≤ n := by decide) : rule_expr n := .L_Var (.lab1 h)
abbrev Lab2 {n : Nat} (h : 2 ≤ n := by decide) : rule_expr n := .L_Var (.lab2 h)
abbrev Lab3 {n : Nat} (h : 3 ≤ n := by decide) : rule_expr n := .L_Var (.lab3 h)
abbrev Lab4 {n : Nat} (h : 4 ≤ n := by decide) : rule_expr n := .L_Var (.lab4 h)
abbrev BOT {n : Nat} : rule_expr n := .L_Bot
abbrev JOIN {n : Nat} : rule_expr n → rule_expr n → rule_expr n := .L_Join
abbrev TRUE {n : Nat} : rule_scond n := .A_True
abbrev AND {n : Nat} : rule_scond n → rule_scond n → rule_scond n := .A_And
abbrev OR {n : Nat} : rule_scond n → rule_scond n → rule_scond n := .A_Or
abbrev LE {n : Nat} : rule_expr n → rule_expr n → rule_scond n := .A_LE

end Rules

end IFC
