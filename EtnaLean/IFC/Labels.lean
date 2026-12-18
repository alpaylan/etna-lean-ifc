/-!
# ETNA IFC: the security labels

Port of `etna-rocq-ifc/Src/Labels.v`: the four-point diamond lattice `L ⊑ M1, M2 ⊑ H` (`M1` and
`M2` incomparable), with `join`, `meet` and the order `flows`.
-/

namespace IFC

inductive Label where
  | L
  | M1
  | M2
  | H
  deriving Repr, DecidableEq, Inhabited

open Label

def bot : Label := L

def join (l1 l2 : Label) : Label :=
  match l1, l2 with
  | _, H => H
  | H, _ => H
  | L, _ => l2
  | _, L => l1
  | M1, M2 => H
  | M2, M1 => H
  | _, _ => l1

def flows (l1 l2 : Label) : Bool :=
  match l1, l2 with
  | L, L => true
  | L, M1 => true
  | L, M2 => true
  | L, H => true
  | M1, M1 => true
  | M1, H => true
  | M2, M2 => true
  | M2, H => true
  | H, H => true
  | _, _ => false

def meet (l1 l2 : Label) : Label :=
  match l1, l2 with
  | _, L => L
  | L, _ => L
  | H, _ => l2
  | _, H => l1
  | M1, M2 => L
  | M2, M1 => L
  | _, _ => l1

/-- `1` if `l1` flows to `l2`, else `0` (the result of the `BFlowsTo` binary operation). -/
def flows_to (l1 l2 : Label) : Int :=
  if flows l1 l2 then 1 else 0

def top : Label := H

def all_labels : List Label := [L, M1, M2, H]

def allThingsBelow (l : Label) : List Label :=
  all_labels.filter fun l' => flows l' l

/-- Coq's `isLow l obs` (a notation for `flows l obs`). -/
abbrev isLow (l obs : Label) : Bool := flows l obs

/-- Coq's `isHigh l obs`. -/
abbrev isHigh (l obs : Label) : Bool := !isLow l obs

end IFC
