import EtnaLean.IFC.Indist
import EtnaLean.IFC.Reachability
/-!
# ETNA IFC: variations and single-step noninterference

`Variation` from `etna-rocq-ifc/Src/TestingCommon.v` (an observer label and two states) and
`propSSNI_smart` from `Src/SSNI.v`, over a rule table `t`: for two indistinguishable well-formed
states,
- if the first state's PC is observable, a step of both gives indistinguishable well-formed states;
- if it is not, and the first state's step makes it observable, then if the second's step does
  too, the results are indistinguishable and well formed;
- if neither is observable, the first state's step is indistinguishable from it, and well formed.
It is `none` (a discard) when the precondition fails or a needed step is stuck.
-/

namespace IFC

inductive Variation (A : Type) where
  | Var : Label → A → A → Variation A
  deriving Repr, DecidableEq, Inhabited

open Variation

def is_low_SState (st : SState) (lab : Label) : Bool := isLow (pc_lab (st_pc st)) lab

def propSSNI_smart (t : table) (v : Variation SState) : Option Bool :=
  let ⟨lab, st1, st2⟩ := v
  if indist lab st1 st2 && well_formed st1 && well_formed st2 then
    match fstep t st1 with
    | some st1' =>
      if is_low_SState st1 lab then
        match fstep t st2 with
        | some st2' => some (indist lab st1' st2' && well_formed st1' && well_formed st2')
        | _ => none
      else -- st1 is high
        if is_low_SState st1' lab then
          match fstep t st2 with
          | some st2' =>
            if is_low_SState st2' lab then
              some (indist lab st1' st2' && well_formed st1' && well_formed st2')
            else some true
          | _ => none
        else
          some (indist lab st1 st1' && well_formed st1')
    | _ => none
  else none

end IFC
