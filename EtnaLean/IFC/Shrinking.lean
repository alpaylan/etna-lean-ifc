import Plausible
import EtnaLean.IFC.SSNI
/-!
# ETNA IFC: shrinking variations

Port of `etna-rocq-ifc/Src/Shrinking.v`'s `shrinkVSState`, the variation shrinker: it shrinks the
register contents of the two states pairwise (`shrinkVRegs`; observable atoms to equal smaller
atoms, others independently, and their labels), and the stack shrinker (`shrinkSStateStack`) is
Rocq's, which returns nothing. Coq's `Z` shrinker is QuickChick's `shrinkZAux`. The Rocq runners
use `forAll`, not `forAllShrink`, so this shrinker only serves `--shrink` here.
-/

namespace IFC
open Label Value Atom Pointer SState Variation

def shrinkLabel (l : Label) : List Label :=
  match l with
  | L => []
  | M1 | M2 => [L]
  | H => [L, M1, M2]

/-- QuickChick's `shrinkZAux` (`Z.div2` rounds down, as `Int` division by `2`). -/
def shrinkZ (x : Int) : List Int :=
  if x = 0 then []
  else if 0 < x then ((x - 1) :: (x / 2) :: shrinkZ (x / 2)).reverse
  else ((x + 1) :: (x / 2 + 1) :: shrinkZ (x / 2 + 1)).reverse
termination_by x.natAbs
decreasing_by all_goals omega

def shrinkPointer (p : Pointer) : List Pointer :=
  let ⟨mf, i⟩ := p
  (shrinkZ i).map (Ptr mf)

def shrinkValue (v : Value) : List Value :=
  match v with
  | Vint i => (shrinkZ i).map Vint
  | Vptr p => Vint 0 :: (shrinkPointer p).map Vptr
  | Vlab l => Vint 0 :: (shrinkLabel l).map Vlab

/-- Rocq's `shrVVal`: shrink an observable value to equal smaller values on both sides. -/
def shrinkV_value (vv : Variation Value) : List (Variation Value) :=
  match vv with
  | Var lab (Vint i) (Vint _) => (shrinkZ i).map fun i => Var lab (Vint i) (Vint i)
  | Var lab (Vptr p) (Vptr _) => (shrinkPointer p).map fun p => Var lab (Vptr p) (Vptr p)
  | Var lab (Vlab l) (Vlab _) => (shrinkLabel l).map fun l => Var lab (Vlab l) (Vlab l)
  | _ => []

def shrinkVLabeled {A B : Type} (c : B → Label → A) (b b' : B) (l lab : Label) :
    List (Variation A) :=
  (shrinkLabel l).flatMap fun ls =>
    if flows ls lab then [Var lab (c b ls) (c b ls), Var lab (c b' ls) (c b' ls)]
    else [Var lab (c b ls) (c b' ls)]

/-- Rocq's `shrVAtom`. -/
def shrinkV_atom (va : Variation Atom) : List (Variation Atom) :=
  match va with
  | Var lab (Atm v l) (Atm v' l') =>
  if flows l lab then
    (shrinkV_value (Var lab v v')).map fun x =>
      let ⟨_, v1, v2⟩ := x
      Var lab (Atm v1 l) (Atm v2 l')
  else
    let a1s := (shrinkValue v).map fun v1 => Atm v1 l
    let a2s := (shrinkValue v').map fun v2 => Atm v2 l
    a1s.map (fun a => Var lab a (Atm v' l')) ++
    a2s.map (fun a' => Var lab (Atm v l) a') ++
    (a1s.map fun a => a2s.map fun a' => Var lab a a').flatten ++
    shrinkVLabeled Atm v v' l lab

/-- Rocq's `shrVStack`: no stack shrinking. -/
def shrinkV_stack (_vs : Variation Stack) : List (Variation Stack) := []

def liftStackSState (st1 st2 : SState) : List (Variation Stack) → List (Variation SState)
  | [] => []
  | Var lab s1' s2' :: t =>
    let ⟨im1, m1, _, regs1, pc1⟩ := st1
    let ⟨im2, m2, _, regs2, pc2⟩ := st2
    Var lab (St im1 m1 s1' regs1 pc1) (St im2 m2 s2' regs2 pc2) :: liftStackSState st1 st2 t

def shrinkSStateStack (v : Variation SState) : List (Variation SState) :=
  let ⟨lab, st1, st2⟩ := v
  liftStackSState st1 st2 (shrinkV_stack (Var lab (st_stack st1) (st_stack st2)))

def shrinkSState (x : Variation SState) : List (Variation SState) :=
  shrinkSStateStack x

def shrinkVRegContents (l : Label) : (prev prev' rest rest' : regSet) → List (Variation regSet)
  | prev, prev', h1 :: t1, h2 :: t2 =>
    let shrunk := shrinkV_atom (Var l h1 h2)
    (shrunk.map fun v' =>
      let ⟨_, h1', h2'⟩ := v'
      Var l (prev.reverseAux (h1' :: t1)) (prev'.reverseAux (h2' :: t2))) ++
    shrinkVRegContents l (h1 :: prev) (h2 :: prev') t1 t2
  | _, _, _, _ => []

def liftRegsSState (st1 st2 : SState) : List (Variation regSet) → List (Variation SState)
  | [] => []
  | Var lab regs1' regs2' :: t =>
    let ⟨im1, m1, s1, _, pc1⟩ := st1
    let ⟨im2, m2, s2, _, pc2⟩ := st2
    Var lab (St im1 m1 s1 regs1' pc1) (St im2 m2 s2 regs2' pc2) :: liftRegsSState st1 st2 t

def shrinkVRegs (v : Variation SState) : List (Variation SState) :=
  let ⟨l, st, st'⟩ := v
  liftRegsSState st st' (shrinkVRegContents l [] [] (st_regs st) (st_regs st'))

def shrinkVSState (x : Variation SState) : List (Variation SState) :=
  shrinkSState x ++ shrinkVRegs x

instance : Plausible.Shrinkable (Variation SState) := ⟨shrinkVSState⟩

end IFC
