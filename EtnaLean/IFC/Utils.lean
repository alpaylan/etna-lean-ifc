/-!
# ETNA IFC: the list helpers of `Src/Utils.v` the machine uses

`Z`-indexed list access and update (`nth_error_Z`, `update_list_Z`, both `none` on a negative
index, as Coq's), and `zreplicate` (`none` for a negative length). `Int.toNat` matches Coq's
`Z.to_nat`.
-/

namespace IFC

def nth_error_Z {A : Type} (l : List A) (n : Int) : Option A :=
  if n < 0 then none else l[n.toNat]?

def update_list {A : Type} : List A → Nat → A → Option (List A)
  | [], _, _ => none
  | _ :: xs', 0, y => some (y :: xs')
  | a :: xs', n' + 1, y =>
    match update_list xs' n' y with
    | none => none
    | some l => some (a :: l)

def update_list_Z {A : Type} (xs : List A) (i : Int) (y : A) : Option (List A) :=
  if i < 0 then none else update_list xs i.toNat y

def zreplicate {A : Type} (n : Int) (a : A) : Option (List A) :=
  if n < 0 then none else some (List.replicate n.toNat a)

end IFC
