import Basalt.IO
import EtnaLean.Runner
import EtnaLean.IFC.Spec
import BasaltIFC.Props
/-!
# `etna_basalt`: the workload's runner, with Basalt strategies

    lake exe etna_basalt IFC active <property|all> <strategy> [--seed N] [--attempts N]
                         [--shrink] [--shrink-steps N]

As etna-lean-systemf's `etna_basalt`: the same JSON line per (property, strategy) run as
etna-lean-lib's `Etna.runMain`. A run is a Basalt property at the `IO` interpretation
(SplitMix), with `ioGen` reseeded with `SplitMix.ofSeed seed` before each property, for at most
`attempts` attempts (discards included) or until the first failure, as `Etna.run` does. `size` is
the strategy's `Strategy.size` (there is no `--size`); `gen_errors` is always 0 (a Basalt `IO` draw
cannot fail).

With `--shrink`, the failing input is drawn again from the generator state saved before the
failing attempt (the property draws nothing else) and shrunk as the root runner shrinks it:
etna-lean-lib's `Etna.forAll` / `Etna.shrink` with the workload's `Shrinkable (Variation SState)`
(`IFC.Shrinking`: `shrinkVariation`), at most `--shrink-steps` steps (default 10000); `shrunk` is a
failing input by construction.
-/

open Basalt.PBT

namespace BasaltIFC

structure RunResult where
  tests : Nat
  discards : Nat
  /-- The failure's message, and the generator state before the failing attempt. -/
  failure : Option (String × SplitMix)
  nanos : Nat

def run (t : Property) (seed attempts : Nat) : IO RunResult := do
  let t0 ← IO.monoNanosNow
  ioGen.set (SplitMix.ofSeed seed.toUInt64)
  let step := runProp (t IO)
  let mut tests := 0
  let mut discards := 0
  for _ in [0:attempts] do
    let st ← ioGen.get
    match ← step with
    | .ok () => tests := tests + 1
    | .error .discard => discards := discards + 1
    | .error (.fail cex) =>
      let t1 ← IO.monoNanosNow
      return ⟨tests + 1, discards, some (cex, st), t1 - t0⟩
  let t1 ← IO.monoNanosNow
  return ⟨tests, discards, none, t1 - t0⟩

/-- The failing input of `f`, drawn again from `gen` at state `st`, shrunk by etna-lean-lib's
greedy shrinker; `none` if the input drawn again does not fail. -/
def shrinkFailure (gen : VariationGen) (f : IFC.Variation IFC.SState → Option Bool) (st : SplitMix)
    (steps : Nat) : IO (Option (List String)) := do
  ioGen.set st
  let v ← gen IO
  let test : Etna.Test := Etna.forAll (pure v) fun v => Etna.check (f v)
  match ReaderT.run (StateT.run test ⟨mkStdGen 0⟩) ⟨0⟩ with
  | .ok (o, _) =>
    if o.result == some false then return some ((Etna.shrink o steps).inputs ()) else return none
  | .error _ => return none

def runMain (args : List String) : IO UInt32 := do
  match args with
  | w :: v :: p :: s :: rest =>
    if w != "IFC" then IO.eprintln s!"unknown workload {w}"; return 2
    if v != "active" then IO.eprintln s!"unknown variant {v}"; return 2
    let some st := strategies.find? (·.name == s) | IO.eprintln s!"unknown strategy {s}"; return 2
    let ps := props IFC.Spec.props
    let sel := if p == "all" then ps else ps.filter (·.1 == p)
    if sel.isEmpty then IO.eprintln s!"unknown property {p}"; return 2
    let seed := Etna.flag rest "--seed" 0
    let attempts := Etna.flag rest "--attempts" 200000
    let doShrink := rest.contains "--shrink"
    let steps := Etna.flag rest "--shrink-steps" 10000
    for (name, f) in sel do
      let r ← run (property st.gen f) seed attempts
      let status :=
        if r.failure.isSome then "FoundBug" else if r.tests == 0 && r.discards > 0 then "GaveUp" else "Passed"
      let shrunk ← match r.failure, doShrink with
        | some (_, gst), true =>
          match ← shrinkFailure st.gen f gst steps with
          | some xs => pure s!", \"shrunk\": [{", ".intercalate (xs.map Etna.jsonStr)}]"
          | none => IO.eprintln "the failing input drawn again does not fail"; return 1
        | _, _ => pure ""
      let cex := match r.failure with
        | some (c, _) => c
        | none => "null"
      let secs := (Float.ofNat r.nanos) / 1e9
      IO.println s!"\{\"variant\": {Etna.jsonStr v}, \"property\": {Etna.jsonStr name}, \"strategy\": {Etna.jsonStr s}, \"seed\": {seed}, \"size\": {st.size}, \"attempts\": {attempts}, \"tests\": {r.tests}, \"discards\": {r.discards}, \"gen_errors\": 0, \"status\": {Etna.jsonStr status}, \"foundbug\": {r.failure.isSome}, \"time_s\": {secs}, \"counterexample\": {cex}{shrunk}}"
    return 0
  | _ =>
    IO.eprintln "usage: etna_basalt IFC active <property|all> <strategy> [--seed N] [--attempts N] [--shrink] [--shrink-steps N]"
    return 2

end BasaltIFC

def main (args : List String) : IO UInt32 := BasaltIFC.runMain args
