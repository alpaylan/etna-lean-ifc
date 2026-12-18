# etna-lean-ifc

Information-flow control (IFC) abstract machine property-based testing workload for
[Etna](https://github.com/alpaylan/etna-cli) (Lean 4, [Plausible](https://github.com/leanprover-community/plausible)).

A native Lean 4 port (no extraction) of ETNA's IFC workload, QuickChick's IFC machine from
"Testing Noninterference, Quickly" (Hriţcu et al.): github.com/jwshii/etna, `workloads/Coq/IFC`,
via [etna-rocq-ifc](https://github.com/alpaylan/etna-rocq-ifc) at `498b0d1` (line-by-line port
of `Src/{Labels,Instructions,Utils,Rules,Memory,Machine,Indist,Reachability,TestingCommon,SSNI,Shrinking}.v`
and `Strategies/{BespokeGenerator,TypeBasedGenerator}.v`, the parts the property and the
generators use). The shared runner, test loop and property combinators come from
[etna-lean-lib](https://github.com/alpaylan/etna-lean-lib).
Part of [ephyra](https://github.com/datadog-labs/ephyra) (bug quantification).

## Usage

```
etna experiment create my-exp
etna workload add https://github.com/alpaylan/etna-lean-ifc
```

This needs etna-cli 0.2.1 or later.

By hand (Lean `v4.36.0` via elan):

```
lake build
lake exe etna list
lake exe etna IFC active <property|all> <strategy> [--seed N] [--size N] [--attempts N]
               [--shrink] [--shrink-steps N]
```

The runner prints one JSON line per (property, strategy) run: `variant`, `property`,
`strategy`, `seed`, `size`, `attempts`, `tests`, `discards`, `gen_errors`, `status` (etna-cli's
`FoundBug`, `GaveUp` or `Passed`), `foundbug`, `time_s`, `counterexample` (the input's `repr`, or
`null`), and with `--shrink` also `shrunk`: the counterexample greedily shrunk (only candidates that
still fail are kept, so it is a failing input). Runs are deterministic per seed, and `--shrink` does
not change the run itself.

Shrinking: `Shrinking.lean` ports Rocq's variation shrinker `shrinkVSState` (`Src/Shrinking.v`):
it shrinks the register contents of the two states pairwise (an observable atom to an equal
smaller atom in both states, a non-observable one independently, and the labels), and, as in Rocq,
nothing else (Rocq's stack shrinker returns no candidates). The shrunk witnesses are therefore
still whole machine states, 2.5-4.5 KB (the unshrunk counterexamples up to 4.7 KB). The Rocq
runners use `forAll`, not `forAllShrink`, so there this shrinker is unused.

### Mutants

Mutants are [marauders](https://github.com/alpaylan/marauders) variations in
`EtnaLean/IFC/Impl.lean` (Lean syntax: `/-| name -/` starts a variation and is followed by the
correct code, `/-|| m -/` introduces variant `m` whose code sits in a `/-|` ... `-/` comment, and
`/- |-/` ends the variation). The workload has a single runner variant, **`active`**: whatever code
is currently active in `Impl.lean`. The correct code is active in the checked-in file.

```
marauders list                        # 19 variations (one per opcode), 70 mutants
marauders set OpJump_1                # activate a mutant in place
lake build && lake exe etna IFC active all bespoke
marauders reset                       # back to the correct code
```

etna-cli does the same: it runs marauders `reset_all` + `set_variant` for the task's mutation,
then the build steps (`lake build`), then the `solve` step
(`lake exe etna IFC active ${property} ${strategy} --seed ${seed}`, run in `${workload_path}`).

`Impl.lean` holds only the rule table `default_table` (Rocq's `Machine.v` table, the only code the
Rocq mutants change). Each of the 70 mutants is a Rocq `(*!! name *)` table entry under the same
name (`OpLab_1` ... `OpMov_2`, in the Rocq order): it replaces the rule of one opcode by one
whose side condition (`allow`) has fewer labels or is `TRUE`, or whose result label or new PC
label has fewer labels. The machine (`fstep`), indistinguishability, well-formedness and the
generators are shared by every variant.

## Contents

```
EtnaLean/IFC/Labels.lean        the four-point lattice L ⊑ M1, M2 ⊑ H (Labels.v)
EtnaLean/IFC/Instructions.lean  opcodes and instructions (Instructions.v)
EtnaLean/IFC/Utils.lean         the Z-indexed list helpers the machine uses (Utils.v)
EtnaLean/IFC/Rules.lean         the rule language: side conditions, label expressions, apply_rule (Rules.v)
EtnaLean/IFC/Memory.lean        the memory: frames by stamp, FMapWeakList as an association list (Memory.v)
EtnaLean/IFC/Machine.lean       values, atoms, states, memory operations, fstep (Machine.v minus the table)
EtnaLean/IFC/Impl.lean          default_table, with the 70 mutants
EtnaLean/IFC/Indist.lean        indistinguishability (Indist.v)
EtnaLean/IFC/Reachability.lean  well-formedness (Reachability.v)
EtnaLean/IFC/SSNI.lean          Variation (TestingCommon.v) and propSSNI_smart (SSNI.v)
EtnaLean/IFC/Shrinking.lean     the variation shrinker (Shrinking.v)
EtnaLean/IFC/Props.lean         the properties' record
EtnaLean/IFC/Spec.lean          SSNI_smart (over the active Impl)
EtnaLean/IFC/Strategies.lean    bespoke and typeBased generators, the property test
EtnaLean/IFC/Registry.lean      the workload value for the runner (variant `active`)
Main.lean                       the runner (`Etna.runMain [IFC.workload]`)
EtnaLean/IFC/Lib/               correctness proofs (lean_lib IFCProofs, below)
etna.toml, steps.json, marauder.toml   Etna metadata
results/ifc-seed0.jsonl         the seed-0 campaign (below)
```

- **Property**: `SSNI_smart`, Rocq's `propSSNI_smart default_table` (single-step
  noninterference), with the same `Option Bool` result: `none` (a discard) unless both states are
  indistinguishable at the variation's observer label and well formed, and also when a step it
  needs is stuck. If the first state's PC is observable, a step of both must give
  indistinguishable well-formed states; if it is not and its step makes the PC observable, then if
  the second state's step does too, the results must be indistinguishable and well formed (`true`
  otherwise); if the step stays unobservable, the result must be indistinguishable from the first
  state and well formed. The name is the Rocq runner's test name `test_propSSNI_smart` without the
  `test_prop` prefix, as the other Lean ports name `test_prop_SinglePreserve` `SinglePreserve`.
- **Strategies**:
  - `bespoke`: `BespokeGenerator.v`'s `gen_variation_SState` (QuickChick's IFC "smart"
    generator): two memory frames of size 2, ten registers, a stack of at most one frame, an
    instruction memory of two copies of one instruction chosen by the register contents
    (`ainstrSSNI`), a random observer label, and a variation of the state (`gen_vary_SState`)
    that keeps what the observer can see. QuickChick's combinators (`elems_`, `freq_`,
    `vectorOf`, `choose` over `Z`) are ported as written.
  - `typeBased`: `TypeBasedGenerator.v`'s derived generator (`Derive Arbitrary` for every type,
    here Plausible's `deriving Arbitrary`, and `Memory.v`'s map generator): the two states of a
    variation are drawn independently, so they are almost never indistinguishable, and almost
    every input is discarded (0 tests in 10^6 attempts on the correct code at seed 0; the Rocq
    generator also gives up, see below).

  The generators call the memory operations and the lattice but not the rule table, the only
  mutated code, so the inputs do not depend on the active mutant.

  Not ported: Rocq's `TypeBasedFuzzer` and `VariationalFuzzer` are FuzzChick (coverage-guided
  fuzzing, `Derive Fuzzy` mutators over AFL-instrumented OCaml); this workload has generator
  strategies only.

  One difference from Rocq in every strategy: QuickChick's `quickCheck` cycles the generator size
  through `0 .. 7`, while the Lean runner uses one size (`--size`, default 10). Only `arbitrary` at
  `Z` reads the size in `bespoke` (`choose (-size, size)`: register contents, `Put` constants and
  varied integers), so at size 10 more `Alloc` sizes are negative and more inputs are discarded:
  31.4% of 10^5 bespoke variations at seed 0 (Rocq: 29.6%); with the size cycling `0 .. 7` the
  Lean generator gives 29.6% too (below).
- **Mutations** (70): `OpLab_1`, `OpMLab_1-2`, `OpPcLab_1`, `OpBCall_1-6`, `OpBRet_1-11`,
  `OpPutLab_1`, `OpNop_1`, `OpPut_1`, `OpBinOp_1-4`, `OpJump_1-3`, `OpBNZ_1-3`, `OpLoad_1-4`,
  `OpStore_1-5`, `OpWrite_1-11`, `OpAlloc_1-4`, `OpPSetOff_1-4`, `OpPGetOff_1-2`, `OpMSize_1-4`,
  `OpMov_1-2` (Rocq's names).

Two Rocq definitions are not ported literally: `reachable_from_root_set` is a Coq `Function`
whose termination proof is admitted (measure `0`); here it takes fuel, `1 +` the length of the
initial worklist plus the number of atoms in memory, which bounds its calls (each call removes a
frame from the worklist, and a frame adds its pointers only the first time it is visited), so the
fuel never runs out. Coq's declarative `step` relation is not ported (nothing executable uses it).

## The correct code satisfies SSNI_smart (Step 0)

Before testing mutants, the correct table was checked against the property:

- `bespoke`, seed 0: passes 10^5 attempts (69,070 tests, 30,930 discards) and 10^6 attempts
  (688,528 tests, 311,472 discards, 23 s). `typeBased` gives up (0 tests in 10^6 attempts).
- A bounded enumeration (a helper outside the repo): labels `L`, `M1`, `H` for atoms,
  frames and PCs; values `Vint 0`, `Vint 1`, `Vlab L`, `Vlab H`, a pointer to the one frame; two
  registers; one instruction (all 119 instructions over registers `0`, `1`, integer constants
  `0`, `1`, all four labels and all five binary operations) at PC `0`; one memory frame of one
  atom with any of the three labels; a stack of zero frames or one of two frames. For every first
  state in the domain and every observer, the second state ranges over every indistinguishable
  state in the domain when the first state's PC is observable; when it is not, over the first
  state itself if its step stays unobservable (the result then does not depend on the second
  state), and otherwise (only `BRet` returns to an observable PC) over the PC, the returning
  register and the stack, the rest equal to the first state's. 0 failures for every observer:

  | observer | variations | discards | pass | fail |
  |---|---:|---:|---:|---:|
  | `L` | 552,591,375 | 378,213,930 | 174,377,445 | 0 |
  | `M1` | 261,636,375 | 174,065,700 | 87,570,675 | 0 |
  | `M2` | 552,591,375 | 378,213,930 | 174,377,445 | 0 |
  | `H` | 32,531,625 | 19,186,560 | 13,345,065 | 0 |

  (`L` and `M2` coincide because the domain has no `M2` labels: both observers see only `L`.)
  This is a bounded domain, not a proof; Rocq's `NIProof.v` is the original proof development.

## Rocq ground truth

The Rocq workload was built (Coq 8.19, QuickChick 2.0.4, mathcomp-ssreflect 1.19; four edits
that do not touch the machine, property or generators: FuzzChick-only code and an unused sanity
property removed, two standard-library renames) with a
runner that checks `propSSNI_smart` under each of the 71 tables (the correct one and the 70
mutants, each the correct table with one Rocq mutant rule) with QuickChick `quickCheckWith`,
seed `n`, `maxSuccess = maxDiscard = budget`, `maxSize 7`:

- **bespoke**, seed 0, 10^5: the correct table passes (100,001 tests, 44,961 discards); 66/70
  mutants found (2 to 14,677 tests, median 210); not found: `OpBRet_8`, `OpBRet_9`, `OpWrite_8`,
  `OpWrite_9`. **Found / not found agrees with the Lean port on all 71 tables.**
- **typeBased**, seed 0, 10^5: gives up with 0 tests on every one of the 71 tables (10^5
  discards each), as the Lean port does.
- **Generator distribution**: 10^5 `bespoke` variations at seed 0 in both, tallied by the
  instruction's opcode, whether the first state's PC is observable, the observer label, and the
  result under `OpJump_1`'s table. The opcode, PC and observer frequencies agree (for example
  `Alloc` 33,677 / 33,269, PC observable 56,598 / 56,184, observer `L` 24,852 / 24,932,
  Lean / Rocq); the results are `true` 68,210 / 69,997, `none` 31,372 / 29,582, `false` 418 / 421,
  and with the Lean size cycling through `0 .. 7` (QuickChick's schedule) 69,958 / 29,631 / 411.
- **Tests to failure**, `bespoke`, seeds 1-10 at 10^4 (Rocq 10^4 tests, Lean 10^4 attempts,
  about 6,900 tests): 656 / 700 runs find their mutant in Rocq, 653 / 700 in Lean; the Lean/Rocq
  ratio of per-mutant median tests to failure has geometric mean 1.04 (quartiles 0.71, 1.01,
  1.74) over the 66 found mutants. A few mutants differ by up to about 8x in either direction
  over these 10 seeds (`OpJump_1`, `OpJump_2`, `OpMov_1` slower in Lean; `OpMLab_1`, `OpBCall_3`
  faster); the per-variation failure rate under `OpJump_1` is the same in both (418 and 421 per
  10^5 above), so these are run-to-run variation, not a generator difference.

## Campaign results

`results/ifc-seed0.jsonl`: every (variant, strategy), seed 0, size 10, 10^5 attempts, with
`--shrink` (142 runs; the `variant` field is the activated mutant, `base` for the correct code;
each mutant ran as `active` after `marauders set`).

- **Base code**: `bespoke` passes (69,070 tests); `typeBased` gives up (0 tests, 10^5 discards).
- **`bespoke`** finds **66/70** mutants (median 295 tests to the failure, 5 to 5,219, every run
  under 0.2 s): all but `OpBRet_8`, `OpBRet_9`, `OpWrite_8` and `OpWrite_9`, the same four as Rocq.
- **`typeBased`** finds **0/70**: it gives up on every table (0 tests, about 35 s per run).

| opcode | mutants: tests to the failure (`bespoke`, seed 0; `-` not found) |
|---|---|
| `OpLab` | `_1` 15 |
| `OpMLab` | `_1` 2,400, `_2` 502 |
| `OpPcLab` | `_1` 41 |
| `OpBCall` | `_1` 91, `_2` 176, `_3` 91, `_4` 317, `_5` 5,219, `_6` 318 |
| `OpBRet` | `_1` 339, `_2` 322, `_3` 815, `_4` 330, `_5` 839, `_6` 832, `_7` 856, `_8` -, `_9` -, `_10` 14, `_11` 21 |
| `OpPutLab` | `_1` 23 |
| `OpNop` | `_1` 551 |
| `OpPut` | `_1` 8 |
| `OpBinOp` | `_1` 887, `_2` 1,250, `_3` 1,597, `_4` 105 |
| `OpJump` | `_1` 332, `_2` 334, `_3` 2,575 |
| `OpBNZ` | `_1` 247, `_2` 746, `_3` 774 |
| `OpLoad` | `_1` 265, `_2` 271, `_3` 273, `_4` 1,741 |
| `OpStore` | `_1` 9, `_2` 13, `_3` 26, `_4` 1,136, `_5` 32 |
| `OpWrite` | `_1` 5, `_2` 707, `_3` 694, `_4` 759, `_5` 5, `_6` 5, `_7` 5, `_8` -, `_9` -, `_10` 190, `_11` 187 |
| `OpAlloc` | `_1` 13, `_2` 13, `_3` 26, `_4` 51 |
| `OpPSetOff` | `_1` 152, `_2` 1,372, `_3` 1,021, `_4` 1,671 |
| `OpPGetOff` | `_1` 366, `_2` 460 |
| `OpMSize` | `_1` 193, `_2` 143, `_3` 450, `_4` 413 |
| `OpMov` | `_1` 66, `_2` 9 |

**The four unsolvable mutants.** `OpBRet_8` and `OpBRet_9` replace `BRet`'s side condition
`Lab1 ⊔ LabPC ⊑ Lab2 ⊔ Lab3` by `Lab1 ⊔ LabPC ⊑ Lab2` and `⊑ Lab3`; `OpWrite_8` and `OpWrite_9`
replace `Write`'s `LabPC ⊔ Lab1 ⊔ Lab3 ⊑ Lab2 ⊔ Lab4` by `⊑ Lab2` and `⊑ Lab4`. Dropping a label
from the right-hand side of `⊑` strengthens the condition, and the result and PC labels are
unchanged, so whenever the mutant table steps, the correct table steps to the same state. In
`propSSNI_smart` the precondition does not involve the table, and every step it takes either is
stuck (a discard) or is the correct table's step, so under these mutants the property returns
the correct table's result or `none` on every input: it cannot fail while the correct table
satisfies it. They are not equivalent to the correct table (they get stuck more often), but they
are equivalent for `SSNI_smart`. ETNA's own Coq IFC experiment skips the same four
(jwshii/etna, `experiments/coq-experiments/5.1/CollectIFC.py`).

The etna.toml tasks are one per mutation (property `SSNI_smart`): the 66 found ones with a
witness, and the four above `inactive = true` with that reason. Each witness is that mutant's
`bespoke` campaign row's shrunk counterexample, written as `(arg1)`: the input `repr` with
whitespace collapsed, in parentheses (the Rocq workloads' form). Every witness was re-checked: it
fails (`some false`) on its mutant, and does not fail on the correct code: 49 give `some true`
and 17 `none` (a discard). The 17 are the side-condition mutants `OpBRet_1-7`, `OpStore_1-3`,
`OpWrite_1-7`: their witnesses take a step that the correct rule refuses, so on the correct code
the needed step is stuck.

`etna.toml` starts with a baseline group (`mutations = []`, no witnesses), so etna-cli runs the
correct code too. Each mutation group has a `[tasks.injection]` block (`kind = "marauders"`, the
line of the variant's header in `EtnaLean/IFC/Impl.lean`, symbol `IFC.default_table`) and a
`[tasks.bug]` block (the invariant the mutant breaks, and how). `BUGS.md` and `TASKS.md` are
generated by `etna workload doc`; they also list the four inactive tasks (without a witness),
which etna-cli does not run.

## Proofs

The branch `correctness-proofs` proves what the correct code (no mutant active) satisfies, in
`EtnaLean/IFC/Lib/` (lean_lib `IFCProofs`, about 3,000 lines, no change to the workload's code;
`#print axioms` of every theorem, `Lib/Axioms.lean`, is within `propext`, `Classical.choice`,
`Quot.sound`; check with `lake lean EtnaLean/IFC/Lib/Axioms.lean`):

- **SSNI_smart holds for the correct table** (`ssni_smart_correct`, `Lib/SSNI.lean`):
  `Spec.prop_SSNI_smart v ≠ some false` for every variation `v`, about the actual `fstep`,
  `indist`, `well_formed` and `propSSNI_smart`. The proof is the unwinding of Hriţcu et al.: the
  label lattice; indistinguishability of atoms, frames and memories (pointwise on the blocks with
  an observable stamp) is an equivalence; a fuel-free reachability relation for which `reachable`
  is sound and complete, i.e. its fuel never runs out (`Lib/Reach.lean`); a step relation with one
  rule per instruction that every `fstep default_table` step satisfies (`Lib/Step.lean`); steps
  preserve well-formedness (`Lib/WF.lean`); and per instruction, steps of two indistinguishable
  states at an observable PC give indistinguishable states (`Lib/Steps/Low.lean`), a step that
  stays at a non-observable PC is invisible, and two returns from non-observable PCs to
  observable ones give indistinguishable states (`Lib/Steps/High.lean`). The property is not
  vacuous: a `Nop` variation answers `some true` (`prop_SSNI_smart_nop`, by `rfl`).
- **The four unsolvable mutants are equivalent for SSNI_smart, by a theorem.** A table whose
  rules keep the result and PC labels of `default_table` and only strengthen its side
  conditions (`TableRefines`) answers `some b` only where `default_table` does
  (`propSSNI_smart_refine`, `Lib/Refine.lean`), so it never answers `some false`
  (`ssni_smart_of_refines`). `Lib/Mutants.lean` writes out the tables of `OpBRet_8`, `OpBRet_9`,
  `OpWrite_8` and `OpWrite_9` (each `default_table` with the mutant active; the text of each was
  checked line by line against `Impl.lean` after `marauders set <m>`) and proves
  `ssni_smart_OpBRet_8` ... `ssni_smart_OpWrite_9`.

## Open questions

- **Seeds.** The `solve` step passes etna-cli's per-trial `${seed}`; the campaign in `results/` used
  seed 0 (`--seed 0`), so etna-cli trials do not reproduce the campaign rows unless run with that
  seed by hand.
- **Attempts.** The `solve` step uses the runner's default `--attempts 200000` and relies on
  etna-cli's timeout; the campaign used `--attempts 100000`. A `typeBased` run takes about 70 s
  at 2·10^5 attempts and finds nothing.
- **Witness size.** The witnesses are whole machine states (2.5-4.5 KB), because Rocq's shrinker
  shrinks only registers; `BUGS.md` and `TASKS.md` are correspondingly large.
- **Witnesses are not consumed yet:** no `test`/`shrink` capability reads them.
