# IFC/OpAlloc_1 claims

b: st1 is at an `Alloc r1 r2 r3` it can execute (r1 holds a non-negative integer, r2 a label
value, r3 is an existing register), and the join K ⊔ K' of the labels of r1 (size) and r2 (frame
label) does not flow to st1's PC label; in addition, either st1's PC is not observable at the
observer label, or st2's `Alloc` can execute too.

Mutation: `Alloc`'s rule `≪ TRUE , JOIN Lab1 Lab2 , LabPC ≫` becomes `≪ TRUE , BOT , LabPC ≫`
(the new pointer is labelled `bot` instead of K ⊔ K'; the frame's stamp is still K ⊔ K' ⊔ LPC).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `claim_BS` (= `bug_soundness`, `BugSoundness.lean`) | Under the buggy table a usable `Alloc` steps and keeps LPC (`fstep_Sb_alloc`). The `bot` pointer in r3 is a root at observer LPC, and the new frame's stamp K ⊔ K' ⊔ LPC does not flow to LPC, so `well_formed st1' = false` (`not_well_formed_of_low_root`, through `well_formed_iff` / `Reach.root`). Low PC: b's second conjunct makes st2 step, so the result is `some (… && false && …)`. High PC: st1' stays high, so the result is `some (… && false)`. Not vacuous: `bs_witness` (valid, in b, `propSSNI_smart = some false`, by `decide`). |
| FC | PROVED | `claim_FC` (from `Pf_all`) | From `IFC.Lib.ssni_smart_correct`, unconditional: `Pf x` holds for every x (`IFC.Sf.rules` is `default_table` by `rfl`). |
| FS | REFUTED | `claim_FS_refuted`, witness `fs_witness` | `fsWitness`: observer `L`, both states `St [Alloc 0 1 0] ∅ (ST []) [Vint 0 @ M1, Vlab L @ L] (PAtm 0 H)`. Valid, `member = false` (M1 ⊑ H), and `Sb ≠ Sf` (the new pointer is `@L` under the buggy table, `@M1` under the base table). `P` and `Pf` both hold on it (all by `decide`), so the change is collateral. |
| FS quantified | exact footprint (clean, pure input condition) | `Sb_eq_Sf_iff`, `claim_FS_footprint_eq`, `claim_FS_footprint_ne`, `claim_member_in_changed` | r = `allocLabelUnchanged x`: neither state satisfies `allocLabelChanges`. `allocLabelChanges st` means st is at an `Alloc r1 r2 r3` with b's `allocReady` (r1 a non-negative `Vint`, r2 a `Vlab`, r3 exists) and `join (label r1) (label r2) ≠ bot`. `Sb x = Sf x ↔ r x` holds for every x, with no validity needed (per state: `fstep_Sb_eq_Sf_iff`). It is a condition on the instruction at the PC and on the registers it reads, not a control-flow footprint. b ⊆ ¬r (`claim_member_in_changed`: K ⊔ K' ⋢ LPC implies K ⊔ K' ≠ bot). ¬r ∖ b is non-empty and contains collateral change: (a) st1 at a usable `Alloc` with bot ≠ K ⊔ K' ⊑ LPC (`fs_witness`, where P and Pf hold); (b) only st2 is at such an `Alloc`; (c) st1 is low and in b's first two conjuncts, but st2 cannot execute its `Alloc`. Then st2 is stuck under both tables, `propSSNI_smart` discards, and P holds, while st1's step changes. (c) is by inspection, not a theorem. Whether ¬r ∖ b also contains predicate incompleteness (¬P outside b) is not settled here: proving P on ¬r ∖ b would amount to completeness of b, which is not claimed. The blind checker found 0 misses on its population. |

effort: BS 71 lines (`BugSoundness.lean`, 54 non-blank non-comment), FS + quantification + witness 130 lines (`FixSoundness.lean`, 104 non-blank non-comment), plus 81 shared lines (`Common.lean`: Sb/Sf, the two `run_tmr` facts, `alloc` / register update / `allocReady` inversion), plus a 50-line `Claims.lean` collecting the statements and the BS witness. Lib correctness: BS no, FS no. BS uses only basic Lib lemmas: lattice (`flows_refl`, `flows_bot`, `flows_join`), `well_formed_iff` + `Reach.root` (`Lib/Reach.lean`), `alloc_some` (`Lib/Mem.lean`), `nth_error_Z_eq` / `update_list_Z_eq` (`Lib/Lists.lean`). FS uses only `Lib/Lists` and `Lib/Mem` (through `Common.lean`) and `flows_bot`. Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpAlloc_1.claim_BS' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_1.claim_FC' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_1.claim_FS_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_1.fs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_1.claim_FS_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_1.claim_FS_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_1.claim_member_in_changed' depends on axioms: [propext]
'IFC.Claims.OpAlloc_1.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The blind author's warning about `get_root_set` / `nub_by` / the fuelled
`reachable_from_root_set` goes away with `IFC.Lib.well_formed_iff`. The `bot` pointer in r3 is a
`Reach.root` at observer LPC, so non-well-formedness takes one line. The main work was unfolding
`fstep` on `Alloc` (the two `run_tmr` facts are `rfl`, `alloc` succeeds for a size ≥ 0, and the
register update succeeds for an existing r3). For FS, the other 18 instructions step the same
under both tables by `rfl` after `simp` unfolds `fstep` (their rules are the same). The `Alloc`
case is a case split on the operand shapes. In the last step, `l.set n a = l.set n b ↔ a = b`
(for n in range) turns the state equality into `bot = K ⊔ K'`.
