# IFC/OpAlloc_3 claims

b: st1's next instruction is `Alloc r1 r2 r3` with well-typed operands (r1 holds a non-negative
integer with label K, r2 holds a label value with label K', r3 is an existing register), and the
size label K does not flow to pc ⊔ K' (pc = st1's PC label); in addition, if st1's PC is
observable at the observer label, st2's `Alloc` operands are well typed too.

Mutation: `Alloc`'s rule `≪ TRUE , JOIN Lab1 Lab2 , LabPC ≫` becomes `≪ TRUE , Lab2 , LabPC ≫`
(the new pointer is labelled K' instead of K ⊔ K'; the frame's stamp is still K ⊔ K' ⊔ pc).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `claim_BS` (= `bug_soundness`, `BugSoundness.lean`) | Under the buggy table a well-typed `Alloc` steps and keeps pc (`fstep_Sb_alloc`), putting a K' pointer to the new frame (stamp K ⊔ K' ⊔ pc) into r3. At observer l = pc ⊔ K' that register is a root (pc ⊑ l) and the pointer observable (K' ⊑ l), while the stamp does not flow to l since K ⋢ l; so `well_formed st1' = false` (`not_well_formed_of_low_root`, via `well_formed_iff` / `Reach.root`). Low PC: b's second conjunct makes st2 step, result `some (… && false && …)`. High PC: st1' stays high, result `some (… && false)`. Not vacuous: `bs_witness` (valid, in b, `propSSNI_smart = some false`, by `decide`). |
| FC | PROVED | `claim_FC` (from `Pf_all`) | From `IFC.Lib.ssni_smart_correct`, unconditional: `Pf x` holds for every x (`IFC.Sf.rules` is `default_table` by `rfl`). |
| FS | REFUTED | `claim_FS_refuted`, witness `fs_witness` | `fsWitness`: observer `L`, both states `St [Alloc 0 1 0] ∅ (ST []) [Vint 0 @ M1, Vlab L @ L] (PAtm 0 H)`. Valid, `member = false` (M1 ⊑ H ⊔ L), and `Sb ≠ Sf` (new pointer `@L` under the buggy table, `@M1` under the base table). `P` and `Pf` both hold on it (all by `decide`), so the change is collateral. |
| FS quantified | exact footprint (clean, pure input condition) | `Sb_eq_Sf_iff`, `claim_FS_footprint_eq`, `claim_FS_footprint_ne`, `claim_member_in_changed` | r = `allocLabelUnchanged x`: neither state satisfies `allocLabelChanges`, where `allocLabelChanges st` = b's `allocOperandLabels st = some (K, K')` and K ⋢ K' (equivalently K' ≠ K ⊔ K', `eq_join_iff_flows`). `Sb x = Sf x ↔ r x` for every x, no validity needed (per state: `fstep_Sb_eq_Sf_iff`). It reads only the instruction at the PC and the operand registers, not a control-flow footprint. b ⊆ ¬r (`claim_member_in_changed`: K ⋢ pc ⊔ K' implies K ⋢ K'). ¬r ∖ b is non-empty and contains collateral change: (a) st1 at a well-typed `Alloc` with K ⋢ K' but K ⊑ pc ⊔ K' (`fs_witness`, P and Pf hold); (b) only st2 is at such an `Alloc`; (c) st1 low and in b's first conjunct, but st2's `Alloc` is not well typed, so st2 is stuck under both tables and `propSSNI_smart` discards (P holds) while st1's step changes. (b), (c) are by inspection, not theorems. Whether ¬r ∖ b also contains predicate incompleteness (¬P outside b) is not settled here (that would be completeness of b, not claimed); the blind checker found 0 misses on its population. |

effort: BS 77 lines (`BugSoundness.lean`, ~55 non-blank non-comment), FS + quantification +
witness 134 lines (`FixSoundness.lean`, ~91 non-blank non-comment), plus 84 shared lines
(`Common.lean`: Sb/Sf, the two `run_tmr` facts by `rfl`, `alloc` / register-update /
`allocOperandLabels` inversion), plus a 50-line `Claims.lean` (statements, FC, BS witness).
BS/FS uses Lib correctness? no. BS uses only basic Lib lemmas: lattice (`flows_join`,
`flows_join_left`, `flows_join_right`), `well_formed_iff` + `Reach.root` (`Lib/Reach.lean`),
`alloc_some` (`Lib/Mem.lean`), `nth_error_Z_eq` / `update_list_Z_eq` (`Lib/Lists.lean`). FS uses
only those list/memory lemmas (through `Common.lean`) and `flows_trans` / `flows_join_right`.
Only FC uses `ssni_smart_correct`.

axioms:
```
'IFC.Claims.OpAlloc_3.claim_BS' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_3.claim_FC' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_3.claim_FS_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_3.fs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_3.claim_FS_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_3.claim_FS_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpAlloc_3.claim_member_in_changed' depends on axioms: [propext]
'IFC.Claims.OpAlloc_3.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The blind author's concern (the fuelled `reachable_from_root_set`,
`nub_by`, root-set placement) disappears with `IFC.Lib.well_formed_iff`: the K' pointer in r3
is a `Reach.root` at observer pc ⊔ K', so non-well-formedness is a few lines. The structure
follows the sibling `OpAlloc_1` proof (same opcode, result label `BOT` there, `Lab2` here); the
only new ingredients are the choice of observer pc ⊔ K' (instead of pc) in BS and, in FS, the
lattice fact K' = K ⊔ K' ↔ K ⊑ K' (by case analysis on the four labels). The `Alloc` case of
FS is a case split on operand shapes; the other 19 instructions step identically by `rfl`.
