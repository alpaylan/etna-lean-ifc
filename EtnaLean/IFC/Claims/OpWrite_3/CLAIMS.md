# IFC/OpWrite_3 claims

b: the instruction at st1's PC is a `Write r1 r2` that finds its operands (r1 holds a pointer p
labelled lp, r2 an atom v @ lv, the cell at p holds an atom labelled lv' in a frame labelled lf),
and the steps SSNI_smart needs are enabled under the buggy rule (`pc ⊔ lp ⊑ lv'`, in st1, and in
st2 too when st1's PC is observable at lab). One of these also holds:
(1) leak: st1's PC is observable, lv' and lf flow to lab, lv does not, and the r2 values of st1
and st2 differ;
(2) bad pointer: for some label l, p's frame is reachable at l in the pre-state, lf ⊑ l, lv' ⊑ l,
and v is a pointer to a frame whose stamp does not flow to l (in st1, or in st2 when the PC is
observable).

The mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpWrite_3.lean`): `Write`'s side
condition `LE (JOIN (JOIN LabPC Lab1) Lab3) (JOIN Lab2 Lab4)` (pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld) becomes
`LE (JOIN LabPC Lab1) Lab4` (pc ⊔ lp ⊑ lOld). Both the value's label lv and the frame label lf are
dropped. Neither condition implies the other. The result label (`Lab4` = lOld) and the PC label
are the same in both tables. OUTCOME.md says the stored atom "gets the old cell's label lv'
alone". That is true of both tables. The bug is that the side condition no longer rejects
lv ⋢ lf ⊔ lOld.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`: `bug_soundness_core` gives `propSSNI_smart Sb.rules x = some false`) | Enabledness plus `store_exists` make the needed buggy steps succeed (`step_Sb_write`). Case (1), `leak_not_indist`: lp ⊑ lv' ⊑ lab, so the pointer is a root at lab. Indist makes it the same in st2, and well-formedness of st1 puts its frame's stamp below lab. Both results hold v1 @ lv' and v2 @ lv2' (v1 ≠ v2) in the same observable slot, so they are distinguishable. Case (2), `step_Sb_badPointer`: `reach_store` (the store changes only p's frame, so p's frame stays reachable: induction on `Reach`, proving "f reachable after, or b reachable after"), then the stored v @ lv' is an l-observable edge to a frame stamped ⋢ l, so the result is not `WF` (`well_formed_iff`). Every SSNI_smart branch checks st1's result (and st2's at a low PC). A `Write` keeps the PC label, so a high PC takes the "stays high" branch. |
| FC | PROVED | `fix_correctness_all : ∀ x, Pf x`; `fix_correctness` (the claim form) | from `IFC.Lib.ssni_smart_correct`, with `IFC.Sf.rules = default_table` by `rfl`; unconditional |
| FS | REFUTED | `fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS` (`decide`) | wFS: observer L, one state against itself: `[Write 0 1]` at PC 0 @ L, r0 = Ptr (0,L) 0 @ L, r1 = Vint 0 @ H, memory {L ↦ [Fr L [Vint 0 @ L]]}, empty stack. The bug steps (stores Vint 0 @ L), and the base step is stuck (H ⋢ L). b is false: the r2 values are equal and not pointers. |
| FS quantified | exact footprint, pure input condition (not control-flow) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ inGap x = false` (no hypothesis); `fs_footprint_eq`, `fs_footprint_ne` (with `Valid`, as required) | ¬r = `inGap x = writeGap st1 ∨ writeGap st2`. `writeGap st`: b's own `writeOperands st` is `some (p, lp, v, lv, lOld, lf)`, and `flows (pc ⊔ lp) lOld ≠ flows (pc ⊔ lp ⊔ lv) (lf ⊔ lOld)`. With operands found, each table's step is "if its condition then the same store, else stuck" (`fstep_pair`). Without them, both steps agree (`fstep_none_of_write`, `fstep_nonwrite`). The footprint has two sides: the bug steps and the base is stuck, or the base steps and the bug is stuck. Factoring lemma `propSSNI_smart_eq_of_Sb_eq_Sf`: P reads the table only through Sb x, so ¬P ⊆ ¬r (`notP_inGap`, with FC). **b ⊆ ¬r** on valid inputs (`member_inGap`, via b ⊆ ¬P ⊆ ¬r). ¬r ⊄ b. Predicate incompleteness in ¬r ∖ b: `gap_incomplete`. wInc: observer L, one state against itself. The memory has frames (0,L) = [Vint 0 @ L], (1,L) = [Ptr (0,H) 0 @ L], (0,H) stamped H, all labelled L. r0 = Ptr (0,L) 0 @ L, r1 = Ptr (1,L) 0 @ H, and the instruction is `Write 0 1` at PC L. The input is valid, b is false (the written pointer's own target is stamped L), it is in the footprint, and ¬P holds: (0,H) becomes reachable at L through (1,L). This is the transitive gap that OUTCOME.md predicted. Collateral change in ¬r ∖ b on both sides: `gap_collateral` (wFS: the bug steps, the base is stuck, P holds, same value stored) and `gap_collateral_stuck` (PC M1, frame label M1, lOld = L, r1 = Vint 0 @ L: the base steps, the bug is stuck, P holds as a discard). |

effort: BS 286 lines (`BS.lean`, 261 non-blank, doc comments included). Of these, about 55 are
the leak case (`leak_not_indist`), about 75 the bad-pointer / reachability case (`reach_store`,
`not_wf_of_badPointer`, `step_Sb_badPointer`, `step_Sb_enabled`), about 65 unpacking b's helpers,
about 20 the enabled buggy step (`step_Sb_write`), and about 45 the case split over SSNI_smart's
branches. BS also uses the shared `Common.lean` (138 lines: Sb/Sf, the
two `Write` rules, `fstep_write`, `fstep_write_inv`, `store_exists` (which also says that other
frames are unchanged), two lookup lemmas). FS + quantification: 160 lines (`FS.lean`) plus the same
`Common.lean` and `writeOperands_some` from `BS.lean`, plus about 50 lines in `Claims.lean`
(witnesses and wrappers).

BS/FS use Lib correctness? **No** for BS and for the exact footprint (`Sb_eq_Sf_iff`,
`fs_footprint_eq/ne`). They use only basic lemmas:
- the lattice: `flows_trans`, `flows_of_join_right`;
- `Reach`, `reach_of_mem_reachable`, `well_formed_iff` (`Lib/Reach.lean`);
- `indist_St_low`, `indist_atom_iff`, `indist_frame_iff`, `MemIndist.frames`;
- `indist_list_nth_error_Z(_some)`, `nth_error_Z`/`update_list_Z` lemmas, `mem_of_nth_error_Z`;
- `get_memframe_eq`, `upd_memframe_some`, `load_some`, `mlab_some`.

`Refine`, `Step.wf` and `Steps/` are not used. Only the corollaries `notP_inGap` / `member_inGap`
(¬P ⊆ ¬r, b ⊆ ¬r) use `ssni_smart_correct`, through FC. FC itself is the Lib theorem.

axioms:
```
'IFC.Claims.OpWrite_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.fix_correctness_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.propSSNI_smart_eq_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.notP_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.member_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.gap_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.gap_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_3.gap_collateral_stuck' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- The bad-pointer case of BS (OUTCOME's predicted difficulty). The fuel-based worklist
  `reachable_from_root_set` never has to be touched: `reach_of_mem_reachable` turns b's
  `fp ∈ reachable l st` into the fuel-free `Reach`, and `well_formed_iff` turns the post-state's
  `well_formed` into `WF`. "Still reachable after the store" is a short induction on `Reach` with
  the disjunctive invariant "f is reachable after, or b is". An edge out of f's changed frame
  occurs only after f has been reached. This replaces OUTCOME's shortest-path argument.
- The leak case needs the target frame's stamp to be observable before memory indistinguishability
  says anything about it. b does not state this. It follows from well-formedness of st1: the
  pointer is an observable root, since lp ⊑ pc ⊔ lp ⊑ lv' ⊑ lab.
- FS: the two side conditions are incomparable, so the footprint is a disagreement (`!=`) of the
  two conditions, not "one holds and the other fails" as for OpWrite_4. Stating each table's step
  as `if cond then some st' else none` with the same st' (`fstep_pair`) makes the iff a case split
  on two booleans.
- As in OpWrite_4, `simp` does not reduce the rule evaluation (`#v[..][k]`). The rules are stated
  as `if` on the side condition, by `show` (definitional unfolding).
