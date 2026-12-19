# IFC/OpWrite_2 claims

b: st1's current instruction is `Write r1 r2`, and its PC is observable at `obs`. In st1, `r1`
holds a pointer `p` with label `lp`, and `p` names an existing cell (old label `lold`, frame label
`lf`). The write is allowed (`pc ⊔ lp ⊑ lf`). The target frame's stamp, `lf` and `lold` are
observable. The value in `r2` has a label `lv` that is not observable, and its value differs
between st1 and st2 (`v1 ≠ v2`). In short, a secret that differs between the runs is written into
a public cell of a public frame.

The mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpWrite_2.lean`): `Write`'s side
condition `LE (JOIN (JOIN LabPC Lab1) Lab3) (JOIN Lab2 Lab4)` (pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld) becomes
`LE (JOIN LabPC Lab1) Lab2` (pc ⊔ lp ⊑ lf). Both tables give the result label `Lab4` (= lOld) and
keep the PC label. Neither side condition implies the other. The bug accepts writes the base
rejects (lv ⋢ lf ⊔ lOld). It also rejects writes the base accepts: pc ⊔ lp ⋢ lf, but
pc ⊔ lp ⊔ lv ⊑ lf ⊔ lOld through lOld.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`; `bug_soundness_core` gives `propSSNI_smart Sb.rules x = some false`) | lp ⊑ lf ⊑ obs, so indist gives st2 the same instruction, pointer, frame label and old atom. Both buggy steps pass pc ⊔ lp ⊑ lf and store v1 @ lOld and v2 @ lOld (v1 ≠ v2) in the same observable slot, so the results are distinguishable. b's clause `isHigh lv obs` is not used. |
| FC | PROVED | `fix_correctness_all : ∀ x, Pf x`; `fix_correctness` (claim form) | from `IFC.Lib.ssni_smart_correct`, using `IFC.Sf.rules = default_table` by `rfl`; unconditional |
| FS | REFUTED | `fix_soundness_refuted : Valid wFS ∧ member wFS = false ∧ Sb wFS ≠ Sf wFS` (`decide`) | wFS: observer L, one state against itself. `[Write 0 1]` at PC 0 @ L, r0 = Ptr (0,L) 0 @ L, r1 = Vint 0 @ H, memory {L ↦ [Fr L [Vint 0 @ L]]}, empty stack. The bug steps (L ⊑ L). The base step is stuck (H ⋢ L). b is false because the r1 values are equal. |
| FS quantified | exact footprint, a pure input condition (not control-flow) | `Sb_eq_Sf_iff : Sb x = Sf x ↔ inGap x = false` (no hypothesis); `fs_footprint_eq`, `fs_footprint_ne` (with `Valid`, as required) | Details below the table. |

**FS quantified, details.**

- **Footprint.** ¬r is `inGap x = writeGap st1 ∨ writeGap st2`. `writeGap st` holds when all of
  these hold: the instruction at the PC is `Write r1 r2`; r1 = Vptr p @ lp; r2 = _ @ lv; `load`
  and `mlab` at p give lOld and lf; and `flows (pc ⊔ lp) lf ≠ flows (pc ⊔ lp ⊔ lv) (lf ⊔ lOld)`.
  When the lookups succeed, each table's step is `if cond then (the same state) else none`
  (`fstep_write_cond`). When a lookup fails, both steps are stuck. Every other opcode steps the
  same under both tables (`fstep_nonwrite`).
- **Factoring lemma.** `propSSNI_smart_eq_of_Sb_eq_Sf`: P reads the table only through Sb x, so
  ¬P ⊆ ¬r (`notP_inGap`, with FC).
- **b ⊆ ¬r** on valid inputs (`member_inGap`, through b ⊆ ¬P ⊆ ¬r). Also ¬r ⊄ b.
- **¬r ∖ b, predicate incompleteness.** `gap_incomplete` is OUTCOME.md's acknowledged
  well-formedness miss. wInc: observer L, one state against itself, memory
  {L ↦ [Fr L [Vint 0 @ L]], H ↦ [Fr H [Vint 0 @ L]]}, r0 = Ptr (0,L) 0 @ L, r1 = Ptr (0,H) 0 @ H,
  `Write 0 1` at 0 @ L. The bug stores the H-stamped pointer relabelled L, so the result is not
  well formed. wInc is valid, b is false (v1 = v2), it is in the footprint, and ¬P holds.
- **¬r ∖ b, collateral change, both halves.**
  - `gap_collateral` (wFS): the bug steps and the base is stuck. P holds (`some true`).
  - `gap_collateral_rev` (wRev): r0 = Ptr (0,L) 0 @ H, r1 = Vint 0 @ L, cell Vint 0 @ H in a frame
    labelled L, observer L. The write is allowed only through lOld, so the base steps and the bug
    is stuck. P holds (`none`).

effort:
- **BS**: 129 lines (`BS.lean`, 99 code lines), plus the shared `Common.lean`. Common is 134
  lines (101 code lines): the step pair Sb/Sf, the two `Write` rules, `fstep_write`,
  `store_exists` and two indist lookup lemmas. Its `fstep_write_inv` and `run_tmr_Sf_write` are
  used only by FS.
- **FS + quantification**: 174 lines (`FS.lean`, 127 code lines), plus the same `Common.lean`,
  plus about 45 lines in `Claims.lean` (the witnesses and wrappers).
- The structure is adapted from the sibling `Claims/OpWrite_4/` (same opcode, a different side
  condition), copied into this directory, not imported.
- **Does BS/FS use Lib correctness?** No for BS, and no for the exact footprint (`Sb_eq_Sf_iff`,
  `fs_footprint_eq/ne`). Both use only basic lemmas:
  - the lattice: `flows_trans`, `flows_join_right`;
  - indistinguishability: `indist_St_low`, `indist_atom_iff`, `indist_frame_iff`,
    `MemIndist.frames`, `indist_list_nth_error_Z(_some)`;
  - lists and memory: `nth_error_Z` / `update_list_Z` lemmas, `get_memframe_eq`,
    `upd_memframe_some`, `load_some`, `mlab_some`.

  `Refine`, `Step.wf` and `Steps/` are not used. Only the corollaries `notP_inGap` and
  `member_inGap` (¬P ⊆ ¬r, b ⊆ ¬r) use `ssni_smart_correct`, through FC.

axioms:
```
'IFC.Claims.OpWrite_2.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.fix_correctness_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.fs_footprint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.fs_footprint_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.propSSNI_smart_eq_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.notP_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.member_inGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.gap_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.gap_collateral' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpWrite_2.gap_collateral_rev' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard:
- Not much, given the OpWrite_4 template. The main new point is that the two side conditions
  are incomparable. So the footprint is a disagreement (`!=`) of the two conditions, not
  "bug ∧ ¬base".
- The general lemma `fstep_write_cond` handles both halves at once: under any table whose
  `Write` rule is `if c then (lOld, pc) else stuck`, the step is `if c then S' else none` for one
  fixed `S'`. This replaces the two directional inversion arguments.
- `member` reads `load` / `mlab` rather than a frame lookup. `load_some` and `mlab_some` recover
  the frame and the cell, and lp ⊑ obs follows from pc ⊔ lp ⊑ lf ⊑ obs.
