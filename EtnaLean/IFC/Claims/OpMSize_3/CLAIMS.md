# IFC/OpMSize_3 claims

b: st1 is about to execute `MSize r1 r2` and its PC is observable at `lab`. Register r1 holds a
pointer in both states, and the label of r1 in st1 is secret at `lab` (it does not flow to
`lab`). Register r2 exists in both states. The two frames the pointers point to exist, and an
observer at `lab` can tell them apart: their frame labels (`mlab`) differ, or the label is
observable at `lab` and their sizes (`msize`) differ.

Mutation (checked against `Variants/Sf.lean` and `Variants/Sb_OpMSize_3.lean`): the `MSize` rule
`≪ TRUE , Lab2 , JOIN LabPC Lab1 ≫` becomes `≪ TRUE , Lab2 , LabPC ≫`. The result label is the
frame label `C` in both tables, and the side condition is `TRUE` in both. Only the new PC label
changes: the base uses `LPC ⊔ K`, where `K` is the label of the pointer register, and the buggy
table keeps `LPC`. Both tables step on exactly the same inputs, and the results differ only in
the PC label. (OUTCOME.md says the mechanism is that "K does not flow into the result". In fact
the base table also leaves K out of the result atom. It handles K by raising the PC to
`LPC ⊔ K`, so the results land in the high-PC branch of SSNI, where registers are not compared.
b is unaffected: with the buggy PC kept low, the r2 atoms are compared, exactly as b assumes.)

Files: `Step.lean` (S under both tables, the `MSize` step, agreement off the `MSize` branch),
`BS.lean`, `FS.lean`, `Claims.lean` (BS witness, FC, `P_of_not_changed`), `Axioms.lean`.

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`); non-vacuity `bs_witness` (`Claims.lean`) | st1's PC is observable, so `indist_St_low` gives st2 the same instruction memory and PC, and therefore the same `MSize ra rb`. b gives pointers in `ra` (`ptrIn_eq_some`), existing frames (`mlab`, `msize` = `some`), and an existing `rb`. So `registerUpdate` succeeds (`registerUpdate_of_regExists`) and both buggy steps succeed (`fstep_msize_Sb`) with PC label `LPC`, which is observable. Register `rb` of the results holds `Vint n1 @ c1` vs `Vint n2 @ c2`. These atoms are not `indist_atom` (`regs_distinct`): either `c1 ≠ c2`, or `c1` is observable and `n1 ≠ n2`. So `indist` of the results is false, and `propSSNI_smart` answers `some false` in its low-PC branch. Valid is used for the precondition `if` and for `indist` of the inputs. Well-formedness of the results is never needed. `bs_witness` (checked by `decide`): observer `L`, one memory with frames `(0,L)` labelled `L` and `(1,L)` labelled `H`, both empty. `MSize 0 0` at PC `0@L`, and register 0 is a pointer at `H` to frame 0 in st1 and to frame 1 in st2. The answer is `some false`. |
| FC | PROVED | `fix_correctness` (via `Pf_holds`, `Claims.lean`) | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` holds for every x, since `IFC.Sf.rules` is `default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` (`FS.lean`) | Witness `fsWitness`: observer `L`, one state against itself, `St [MSize 0 0] ⟨[(L, [Fr L []])]⟩ (ST []) [Vptr (Ptr (0,L) 0) @ H] (PAtm 0 L)`. It is not a member, because both pointers name the same frame. Sb gives PC `1@L` and Sf gives `1@H`. Checked by `decide`. |
| FS quantified | exact footprint, PROVED. It is **clean** (a pure input condition), **not** a control-flow footprint. | `Sb_eq_Sf_iff` (`Sb x = Sf x ↔ changed x = false` for every x, no Valid needed); template forms `fs_footprint_same` / `fs_footprint_changed`; `member_changed`; factoring `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`; `collateral_witness` | ¬r = `changed x = msizeRaisesPC st1 \|\| msizeRaisesPC st2`. `msizeRaisesPC st` holds when the instruction at the PC is `MSize ra rb`, `ra` holds `Vptr p @ k`, `mlab μ p` is `some`, `rb` exists, and `k ⋢ pc_lab`. On such a state the base PC label `pc_lab ⊔ k` differs from the buggy `pc_lab` (`join_eq_left_iff`). The condition reads only the instruction at the PC, the operand registers, the frame's existence and the rule's input labels. **Footprint vs b: b ⊆ ¬r** (`member_changed`, without Valid: a secret `k` cannot flow to an observable PC label, by `flows_trans`). **Factoring:** P reads the table only through S (`propSSNI_smart_eq_of_steps_eq`, `P_iff_Pf_of_Sb_eq_Sf`), so P holds outside the footprint (`P_of_not_changed`) and every failure of P lies in ¬r. **¬r ∖ b** contains **collateral change**: `collateral_witness` is `fsWitness`, which is Valid, not a member, changed, and has P = `some true`. Other expected collateral cases, not proved, are an `MSize` at a high PC with `k ⋢ LPC` (for example LPC = M1, k = M2), and a secret pointer whose two frames are indistinguishable. No **predicate-incompleteness** witness was found, and none was searched for mechanically. A structural argument suggests b is exact on valid inputs, as OUTCOME.md says: the buggy step keeps the PC label, only overwrites `rb` with an integer (so well-formedness is preserved), and a low `k` gives equal pointers to an observable frame. Completeness of b is NOT claimed or proved. No projection or refinement is used, because the exact footprint is already a pure input condition. A refinement `Sf x = r (Sb x)` would need `k`, the label of the pointer register `ra`, and `Sb x` does not record it in general: `rb` may equal `ra`, in which case the pointer is overwritten. |

effort: BS ≈ 100 lines. That is `BS.lean` (100 lines including header and doc comments:
`bug_soundness` 45, `ptrIn_eq_some` 6, `registerUpdate_of_regExists` 14, `regs_distinct` 13) plus
the step helpers in `Step.lean` used by BS (`run_tmr_msize_Sb`, `msizeResult`, `fstep_msize_Sb`,
≈ 15). The non-vacuity witness `bs_witness` adds ≈ 18 lines. FS (+ quant) ≈ 200 lines. That is
`FS.lean` (142: refutation witness 12, footprint `msizeRaisesPC`/`changed`/`join_eq_left_iff`/
`regExists_of_registerUpdate`/`fstep_Sb_eq_Sf_iff`/`Sb_eq_Sf_iff`/the footprint theorems ≈ 60,
`member_changed` 27, factoring 12, collateral witness 5), plus the step helpers in `Step.lean`
(`Sb`, `Sf`, `run_tmr_msize_Sf`, `msizePointer`, `msizePointer_eq_some`, `msize_of_mlab`,
`fstep_msize_Sf`, `fstep_Sb_eq_Sf_of_msizePointer_none`, ≈ 65), plus `P_of_not_changed` (3).
BS/FS uses Lib correctness? No. BS uses only basic Lib lemmas: `indist_St_low`, `indist_atom_iff`,
`indist_list_nth_error_Z_some` (`Lib/Indist.lean`, `Lib/Lists.lean`), and `nth_error_Z_some_iff`,
`update_list_Z_eq`, `nth_error_Z_update` (`Lib/Lists.lean`). FS uses only `flows_trans`
(`Lib/Lattice.lean`) and `update_list_Z_some` / `nth_error_Z_some_iff` (`Lib/Lists.lean`).
`P_of_not_changed`, an extra that is not one of the three claims, uses `ssni_smart_correct`
through `Pf_holds`, as FC does.

axioms:
```
'IFC.Claims.OpMSize_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_3.bs_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_3.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_3.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_3.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_3.Sb_eq_Sf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_3.member_changed' depends on axioms: [propext]
'IFC.Claims.OpMSize_3.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_3.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpMSize_3.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The `MSize` step under each table unfolds with
`simp only [fstep, hi, hr, hc, run_tmr_…]` into a shared `msizeResult` (bind over `msize` and
`registerUpdate`), once the instruction, the pointer register and the frame label are given.
`run_tmr` for `OpMSize` is `rfl` on `#v[k, c]`. The only extra work beyond the OpBNZ_3 template:
- connecting `regExists` (`registerContent … isSome`) to `registerUpdate` succeeding, in both
  directions, through `nth_error_Z_some_iff` / `update_list_Z_eq`. One elaboration snag needed
  explicit implicit arguments.
- `msize` is defined whenever `mlab` is (`msize_of_mlab`), so the footprint does not have to
  mention the size.
- the `Nat → Int` cast of the size in `Vint n` (`Int.ofNat_inj`).
The tables agree off the `MSize`-through-pointer branch by `rfl` per instruction after unfolding
`fstep`.
