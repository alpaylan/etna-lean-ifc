# IFC/OpBNZ_3 claims

b: st1's PC is observable at the observer label `lab`, the instruction at st1's PC is `BNZ n r`
with offset `n ≠ 1`, register r holds an integer in both states, its label (in st1) is not
observable at `lab`, and the integer is zero in one state and non-zero in the other (the two
states disagree on a secret branch condition).

Mutation: the `BNZ` rule's new PC label is `LabPC` (buggy) instead of `JOIN Lab1 LabPC` (base).

| claim | status | theorem | note |
|---|---|---|---|
| BS | PROVED | `bug_soundness` (`BS.lean`) | st1's PC is low, so `indist` of the inputs gives st2 the same instruction memory and PC (`PAtm j LPC`), hence the same `BNZ n r`. The buggy step keeps both PC labels at `LPC` (observable); the targets `bnzTarget j n m1 ≠ bnzTarget j n m2` (`bnzTarget_ne`: zero-ness differs and `n ≠ 1`), so `propSSNI_smart` takes the low-PC branch and `indist` of the results is false on the PC-equality conjunct. Only `indist` of the inputs is used from Valid (plus discharging the precondition `if`); well-formedness of the results and the register label in st2 are never needed. |
| FC | PROVED | `fix_correctness` (via `Pf_holds`, `Claims.lean`) | from `IFC.Lib.ssni_smart_correct`, unconditional (`Pf x` for every x; `IFC.Sf.rules` is `default_table` by `rfl`) |
| FS | REFUTED | `fix_soundness_refuted` (`FS.lean`) | witness `fsWitness`: observer `L`, one state against itself, `St [BNZ 1 0] ∅ (ST []) [0@H] (PAtm 0 L)`. Not a member (equal states agree on the branch; also `n = 1`), but Sb gives PC `1@L`, Sf gives `1@H`. Checked by `decide`. |
| FS quantified | exact footprint, clean (pure input condition) | `Sb_eq_Sf_iff`, `fs_footprint_same`, `fs_footprint_changed`, `member_changed`, `P_iff_Pf_of_Sb_eq_Sf`, `P_of_not_changed`, `collateral_witness` | ¬r = `changed x`: some state's instruction is `BNZ n r` with register r = `Vint _ @ k` and `k ⋢ pc_lab` (`bnzRaisesPC`; buggy `pc_lab` vs base `k ⊔ pc_lab` differ iff `k ⋢ pc_lab`). `Sb x = Sf x ↔ changed x = false` for every x (Valid not even needed). Relation to b: **b ⊆ ¬r** (`member_changed`: a register label not observable at `lab` cannot flow to an observable PC label). Factoring: P reads the table only through S (`P_iff_Pf_of_Sb_eq_Sf`), so outside the footprint P holds (`P_of_not_changed`): every failure of P lies in ¬r. ¬r ∖ b contains **collateral change** (`collateral_witness`: `fsWitness`, Valid, not a member, changed, P = `some true`). No **predicate incompleteness** witness was found (none was searched for mechanically); the structural argument (the buggy step keeps the input PC label, so well-formedness and every non-PC part of `indist` are preserved, and a high PC stays high) suggests b is exact on valid inputs, as OUTCOME.md says, but completeness of b is NOT claimed or proved. No projection or refinement was used: the exact footprint is already a pure input condition (the base PC label `k ⊔ pc_lab` needs the tested register, named by the instruction at the input PC, which the output PC no longer points to). |

effort: BS ≈ 67 lines (`bug_soundness` 43 + `bnzTarget_ne` 5 + `intReg_eq_some` 6, in `BS.lean`;
step helpers in `Step.lean` used by BS: `run_tmr_bnz_Sb`, `bnzTarget`, `fstep_bnz_Sb` ≈ 10). FS
(+ quant) ≈ 150 lines (`FS.lean` ≈ 105: refutation witness 12, footprint `bnzRaisesPC`/`changed`/
`fstep_Sb_eq_Sf_iff`/`Sb_eq_Sf_iff`/footprint theorems ≈ 35, `member_changed` 28, factoring 12,
collateral witness 5, plus `P_of_not_changed` 3 in `Claims.lean`; step helpers in `Step.lean`:
`Sb`, `Sf`, `run_tmr_bnz_Sf`, `bnzRegister`, `bnzRegister_eq_some`, `fstep_bnz_Sf`,
`fstep_Sb_eq_Sf_of_bnzRegister_none` ≈ 50), doc comments included.
BS/FS uses Lib correctness? BS: no (only the definitions; no Lib lemma at all). FS: no for the
refutation and the footprint (only `IFC.Lib.flows_trans` from `Lib/Lattice.lean`, in
`member_changed`); `P_of_not_changed` (an extra, not one of the three claims) uses
`ssni_smart_correct` through `Pf_holds`.

axioms:
```
'IFC.Claims.OpBNZ_3.bug_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_3.fix_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_3.fix_soundness_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_3.fs_footprint_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_3.fs_footprint_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_3.member_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_3.P_iff_Pf_of_Sb_eq_Sf' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_3.P_of_not_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
'IFC.Claims.OpBNZ_3.collateral_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

what was hard: little. The BNZ step under each table unfolds by `simp only [fstep, …]` once the
instruction and register are given (`run_tmr` for `OpBNZ` is `rfl` on `#v[k]`). Extracting
`im1 = im2` and `PAtm j1 LPC1 = PAtm j2 LPC2` from `indist` needed the low-PC `if` reduced with
`hlow` first. The only snag: `simp` did not close `PAtm t1 LPC == PAtm t2 LPC` to `false` inside
the unfolded `indist`, so that conjunct is proved separately (`hpc`) and then rewritten. The
tables agree off the `BNZ` branch by `rfl` per instruction after unfolding `fstep`.

Files: `Step.lean` (S, the BNZ step under both tables, agreement off the BNZ branch), `BS.lean`,
`FS.lean`, `Claims.lean` (FC, `P_of_not_changed`, imports everything), `Axioms.lean`.
