# IFC: bug-quantification proofs

This branch adds, on top of `correctness-proofs` (`EtnaLean/IFC/Lib/`: `ssni_smart_correct`, SSNI for the correct
rule table, and `ssni_smart_of_refines` for the 4 mutants that only strengthen side conditions):

```
EtnaLean/IFC/Variants/   Sf (the base rule table, = default_table by rfl), Sb_<m> (the marauders variant m's
                         table, generated and checked against `marauders set m`)
EtnaLean/IFC/Claims/<m>/ per mutant: Pred.lean (the blind predicate b, imported verbatim), the proofs,
                         Axioms.lean (#print axioms of every main theorem), CLAIMS.md
```

Build: `lake build`. Axioms: `lake lean EtnaLean/IFC/Claims/<m>/Axioms.lean`.

**Method** (as in Part I): one fresh blind author per mutant writes `member` (b) from a packet holding only the
buggy table, the (unmutated) machine, the property `propSSNI_smart` and a checker population from a port of the
bespoke generator (34k–200k valid variations, with failing inputs for every mutant). Authors run outside any
project directory; their tool calls are audited (no access outside the packet). `member` may not call the step or
read the table; it may state when an instruction's step is enabled, written with `flows`/`join` over the input's
labels, and must declare it (`restates enabling condition` in OUTCOME.md; the rule was added after the pilot and
wave A, whose authors decided on their own). S on `Var lab st1 st2` is `(fstep t st1, fstep t st2)`.
Claims: **BS** `Valid x → b x → ¬P x`; **FC** `Valid x → b x → Pf x`; **FS** `Valid x → ¬b x → Sb x = Sf x`.
OpBRet_8/9 and OpWrite_8/9 cannot fail SSNI (proved on `correctness-proofs`) and have no claims here.

## Results (66 mutants)

- **b**: 64/66 **exact** on the checker population, 2 partial (`OpBinOp_1` misses 11/46, `OpWrite_4` 12/57).
- **BS**: 66/66 **PROVED**.
- **FC**: 66/66 **PROVED**, unconditionally (from `IFC.Lib.ssni_smart_correct`).
- **FS**: 66/66 **REFUTED**: each table change also alters steps that P cannot see (collateral, with witnesses).
- **FS quantified**: 66/66 **exact footprints**, pure input conditions (`Sb x = Sf x ↔ ¬changed x`), with b ⊆ ¬r.
- Size: 35,805 lines of claims (per mutant 338–835, median 524). Every theorem's axioms are within
  {propext, Classical.choice, Quot.sound}; no sorry/native_decide/axiom.

Provenance caveat: this machine is well known (Hriţcu et al., "Testing Noninterference, Quickly"); authors may
recall its correct rules.

| mutant | b | misses / ¬P | enabling condition restated | lines |
|---|---|---|---|---|
| `OpAlloc_1` | exact | 0 / 4723 | not asked | 435 |
| `OpAlloc_2` | exact | 0 / 1846 | not asked | 432 |
| `OpAlloc_3` | exact | 0 / 1778 | not asked | 432 |
| `OpAlloc_4` | exact | 0 / 1038 | not asked | 554 |
| `OpBCall_1` | exact | 0 / 248 | not asked | 533 |
| `OpBCall_2` | exact | 0 / 86 | not asked | 450 |
| `OpBCall_3` | exact | 0 / 53 | not asked | 432 |
| `OpBCall_4` | exact | 0 / 69 | not asked | 499 |
| `OpBCall_5` | exact | 0 / 23 | not asked | 435 |
| `OpBCall_6` | exact | 0 / 50 | not asked | 417 |
| `OpBNZ_1` | exact | 0 / 112 | not asked | 454 |
| `OpBNZ_2` | exact | 0 / 24 | not asked | 384 |
| `OpBNZ_3` | exact | 0 / 27 | not asked | 398 |
| `OpBRet_1` | exact | 0 / 275 | not asked | 576 |
| `OpBRet_10` | exact | 0 / 205 | yes | 570 |
| `OpBRet_11` | exact | 0 / 719 | not asked | 576 |
| `OpBRet_2` | exact | 0 / 39 | not asked | 513 |
| `OpBRet_3` | exact | 0 / 31 | not asked | 491 |
| `OpBRet_4` | exact | 0 / 23 | not asked | 501 |
| `OpBRet_5` | exact | 0 / 70 | yes | 735 |
| `OpBRet_6` | exact | 0 / 63 | not asked | 508 |
| `OpBRet_7` | exact | 0 / 76 | yes | 532 |
| `OpBinOp_1` | partial | 11 / 46 | not asked | 642 |
| `OpBinOp_2` | exact | 0 / 31 | not asked | 566 |
| `OpBinOp_3` | exact | 0 / 33 | not asked | 501 |
| `OpBinOp_4` | exact | 0 / 67 | not asked | 468 |
| `OpJump_1` | exact | 0 / 140 | no | 373 |
| `OpJump_2` | exact | 0 / 62 | no | 392 |
| `OpJump_3` | exact | 0 / 21 | not asked | 338 |
| `OpLab_1` | exact | 0 / 287 | yes | 512 |
| `OpLoad_1` | exact | 0 / 23 | no | 531 |
| `OpLoad_2` | exact | 0 / 179 | yes | 547 |
| `OpLoad_3` | exact | 0 / 111 | no | 556 |
| `OpLoad_4` | exact | 0 / 33 | not asked | 538 |
| `OpMLab_1` | exact | 0 / 28 | no | 525 |
| `OpMLab_2` | exact | 0 / 97 | no | 520 |
| `OpMSize_1` | exact | 0 / 27 | yes | 509 |
| `OpMSize_2` | exact | 0 / 109 | no | 597 |
| `OpMSize_3` | exact | 0 / 34 | no | 503 |
| `OpMSize_4` | exact | 0 / 27 | no | 577 |
| `OpMov_1` | exact | 0 / 75 | no | 602 |
| `OpMov_2` | exact | 0 / 249 | no | 493 |
| `OpNop_1` | exact | 0 / 25 | no | 352 |
| `OpPGetOff_1` | exact | 0 / 53 | no | 481 |
| `OpPGetOff_2` | exact | 0 / 85 | no | 523 |
| `OpPSetOff_1` | exact | 0 / 102 | no | 658 |
| `OpPSetOff_2` | exact | 0 / 32 | no | 528 |
| `OpPSetOff_3` | exact | 0 / 23 | no | 631 |
| `OpPSetOff_4` | exact | 0 / 26 | yes | 539 |
| `OpPcLab_1` | exact | 0 / 258 | no | 484 |
| `OpPutLab_1` | exact | 0 / 273 | yes | 493 |
| `OpPut_1` | exact | 0 / 259 | no | 486 |
| `OpStore_1` | exact | 0 / 1259 | not asked | 660 |
| `OpStore_2` | exact | 0 / 287 | yes | 515 |
| `OpStore_3` | exact | 0 / 269 | yes | 646 |
| `OpStore_4` | exact | 0 / 97 | yes | 649 |
| `OpStore_5` | exact | 0 / 154 | yes | 555 |
| `OpWrite_1` | exact | 0 / 742 | no | 812 |
| `OpWrite_10` | exact | 0 / 535 | yes | 780 |
| `OpWrite_11` | exact | 0 / 331 | yes | 519 |
| `OpWrite_2` | exact | 0 / 40 | yes | 648 |
| `OpWrite_3` | exact | 0 / 45 | yes | 835 |
| `OpWrite_4` | partial | 12 / 57 | not asked | 644 |
| `OpWrite_5` | exact | 0 / 227 | yes | 809 |
| `OpWrite_6` | exact | 0 / 208 | yes | 669 |
| `OpWrite_7` | exact | 0 / 251 | yes | 742 |
