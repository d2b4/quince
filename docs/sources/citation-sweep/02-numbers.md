# Citation sweep, section 2: Numbers

The sweep's verdicts for the files of section 2 of the concept map
([../../concept-map/02-numbers.md](../../concept-map/02-numbers.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Batch 98:

- HoTT Book, first edition, section 11.2, p. 381: Theorem 11.2.12, every
  Cauchy approximation in `R_d` has a limit; section 2, Numbers. Sort:
  present, Numbers/CutsConstructiveReals (`islimit_cut_lim`).

The HoTT Book, first edition, section 11.2 (batch 109):

- Corollary 11.2.16, p. 383: the Dedekind reals are Dedekind complete,
  every real-valued Dedekind cut is the cut of a unique real; section 2,
  Reals, constructed.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Numbers/Locator.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 250 names the field and `Bool` locator |
| `theories/Numbers/LocatorArith.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08 | note 252 names the changes; `locator_times` a separate row |
| `theories/Numbers/CutsField.v` | overstated, reworded | HoTT Book, first edition, Definition 11.2.7 and Theorem 11.2.8, p. 381, rendered 2026-11-08 | the header called it the Book's statement, which is constructive; this is the classical form under `ExcludedMiddle` and Univalence |
| `theories/Numbers/LinarithSound.v` | matches | none | cites Stdlib `Lra`'s design in outline, no numbered result |
| `theories/Numbers/LinarithPolyCheck.v` | matches | none | cites no work |
| `theories/Numbers/LinarithTests.v` | matches | none | cites no work; restates this library's lemmas |
| `theories/Hierarchy/CompleteField.v` | wrong result or page | the HoTT Book, first edition, section 11.2, Theorem 11.2.12, p. 381, and Corollary 11.2.16, p. 383, library PDF, rendered 2026-11-11 | called its least-upper-bound completeness the Book's section 11.2, which proves Cauchy and Dedekind completeness instead; header and note 141 now name the Stdlib's `Raxioms.completeness` |
