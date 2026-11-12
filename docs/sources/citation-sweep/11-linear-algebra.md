# Citation sweep, section 11: Linear algebra

The sweep's verdicts for the files of section 11 of the concept map
([../../concept-map/11-linear-algebra.md](../../concept-map/11-linear-algebra.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

UniMath at `5ed6c6b7` and Coq-HoTT at `fd312335`, section 7's modules (batch 40):

- Axler, 4th ed., 3.28, p. 65: more equations than variables, some
  constant terms unsolvable; section 11, Gaussian elimination. Sort: dropped,
  `LinearAlgebra/Dimension`'s `kernel_nonzero_wide` applied to the transpose;
  a trivial restatement.
- Axler, 4th ed., exercises 3F.31 and 3F.33, pp. 117–118: `null i′ = U⁰`,
  `range i′ = U′`, and `(V/U)′ ≅ U⁰`; section 11, Dual spaces (b). Sort: row
  (Dual spaces (b2)) added.
- Treil (2017-09-04), ch. 2, Prop. 3.2, p. 48: an independent system in
  `Fⁿ` has at most `n` vectors; section 11, Dimension and rank–nullity (a).
  Sort: present, LinearAlgebra/Dimension (`lin_indep_le_span`, against the
  standard basis).

Batch 97:

- Axler, *Linear Algebra Done Right*, 4th ed., after 7.29, p. 245: a real
  spectral theorem applying simultaneously to several operators (Exercise
  17); section 11, The spectral theorem (b). Sort: row (The spectral theorem
  for real symmetric matrices (b2)) added.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/LinearAlgebra/Dimension.v` | differs, says so | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF dated 16 August 2026, 2.22 p. 35, 2.34–2.35 p. 44, 3.26 p. 65; Treil, *Linear Algebra Done Wrong* (2017-09-04), ch. 2, Props. 3.1–3.4, pp. 48–49, 2026-11-07 | 2.22 and 2.34 for subspaces of `Fⁿ`, which the header's first sentence said; the citation, ledger and map row now say so; new absent row Dimension and rank–nullity (c) |
| `theories/LinearAlgebra/Dual.v` | overstated, reworded | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF dated 16 August 2026, 3.108–3.118 pp. 105–107 (p. 105 rendered), 3.132 p. 113, 2026-11-07 | the range 3.110–3.118 took in 3.111, not proved, and the dual map's linearity; 3.132 for the standard basis only; header, docstrings, ledger and map row reworded; new absent row Dual spaces (c) |
| `theories/LinearAlgebra/DoubleDual.v` | overstated, reworded | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF dated 16 August 2026, exercise 3F.32, p. 118, rendered, 2026-11-07 | proves part (c) only, for `V = Rⁿ`, as a bijection; (a) and (b) not proved; reworded; new absent row Dual spaces (c) |
| `theories/LinearAlgebra/TraceBounds.v` | matches | no text cited, 2026-11-07 | the header, ledger and map row say no text |
| `theories/LinearAlgebra/Rayleigh.v` | overstated, reworded | Axler, *Measure, Integration & Real Analysis* (2020), author's PDF dated 12 June 2026, 10.96–10.99, p. 326; Treil (2017-09-04), ch. 7, Thm. 4.3, p. 211, rendered, 2026-11-07 | "the shape follows 10.96 and 10.99": neither is proved, only 10.96's almost-kernel argument is used; the case `k = 1` of Treil 4.3, real symmetric for Hermitian; reworded; new absent row the spectral theorem (c) |
| `theories/LinearAlgebra/SVD.v` | overstated, reworded | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF dated 16 August 2026, 7.65 p. 271, 7.70 p. 273, 7.80 p. 277, rendered, 2026-11-07 | `svd_matrix`, cited as 7.80, held for every matrix (`G = A`, `s = 1`, `E = I`): it did not state `G`'s columns orthonormal; the statement now has them orthonormal where `s` is positive, from `is_svd`; 7.70 matches with the differences named; new absent row the singular value decomposition (c) |
| `theories/LinearAlgebra/SpectralSymmetric.v` | differs, says so | Axler, *Linear Algebra Done Right*, 4th ed. (2024), author's PDF of 16 August 2026, 7.29, p. 245, rendered 2026-11-08 | header names the matrix form, (a) ⇒ (b) and (c) only, the section-hypothesis square root and the different proof; the rest of 7.29 is map row (b1) |
| `theories/LinearAlgebra/EuclideanNorm.v` | matches | Mathlib at `56a00585`, the five names checked, 2026-11-08 | cites Mathlib for statements only, no numbered result |
| `theories/LinearAlgebra/InnerProductNorm.v` | source unread | Mathlib at `56a00585`, names checked, 2026-11-08; Kreyszig closed | cites Kreyszig, section 3.1, with no edition or page, for the textbook statements; joins the backlog line of 2026-11-08 |
