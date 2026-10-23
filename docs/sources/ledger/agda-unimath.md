# agda-unimath

- Upstream: <https://github.com/UniMath/agda-unimath>
- License: MIT, `LICENSE.md` in the repository, read 2026-10-22 at the
  commit below; kept verbatim in `docs/sources/licenses/agda-unimath.md`.
  It permits derivative work; the one obligation is that the copyright
  and permission notice accompany copies and substantial portions. No
  share-alike, no `NOTICE` file. Adapted files are MIT, each header
  naming the notice file and the upstream modules and authors.
- Commit the first port read from: `75518656f287c203b41cb7f71df46e02b987a084`
  (2026-10-18).
- Route: the Agda proofs are read for statements and proof plans and
  written onto Quince's hierarchy and the kernel's notions
  (`IsSurjection`, `HProp`, `merely`); a decidable subtype is a map to
  `Bool`.

| agda-unimath module | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| foundation.lawveres-fixed-point-theorem, foundation.cantors-theorem, set-theory.cantors-diagonal-argument | `theories/Combinatorics/Cantor.v` | 65, 223, 195 | adapted (restated: double-negation density as `IsNotNotDense`, Lawvere's theorem also for dense maps; the decidable, double-negation-stable and De Morgan subtype variants become the one `A → Bool` case; the diagonal endomap by case analysis, without upstream's computation lemmas) |
| set-theory.countable-sets | `theories/Combinatorics/Countable.v` | 609 | adapted (restated: `maybe X` of `Combinatorics/Maybe` for `Maybe`, and for any type, not only sets; the pairing the surjection `diag_pair` rather than an equivalence; `nat + nat` the image of `nat_split`; the second and third definitions and the embedding into `ℕ` not ported) |
| set-theory.uncountable-sets, set-theory.cantor-space, set-theory.baire-space | `theories/Combinatorics/Uncountable.v` | 45, 96, 125 | adapted (both spaces through one lemma on sequences in a type with decidable paths, by the diagonal argument of `Combinatorics/Cantor`) |
| set-theory.countable-sets (`is-countable-ℤ`) | `theories/Numbers/CountableNumbers.v` | 609 | adapted (the rationals' case original, by the surjection from `Int × nat`) |
| foundation.perfect-images, foundation.cantor-schroder-bernstein-decidable-embeddings, foundation.cantor-schroder-bernstein-escardo | `theories/Combinatorics/SchroederBernstein.v` | 520, 351, 110 | adapted (restated: excluded middle, not WLPO on decidable embeddings, decides perfect images) |
| elementary-number-theory.legendre-symbol | `theories/NumberTheory/Legendre.v` | 64 | adapted (restated: being a square decided by a search through the residues below `p`, so the symbol computes; the three values characterised, with statements from Mathlib `legendreSym.eq_zero_iff`, `eq_one_iff`, `eq_neg_one_iff` in `NumberTheory.LegendreSymbol.Basic`, read at `56a00585`) |
| synthetic-homotopy-theory.loop-spaces (`pointed-equiv-loop-pointed-identity`), synthetic-homotopy-theory.double-loop-spaces (`pointed-equiv-2-loop-pointed-identity`), synthetic-homotopy-theory.eckmann-hilton-argument (`inv-eckmann-hilton-Ω²`, `compute-inv-inv-eckmann-hilton-Ω²`, the two 3-loops and `compute-inv-inv-3-loop-eckmann-hilton-Ω²`) | `theories/SyntheticHomotopy/EckmannHilton.v` | 212, 140, 799 | adapted (restated: over the kernel's `eckmann_hilton`, `whiskerR_p1`, `whiskerL_1p` and `concat_whisker` in place of upstream's own Eckmann–Hilton path and whiskering unit laws, and LoopsFunctor's `ploops_fun` for `map-Ω`; the transport computation `tr³-eckmann-hilton` not ported, Quince having no Eckmann–Hilton for homotopies) |
