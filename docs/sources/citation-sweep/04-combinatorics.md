# Citation sweep, section 4: Combinatorics

The sweep's verdicts for the files of section 4 of the concept map
([../../concept-map/04-combinatorics.md](../../concept-map/04-combinatorics.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Avigad, Hölzl and Serafin, arXiv 1405.7012v3 (batch 22):

- section 4.2, p. 28, `char_distr_setsum`: the characteristic function of
  a finite sum of mutually independent variables is the product; section
  22, Characteristic functions (a1). Sort: row (Characteristic functions
  (a1c)) added.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Combinatorics/BinomialCoefficient.v` | matches | Coq-HoTT at `fd312335`, `Spaces/Nat/Binomial` | upstream's statements |
| `theories/Hierarchy/Fin.v` | overstated, reworded | Coq-HoTT at `fd312335`, `Spaces/Finite/Fin`, lines 1–126 | said `fin_to_nat` maps onto the numbers below `n`; its bound and bijection are `FinNat`'s. Header reworded |
| `theories/Hierarchy/List.v` | matches | Coq-HoTT at `fd312335`, `Spaces/List/Core` | upstream's statements |
| `theories/Combinatorics/GraphPaths.v` | matches | UniMath at `5ed6c6b7`, `Combinatorics/GraphPaths.v`, lines 1-25 and the declaration list | `gpaths_of_length` and `IsSymmetric` as upstream; `gpaths_of_length_concat` an original addition, as the header says |
