# Original: logic

Rows for the original files (no upstream proof) under `theories/Logic/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Note |
| --- | --- |
| `theories/Logic/Syntax.v` | original; after Forster, Kirst and Wehr, arXiv 2006.04399v2, Definitions 1-2, pp. 4-5 [1] |
| `theories/Logic/NaturalDeduction.v` | original; after the same, Definitions 90-91 and Lemma 3, pp. 5, 37-38 [2] |
| `theories/Logic/SequentG3.v` | original; after Pfenning, 15-317 Lectures 9-10 (2017), pp. L9.9, L10.9 [3] |

1. (Read in the text and the rendered p. 37 on 2026-10-30.) restated: the paper's formulas use unscoped de Bruijn indices; here a formula's type is indexed by its scope, and terms are `TypeTheory/Binding`'s terms over a signature whose operations bind nothing, so term substitution and its laws are reused. `FormShape` reads a formula back as a first-order tree for the Examples.
2. restated: one inductive `nd m` with a mode `intu | clas` replaces the paper's two systems; Peirce's law asks for `m = clas`. Weakening is along inclusion of hypothesis lists. `inlist_here` and `inlist_there` give membership with the list in the type, so hypotheses are found by unification.
3. (Read in the text and the rendered p. L9.9 on 2026-10-30.) Pfenning's left rules keep the principal formula (Kleene's G3, not the contraction-free G3ip); identity is on atoms only, and Theorem 4 (identity at every formula) is `g3i_id`. The notes are propositional; the quantifier rules are original, after Forster, Kirst and Wehr's natural deduction rules (p. 5). `⊤` is not a connective.
