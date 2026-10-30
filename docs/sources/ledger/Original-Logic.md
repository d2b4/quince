# Original: logic

Rows for the original files (no upstream proof) under `theories/Logic/`.
Their history is in `Original.md`; the conventions are in
`docs/sources/ledger.md`.

| Quince file | Note |
| --- | --- |
| `theories/Logic/Syntax.v` | original; after Forster, Kirst and Wehr, arXiv 2006.04399v2, Definitions 1-2, pp. 4-5 [1] |
| `theories/Logic/NaturalDeduction.v` | original; after the same, Definitions 90-91 and Lemma 3, pp. 5, 37-38 [2] |
| `theories/Logic/SequentG3.v` | original; after Pfenning, 15-317 Lectures 9-10 (2017), pp. L9.9, L10.9 [3] |
| `theories/Logic/HeytingSemantics.v` | original; after Forster, Kirst and Wehr, arXiv 2006.04399v2, Corollary 71, Fact 75, p. 25 [4] |
| `theories/Logic/Lindenbaum.v` | original; after the same, Facts 72, 76 and Theorems 74, 79, pp. 25-26 [5] |
| `theories/Logic/CutAdmissible.v` | original; after Pfenning, 15-317 Lectures 9-10 (2017), Theorems 4-5 (p. L9.7), Theorems 1-2 (pp. L10.2, L10.6) [6] |
| `theories/Logic/G3Properties.v` | original; after Pfenning, 15-317 Lecture 9 (2017), section 3 and Theorems 1-3, p. L9.6 [7] |
| `theories/Logic/NormalDeduction.v` | original; after Pfenning, 15-317 Lecture 9 (2017), section 2, pp. L9.2-L9.5 [8] |
| `theories/Logic/NormalForm.v` | original; after the same, section 2, pp. L9.2-L9.5 [8] |
| `theories/Logic/ClassicalG3.v` | original; after Pfenning, 15-317 Lecture 9 (2017), section 5, p. L9.10 [9] |
| `theories/Logic/ClassicalCut.v` | original; after the same and Lecture 10, Theorem 1, p. L10.2 [9] |
| `theories/Logic/ClassicalNd.v` | original; after Pfenning, 15-317 Lecture 9 (2017), section 5, p. L9.10 [9] |

1. (Read in the text and the rendered p. 37 on 2026-10-30.) restated: the paper's formulas use unscoped de Bruijn indices; here a formula's type is indexed by its scope, and terms are `TypeTheory/Binding`'s terms over a signature whose operations bind nothing, so term substitution and its laws are reused. `FormShape` reads a formula back as a first-order tree for the Examples.
2. restated: one inductive `nd m` with a mode `intu | clas` replaces the paper's two systems; Peirce's law asks for `m = clas`. Weakening is along inclusion of hypothesis lists. `inlist_here` and `inlist_there` give membership with the list in the type, so hypotheses are found by unification.
3. (Read in the text and the rendered p. L9.9 on 2026-10-30.) Pfenning's left rules keep the principal formula (Kleene's G3, not the contraction-free G3ip); identity is on atoms only, and Theorem 4 (identity at every formula) is `g3i_id`. The notes are propositional; the quantifier rules are original, after Forster, Kirst and Wehr's natural deduction rules (p. 5). `⊤` is not a connective.
4. (Read in the text, and the rendered p. 23 for Definition 66, on 2026-10-30.) restated: propositional only, over `prop_sig A`, and for all Heyting algebras rather than complete ones; quantifiers are evaluated as their bodies, which the nullary atoms make sound (this reading is the file's, not the paper's). Peirce's law is proved in every Boolean algebra (`boolean_peirce`), where the paper defines Boolean by it.
5. restated: completeness for quantifier-free formulas only, which needs no MacNeille completion (Fact 68); the Lindenbaum algebra is the set quotient of derivability, built by `OrderTheory/PreorderLattice` and `PreorderHeyting`, where the paper keeps a preorder. The effective forms `heyting_complete` and `boolean_complete` take Univalence for effectiveness of the quotient; `lindenbaum_complete_class` does not.
6. (Read in the text and the rendered p. L10.2 on 2026-10-30.) restated: Pfenning's nested induction needs weakened derivations to count as structurally identical; here cut is by induction on the cut formula's shape, then on the left derivation, then on the right one, and when the left one ends in a right rule the inner induction carries that rule's premises (`rdata`), so no derivation height is defined. The quantifier cases, substitution (`g3i_subst`) and cut at an instance `finst φ t` are this file's.
7. (Read in the text on 2026-10-30.) restated: Pfenning argues from the rules of a derivation with no antecedent; here `g3i_atoms_rdata` says once that a derivation from atomic hypotheses ends in a right rule, and consistency, disjunction and the failure of excluded middle at an atom read off its premises. The existence property, the quantifier clauses of `SubformulaClosed` and the natural deduction corollaries are this file's. The subformula property, stated in the notes' prose, is `g3i_subformula` for any predicate closed under subformulas, instances and shifts.
8. (Read in the text, and the rendered p. L9.5, on 2026-10-30.) restated: Pfenning sets the rules for verifications and uses beside the G3 rules and reads the correspondence off them; here verifications (`nf_up`) and uses (`ne_down`) are one mutual inductive, with `↓↑` only at atoms (the stricter version of footnote 1, p. L9.5), and the correspondence is proved both ways: `g3i_nf_up` substitutes a use for the formula a left rule adds (`nf_hsubst`), and `nf_up_g3i` turns a use of `φ` into a left rule (both in `NormalForm`). The quantifier rules, weakening and term substitution for verifications, and `nd_normalise` (through `nd_g3i`) are this file's.
9. (Read in the text, and the rendered p. L9.10, on 2026-10-30.) restated: Pfenning gives the classical calculus in one paragraph (multiple succedents, persistent on both sides of every rule) and the derivation of excluded middle; here the rules are written out over lists with membership, as `g3i`'s are, with identity at atoms only and `∨R₁`, `∨R₂` kept as two rules. Weakening, substitution and identity (`ClassicalG3`), cut (`ClassicalCut`, by the method of `Logic/CutAdmissible`, the right-rule premises `crdata` having the cut formula already cut away) and both translations to and from `nd clas` (`ClassicalNd`) are these files'.
