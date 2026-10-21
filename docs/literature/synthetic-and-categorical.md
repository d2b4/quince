# Synthetic and categorical differential geometry; category theory

For sections 7 and 29 of the concept map.

## Free texts

- † Leinster, *Basic Category Theory*, arXiv 1612.09375, CC BY-NC-SA 4.0:
  adjunctions, representables, limits.
- † Riehl, *Category Theory in Context*, free PDF for personal use from the
  author's page: the adjoint functor theorems (section 4.6).
- † Kock, *Synthetic Differential Geometry*, 2nd ed. (LMS Lecture Notes
  333, 2006), PDF on the author's Aarhus page: part I, the Kock–Lawvere
  axiom and its calculus; part III, models.

## Works

- † Blute, Cockett and Seely, "Cartesian differential categories", TAC 22
  (2009).
- † Cockett and Cruttwell, "Differential structure, tangent structure, and
  SDG", Appl. Categ. Struct. 22 (2014).
- † Brasca and Clemente, arXiv 2603.17457 (2026): Kock's part I in Lean,
  with a Taylor theorem in several variables.
- † Moerdijk and Reyes, *Models for Smooth Infinitesimal Analysis*
  (Springer, 1991): smooth toposes in which the general Kock–Lawvere
  axiom holds (chapter VI, per the nLab).
- † Cherubini, Coquand and Hutzler, "A foundation for synthetic algebraic
  geometry", MSCS 34 (2024), arXiv 2307.00073: homotopy type theory with
  three axioms; the Kock–Lawvere axiom for Weil algebras is synthetic
  quasi-coherence restricted to them.
- Wellen (Cherubini), *Formalizing Cartan Geometry in Modal Homotopy Type
  Theory* (PhD thesis, KIT, 2017); † Myers, "Orbifolds as microlinear
  types in synthetic differential cohesive homotopy type theory", arXiv
  2205.15887.
- Johnstone, *Stone Spaces*: Stone's representation theorem.

## Proof ideas

- The Kock–Lawvere axiom refutes excluded middle: with it, the map on `D`
  sending `0` to `0` and every other `d` to `1` is defined; the axiom
  makes it `d ↦ d a`, so a nonzero nilsquare `d` would have `d a = 1`, and
  then `1 = d² a² = 0`. So `D = {0}`, contradicting the axiom's
  uniqueness clause in a nontrivial ring.
- The presheaf model of row (c): in presheaves on finitely presented
  rings, `R^D (A)` is `R (A ⊗ Z[ε]) = A[ε] ≅ A × A` by the Yoneda lemma,
  naturally in `A`; the same holds for any Weil algebra in place of `Z[ε]`.
- Derivative rules in SDG: compare coefficients of `d` in
  `f (x + d) = f x + d f' x`, using `d² = 0`.
