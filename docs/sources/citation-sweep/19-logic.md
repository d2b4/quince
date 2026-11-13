# Citation sweep, section 19: Categorical logic and proof theory

The sweep's verdicts for the files of section 19 of the concept map
([../../concept-map/19-logic.md](../../concept-map/19-logic.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Leighton, "Notes on better master theorems for divide-and-conquer
recurrences", MIT, 1996-10-09 (batch 54):

- Pfenning, 15-317 Lecture 9 (2017), Theorem 6, p. L9.7: `⇒ ¬¬A ⊃ A` has no
  derivation for arbitrary `A`; section 19, Cut elimination (b). Sort:
  dropped, as a schema it fails at `A ∨ ¬A`, `¬¬(A ∨ ¬A)` being derivable; a
  trivial restatement of `G3Properties`'s `g3i_no_lem`.
- Pfenning, 15-317 Lecture 10 (2017), Theorem 3, p. L10.8: a deduction using
  cut has a cut-free one; section 19, Cut elimination (a). Sort: present,
  Logic/CutAdmissible (`g3i_cut`).
- Forster, Kirst and Wehr, arXiv 2006.04399v2, Lemma 4, p. 5: given `Γ`, `φ`
  and `ψ` one can compute a fresh variable `x`, with `↑Γ ⊢ φ` iff `Γ ⊢ φ[x]`;
  section 19, Propositional and first-order logic (a). Sort: dropped, an
  artefact of unscoped de Bruijn syntax: over the library's scoped formulas
  the new variable is fresh by construction.
- Forster, Kirst and Wehr, arXiv 2006.04399v2, Fact 45, p. 18: every LJT
  sequent `Γ ⇒ φ` translates into a normal derivation `Γ ⊢ φ`; section 19,
  Kripke semantics (b). Sort: present, Logic/NormalForm (`g3i_nf_up`).
- The same, Fact 7, p. 6: `MP` holds iff all enumerable predicates on discrete
  types are stable; section 19, Kripke semantics (e). Sort: row
  (Incompleteness and ordinal analysis (a2)) added.
- Abramsky and Tzevelekos, arXiv 1102.1313v1, Exercise 90, p. 63: `λx. xx` and
  `λf.(λx. f(xx))(λx. f(xx))` cannot be typed; section 19, Proofs as morphisms
  (a). Sort: dropped, an exercise on raw terms; the library's terms are
  intrinsically typed (`ProductLambda`'s `ptm`).
- The same, p. 69: `t[t₁/x₁, ..., tₖ/xₖ] = t[t₁/x₁] ... [tₖ/xₖ]`; section 19,
  Proofs as morphisms (a). Sort: present, Logic/ProductLambdaSubst
  (`psubst_psubst`).
- Jacobs, *Categorical Logic and Type Theory* (1999), Examples 1.8.3 (iii), p.
  81: a finite-limit-preserving functor induces morphisms of codomain and
  subobject fibrations preserving fibred finite limits; section 19, Subobjects
  and regular logic (a). Sort: row (Subobjects and regular logic (a3)) added.
- The same, p. 184: for conditional equations in a model `⋀ Eq(M_i, M'_i)` is
  isomorphic to the single equaliser of the two tupled context morphisms;
  section 19, Subobjects and regular logic (a). Sort: row (Subobjects and
  regular logic (a3)) added.
- Butz, BRICS LS-98-2 (1998), p. 19: the interpretation `{· | p}^(M) ↣ 1` is
  `∃_{!} {x̄ | p}^(M)` when `X^(M)` has global support, which holds iff `M ⊨
  ∃x. x = x`; section 19, Subobjects and regular logic (c2). Sort: row
  (Subobjects and regular logic (c2b)) added.
- The same, Lemma 4.2 (ii), p. 22: `p(x̄) ∧ x̄ = x̄′ ⊢ p(x̄′)`; section 19,
  Subobjects and regular logic (c1). Sort: present, Logic/RegularDerived
  (`rd_replace`).
- Butz, BRICS LS-98-2 (1998), Example 3.2, p. 14: an interpretation is a model
  of `h(x) = g(f(x))` iff `h^(M) = g^(M) ∘ f^(M)`; section 19, Subobjects and
  regular logic (c3). Sort: dropped, an instance of `RegularSoundness`'s
  `factors_req`; a trivial restatement.
- Butz, BRICS LS-98-2 (1998), p. 16: models of a theory in a regular category
  form a category `Mod(T, C)`, a morphism being a family `h_X : X^(M) → X^(N)`
  commuting with the basic operations; section 19, Subobjects and regular
  logic (c3). Sort: row (Subobjects and regular logic (c3c)) added.
- Butz, BRICS LS-98-2 (1998), p. 22: classical first-order logic is
  conservative over regular logic, provided empty domains are allowed; stated
  without proof; section 19, Subobjects and regular logic (d1). Sort: dropped,
  stated without proof.
- Butz, BRICS LS-98-2 (1998), p. 27: with objects up to provable equivalence
  the terminal object and products of R(T) are unique, not only up to
  isomorphism, and the quotient is not necessary (Exercise E.13); section 19,
  Subobjects and regular logic (d2c). Sort: in row (Subobjects and regular
  logic (d2c2)).
- The same, Exercise E.2, p. 33: the pullback `X ×_Z Y` is the pullback of `f
  × g` along the diagonal `Δ_Z`; section 19, Subobjects and regular logic
  (d3c). Sort: dropped, the equaliser of `fπ₁, gπ₂` read as a pullback along
  `Δ_Z`; a trivial restatement of `Categories/PullbackEqualizer`'s
  `ispullback_equalizer`.
- The same, Exercise E.4, p. 33: the graph of `f : X → Y` is the equaliser of
  `fπ₁, π₂ : X × Y ⇉ Y`; section 19, Subobjects and regular logic (b2). Sort:
  dropped, the pullback of `f` and `1_Y` by `Categories/PullbackEqualizer`'s
  `ispullback_equalizer`; a trivial restatement.
- The same, Exercises E.8 and E.9, p. 33: functor categories `[D, C]` and
  slices `C/C` of a regular category are regular; section 19, Subobjects and
  regular logic (b2). Sort: row (Subobjects and regular logic (b2b4)) added.
- The same, Lemma 2.3, p. 3: in a regular category a regular epi is the
  coequaliser of its kernel pair, a monic regular epi is an isomorphism,
  regular epis compose, and `g` is one when `g ∘ f` and `f` are; section 19,
  Subobjects and regular logic (b2). Sort: row (Subobjects and regular logic
  (b2b3)) added.
- The same, p. 30: the functors `RegCat(R(T), C) → Mod(T, C)` and back, an
  equivalence natural in `C`; section 19, Subobjects and regular logic (d5d).
  Sort: row (Subobjects and regular logic (d5d2)) added.
- The same, Exercise E.13, p. 34: the category `R'(T)` with
  formulae-in-contexts as objects is equivalent to `R(T)`; can
  formulae-in-contexts also serve as arrows; section 19, Subobjects and
  regular logic (d2c2). Sort: in row (Subobjects and regular logic (d2c2)).
- Jacobs, *Categorical Logic and Type Theory* (1999), p. 227: classical
  coherent logic is the same as classical first-order logic, since `⊃` and `∀`
  are definable there; section 19, Subobjects and regular logic (e2a). Sort:
  dropped, a remark stated without proof.
- The same, Definitions 4.1.3 and 4.1.4, p. 227: first-order, regular and
  coherent specifications and theories, the closure `Th(Σ, Π, A)` under
  derivability, and the category `FoSpec` of specifications; section 19,
  Subobjects and regular logic (e2a). Sort: in row (Subobjects and regular
  logic (e3g)).
- The same, Example 4.5.6 (ii) and (iii), pp. 268-269: the category `PER` of
  partial equivalence relations is a logos, with images and coproducts given;
  `Fam(A)` for a frame `A` is a logos; section 19, Subobjects and regular
  logic (e3a). Sort: row (Subobjects and regular logic (e3b2)) added.
- Jacobs, *Categorical Logic and Type Theory* (1999), Lemma 4.1.8, p. 230: the
  rules for `∃` and `∀` of Fig. 4.1 are equivalent to two double rules, the
  mates, `∃` left and `∀` right adjoint to weakening; section 19, Subobjects
  and regular logic (e3c). Sort: in row (Subobjects and regular logic (e3g)).
- The same, pp. 230-231 (p. 231 in the text only): the strengthening rule,
  dropping a variable not free in the sequent, is not assumed since it may
  fail where a type is empty; harmless in single-typed logic with a non-empty
  type; section 19, Subobjects and regular logic (e3c). Sort: dropped, a
  remark on the calculus's design.
- The same, Definition 4.3.2 and Remark, p. 249: a model of a specification
  extended with external equations is a morphism over a quotient base
  category; Hyperdoctrines (d2). Sort: in row (Hyperdoctrines (d3)).
- The same, Lemma 4.3.4 (Completeness), p. 249: a sequent is derivable from
  `A` iff it holds in the generic model, the fibration `L(Σ, Π, A)` over
  `Cl(Σ)`; Hyperdoctrines (d2). Sort: row (Hyperdoctrines (d3b)) added.
- The same, Example 4.5.6 (i), p. 268: every topos is a logos, proved in
  chapter 5; section 19, Subobjects and regular logic (e3a). Sort: row
  (Subobjects and regular logic (e3b2)) added.
- Jacobs, *Categorical Logic and Type Theory* (1999), Lemma 1.9.12 (ii), p.
  102: in a fibred CCC, coproducts `∐_u` along any `u` satisfy Frobenius, as
  an isomorphism; section 19, Hyperdoctrines (a). Sort: present,
  Logic/HyperdoctrineLaws (`hd_frobenius`).
- The same, Examples 4.2.2 (i)-(iii), pp. 234-235: the classifying fibration
  `L(Σ, Π, A)` over `Cl(Σ)` of a theory is regular, coherent or first-order as
  its logic is; section 19, Hyperdoctrines (a). Sort: row (Hyperdoctrines
  (d3b)) added.
- The same, Example 4.2.4, p. 236: the category `Alg(Σ, Π)` of models and
  their homomorphisms, and Kripke models as functors from a poset to it;
  section 19, Hyperdoctrines (b). Sort: row (Hyperdoctrines (b3)) added.
- The same, section 3.4, p. 191: in the presence of fibred exponents, left
  adjoints to the contractions `δ^*` induce right adjoints to them (Exercise
  3.4.2); section 19, Hyperdoctrines (a). Sort: row (Hyperdoctrines (a3))
  added.
- The same, Theorem 4.4.4, p. 258: for a category with finite limits, being
  regular is equivalent to the inclusion `Sub(B) → B^→` having a fibred left
  adjoint, to `Sub` having coproducts `∐_u` satisfying Frobenius, to its
  having simple coproducts satisfying Frobenius, and to `Sub` being a regular
  fibration; section 19, Subobjects and regular logic (c). Sort: in row
  (Subobjects and regular logic (b2a2)).
- Jacobs, *Categorical Logic and Type Theory* (1999), Definition 4.3.1, p.
  248: morphisms of regular, coherent and first-order fibrations, preserving
  their structure; section 19, Hyperdoctrines (d2). Sort: in row
  (Hyperdoctrines (d3)).
- The same, Example 4.2.5, pp. 239-240: the frame `O(X)` of a space gives
  Tarski's interpretation, the coproduct `∪`, the product `Int(∩)` and
  implication `Int((X - U) ∪ V)`; section 19, Hyperdoctrines (e). Sort: in row
  (Hyperdoctrines (e)).
- The same, Example 4.2.6, p. 240: Kleene's realisability as a set-indexed
  preorder of non-standard predicates `(PN)^I`; section 19, Hyperdoctrines
  (f). Sort: row (Hyperdoctrines (f3)) added.
- Hyland, Johnstone and Pitts, "Tripos theory" (1980), Remark 1.3 (i), p. 207,
  and Remark 1.5, p. 210: preservation of implication is equivalent to either
  Frobenius reciprocity or its dual for `∀`; section 19, Hyperdoctrines (f).
  Sort: row (Hyperdoctrines (a3)) added.
- The same, Example 1.6 (ii), p. 211: a filter on a locale, and on any tripos,
  gives a new tripos; section 19, Hyperdoctrines (f). Sort: row
  (Hyperdoctrines (f4)) added.
- The same, Example 1.6 (iii), p. 211: maps with finite image into an infinite
  Heyting algebra form an indexed preorder with no generic predicate, so no
  tripos; section 19, Hyperdoctrines (f). Sort: row (Hyperdoctrines (f4))
  added.
- The same, Example 1.7, p. 211: realizability triposes over a partial
  applicative structure; section 19, Hyperdoctrines (f). Sort: row
  (Hyperdoctrines (f3)) added.
- UniMath at `5ed6c6b7`,
  `CategoryTheory/Hyperdoctrines/PartialEqRels/PERCategory.v`, lines 19-25:
  the category of partial setoids of the trivial hyperdoctrine on sets is not
  univalent; section 19, Hyperdoctrines (g2b2). Sort: dropped, a remark in
  UniMath's header, not proved there.
- The same, lines 25-29: the tripos-to-univalent-topos construction by the
  Rezk completion of the category of partial setoids, by the universal
  property of the tripos-to-topos construction, Theorem 3.6 of Pitts (2002),
  not read; section 19, Hyperdoctrines (g2h2). Sort: in row (Hyperdoctrines
  (g2h2)).
- UniMath at `5ed6c6b7`,
  `CategoryTheory/Hyperdoctrines/PartialEqRels/PERMonomorphisms.v`, lines
  19-23: subobjects of any partial setoid, with the requirements of Formulas
  (7) and (8) of Pitts (2002), Lemma 3.3, not read, vacuous for constant
  objects; section 19, Hyperdoctrines (g2e3b). Sort: row (Hyperdoctrines
  (g2e3c)) added.
- The same, lines 25-29: formulas and monomorphisms into a constant object
  form equivalent fibres, so the functor is a morphism of first-order
  hyperdoctrines; section 19, Hyperdoctrines (g2e3b). Sort: row
  (Hyperdoctrines (g2e3c)) added.
- UniMath at `5ed6c6b7`,
  `CategoryTheory/Hyperdoctrines/PartialEqRels/PERSubobjectClassifier.v`,
  lines 5-9: in a tripos the power object of the terminal object is a generic
  object `Ω`, whose terms represent propositions; section 19, Hyperdoctrines
  (g2f1). Sort: in row (Hyperdoctrines (g2f1)).
- UniMath at `5ed6c6b7`,
  `CategoryTheory/Hyperdoctrines/PartialEqRels/ExponentialPER.v`, lines 27-31:
  power objects of partial setoids constructed directly, as in Pitts (2002),
  not read, a route to the topos of a tripos other than exponentials; section
  19, Hyperdoctrines (g2h2). Sort: in row (Hyperdoctrines (g2h2)).
- UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/TriposToTopos.v`,
  lines 43-45: the tripos-to-topos construction is left biadjoint to the
  subobject hyperdoctrine of a topos, by Theorem 3.6 of Pitts, "Tripos Theory
  in Retrospect", not read; section 19, Hyperdoctrines (g2h2). Sort: row
  (Hyperdoctrines (g2h3)) added.
- The same, lines 47-52: `H`-valued sets for a Heyting algebra `H`, and
  realizability toposes, as instances of the construction; section 19,
  Hyperdoctrines (g2h2). Sort: row (Hyperdoctrines (g2h3)) added.
- UniMath at `5ed6c6b7`, `CategoryTheory/SubobjectClassifier/Operations.v`,
  lines 12-15: every topos has a strict initial object, since toposes have
  finite colimits and initial objects in a cartesian closed category are
  strict; section 19, Elementary toposes (c2). Sort: row (Elementary toposes
  (c2b)) added.
- The same, lines 21-25: every topos is regular, so the map `Ω + Ω -> Ω × Ω`
  has an epi-mono factorisation, which gives disjunction; section 19,
  Elementary toposes (c2). Sort: row (Elementary toposes (c2b)) added.
- Kirst and Peters, CSL 2023, LIPIcs 252, Fact 6, p. 30:5: reductions `H10 ⪯
  Q⊢` and `H10 ⪯ PA⊢`; section 19, Incompleteness and ordinal analysis (e4a).
  Sort: in row (Incompleteness and ordinal analysis (e4a2)).
- Kirst and Peters, CSL 2023, LIPIcs 252, Theorem 22, p. 30:9: if PA is
  complete, then `H10` is decidable; section 19, Incompleteness and ordinal
  analysis (e4a). Sort: in row (Incompleteness and ordinal analysis (e4a2)).
- The same, Fact 26, p. 30:10: `CTQ` for total functions, with the simpler
  capture `Q ⊢ ∀y′. φ(x, y′) ↔ y′ ≡ f x`; section 19, Incompleteness and
  ordinal analysis (c3). Sort: row (Incompleteness and ordinal analysis (c3b))
  added.
- The same, Theorem 28 (1), p. 30:11: every enumerable predicate over `ℕ` is
  weakly `Σ₁`-representable in Q; section 19, Incompleteness and ordinal
  analysis (c1). Sort: row (Incompleteness and ordinal analysis (c3b)) added.
- Forster, Kirst and Wehr, arXiv 2006.04399v2, Fact 7, p. 6: Markov's
  principle holds exactly when all enumerable predicates on discrete types are
  stable; section 19, Incompleteness and ordinal analysis (a). Sort: row
  (Incompleteness and ordinal analysis (a2)) added.
- Castéran et al., *Hydras & Co.*, 19 February 2024, section 4.1.6, p. 79:
  `compare` as a three-valued comparison reflecting `lt` (`Comparable lt
  compare`), and `lt` a strict total order; section 19, Incompleteness and
  ordinal analysis (d). Sort: present, Logic/CantorArith (`cnf_trichotomy`,
  `cnf_lt_asym`).
- The same, section 4.1.7, p. 81: `LE`, the non-strict order restricted to
  normal forms, and `plus_is_zero` for terms in normal form; section 19,
  Incompleteness and ordinal analysis (d), (f1). Sort: dropped, `LE` is
  `CantorArith`'s `cnf_le` on normal forms and `plus_is_zero` a case analysis
  of `cnf_add`; trivial.
- The same, section 4.2.1.2, p. 88: `Acc_strong_stronger`, a normal term
  strongly accessible is accessible, through `α < ω^α`; section 19,
  Incompleteness and ordinal analysis (d). Sort: dropped, a step of the
  well-foundedness proof, which is `CantorWellFounded`'s
  `iswellfounded_cnf_LT`.
- Larchey-Wendling and Forster, arXiv 2003.04604v5, Lemma 10.1, p. 35:24: the
  relational semantics agrees with the cost-aware big-step semantics of Figure
  3; section 19, Incompleteness and ordinal analysis (e1). Sort: present,
  Logic/MuRecursiveEval (`mu_eval_sound`, `mu_eval_complete`).
- Kirst and Peters, CSL 2023, LIPIcs 252, remark after Lemma 32, p. 30:12: Q
  does not recognise addition as commutative, so both bounded forms are
  needed; section 19, Incompleteness and ordinal analysis (e3b2a). Sort:
  dropped, a remark stated without proof.
- Kirst and Hermes, J. Autom. Reason. 67:13 (2023), Theorem 26, p. 11: `H10`
  reduces to `Q′`, `Q` and `PA`; section 19, Incompleteness and ordinal
  analysis (e4a). Sort: in row (Incompleteness and ordinal analysis (e4a2)).
- The same, Theorem 27, p. 11: assuming `LEM`, completeness of any extension
  of `Q′` satisfied by ℕ decides the halting problem; section 19,
  Incompleteness and ordinal analysis (e4a). Sort: in row (Incompleteness and
  ordinal analysis (e4a2)).
- The same, Fact 28, p. 11: `H10` reduces to any axiomatisation satisfied by
  ℕ; section 19, Incompleteness and ordinal analysis (e4a). Sort: in row
  (Incompleteness and ordinal analysis (e4a2)).
- The same, remarks, p. 12: `Q′` is incomplete under `LEM` by ℕ and the
  trivial model, and `∀x. Sx ≠ x` is independent in `Q`, violated by ℕ with a
  maximal number added; section 19, Incompleteness and ordinal analysis (e4a).
  Sort: row (Incompleteness and ordinal analysis (e4a3)) added.
- Larchey-Wendling and Forster, arXiv 2003.04604v5, proof of Theorem 4.3, p.
  35:13: the equation's size is linear in the length of the list, and its
  degree is less than 4; section 19, Incompleteness and ordinal analysis
  (e4b2). Sort: dropped, a remark on the size of the construction, which no
  statement of the library measures.
- Mathlib `NumberTheory/PellMatiyasevic` at `56a005855ea1`, `eq_of_xn_modEq`,
  line 699: for `i, j ≤ 2n`, with an exceptional case at `a = 2`, `n = 1`,
  `x_i ≡ x_j` modulo `x_n` gives `i = j`; section 19, Incompleteness and
  ordinal analysis (e4c3). Sort: in row (Incompleteness and ordinal analysis
  (e4c3)).
- The same, `eq_pellZd`, line 312: every Pell element of `ℤ√d` that is at
  least `1` is a power of `a + √d`; section 19, Incompleteness and ordinal
  analysis (e4c1). Sort: in row (Incompleteness and ordinal analysis (e4c1)).
- Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.1, p. 35:15: for
  the sequence `α_b`, `n = α₂(n) ≡ α_b(n)` modulo `b − 2`, `α_b(k) ∣ α_b(m) ↔
  k ∣ m` and `α_b(k)² ∣ α_b(m) ↔ kα_b(k) ∣ m`; section 19, Incompleteness and
  ordinal analysis (e4c2). Sort: in row (Incompleteness and ordinal analysis
  (e4c2)).
- Larchey-Wendling and Forster, arXiv 2003.04604v5, remark after Definition
  B.3, p. 35:38: the order `a ≼ b` does not depend on which base-2
  representations are taken, trailing zeros included; section 19,
  Incompleteness and ordinal analysis (e4d1). Sort: dropped, a remark on a
  definition.
- The same, Appendix C, p. 35:38: any power of 2 greater than `2^(2q+1)`
  serves as the base; section 19, Incompleteness and ordinal analysis (e4d3c).
  Sort: row (Incompleteness and ordinal analysis (e4d3c2)) added.
- The same, Appendix C, p. 35:39: `&` commutes with the digit by digit OR, and
  OR is `+` when the binary digits do not overlap; section 19, Incompleteness
  and ordinal analysis (e4d3a). Sort: row (Incompleteness and ordinal analysis
  (e4d3a2)) added.
- The same, Appendix C, p. 35:40: with Matiyasevich's `r = 2^(2q)` the digit
  `bᵢcⱼ + bⱼcᵢ = 2^(2q+1) − 2^(q+2) + 2` overflows for `q > 1` when all four
  are `2^q − 1`; section 19, Incompleteness and ordinal analysis (e4d3c).
  Sort: row (Incompleteness and ordinal analysis (e4d3c2)) added.
- Larchey-Wendling and Forster, arXiv 2003.04604v5, note 10, p. 35:11: the
  constraint `u = v` is redundant, replaced by `z = 0` and `u = z + v` for a
  fresh `z`; section 19, Incompleteness and ordinal analysis (e4d4a). Sort:
  dropped, a remark; `DioElem`'s `dcstr` keeps the constraint as `dc_eq`.
- The same, note 11, p. 35:11: proving Theorem 3.1 directly renames
  existential variables and can blow up the number of constraints
  exponentially; section 19, Incompleteness and ordinal analysis (e4d4a).
  Sort: dropped, a remark on a proof's cost.
- The same, note 18, p. 35:18: no FRACTRAN program can stop when it contains a
  fraction with an integer value such as `2/1`; section 19, Incompleteness and
  ordinal analysis (e4e2). Sort: dropped, `1` divides every number, so
  `Fractran`'s `fr_stop_cons_iff` fails for it; a trivial restatement.
- The same, Theorem 7.4, p. 35:20: the reduction chain Halt to PCP to MM to
  FRACTRAN to DIO FORM to DIO ELEM to DIO SINGLE to H10, so H10 is
  undecidable; section 19, Incompleteness and ordinal analysis (e4e2). Sort:
  row (Incompleteness and ordinal analysis (e4e6)) added.
- The same, section 6.1, p. 35:17: the more specific halting problem `MM0`, a
  run from `(1, v)` ending at `(0, 0)`, also undecidable; section 19,
  Incompleteness and ordinal analysis (e4e3). Sort: row (Incompleteness and
  ordinal analysis (e4e6)) added.
- The same, p. 35:18 and note 17: without spare registers the empty predicate
  is not MM-recognisable, since a machine on large register values runs off
  its last instruction; section 19, Incompleteness and ordinal analysis
  (e4e3). Sort: dropped, a remark motivating the spare registers of `Minsky`'s
  `mm_recognisable`.
- The same, Corollary 6.4, p. 35:19: Halt reduces to FRACTRAN; section 19,
  Incompleteness and ordinal analysis (e4e4b). Sort: row (Incompleteness and
  ordinal analysis (e4e6)) added.
- The same, Corollary 10.6, p. 35:26: µ-rec reduces to MM, the halting problem
  of µ-recursive algorithms to that of Minsky machines; section 19,
  Incompleteness and ordinal analysis (e4f7). Sort: present, Logic/MuCompiler
  (`mu_recognisable`).
- Kirst and Peters, CSL 2023, LIPIcs 252, p. 30:13, after Fact 34: the authors
  expect that `CTQ` implies `EPFµ`, by the proof of Fact 25 done for
  µ-recursive functions, stated as an expectation and not proved; section 19,
  Incompleteness and ordinal analysis (e5c). Sort: dropped, an expectation,
  not proved.
- Bryce and Goré, arXiv 2603.00487v1, Theorem 4, p. 10: strong induction over
  ordinals in normal form; section 19, Incompleteness and ordinal analysis
  (f1). Sort: present, Logic/CantorWellFounded (`iswellfounded_cnf_LT`).
- The same, p. 10: predecessor and multiplication on notations, closed under
  normal forms; section 19, Incompleteness and ordinal analysis (f1). Sort:
  row (Incompleteness and ordinal analysis (f1b)) added.
- The same, Lemma 5, p. 14: a formula `((C ∨ A) ∨ B)` is a theorem of `PA_ω`
  iff `(C ∨ (A ∨ B))` is; section 19, Incompleteness and ordinal analysis
  (f2). Sort: row (Incompleteness and ordinal analysis (f2b)) added.
- The same, Lemma 6, p. 14: the height of a derivation in `PA_ω` is in normal
  form; section 19, Incompleteness and ordinal analysis (f2). Sort: dropped,
  an invariant of the source's encoding of heights, not a statement about what
  `PA_ω` derives.
- Bryce and Goré, arXiv 2603.00487v1, Theorem 10, p. 20: a closed theorem of
  PA derivable in `PA_ω` at some height and degree; section 19, Incompleteness
  and ordinal analysis (f5b2). Sort: in row (Incompleteness and ordinal
  analysis (f6b)).
- The same, Example 13, p. 33: the Hilbert axiom `A → (B → A)` derived in
  `PA_ω` from excluded middle by weakening and exchange; section 19,
  Incompleteness and ordinal analysis (f5b1). Sort: dropped, an instance of
  `PAOmegaEmbed`'s `pw_embed_closed`, `nd` deriving `A → (B → A)`.

Forster, Kirst and Wehr, arXiv 2006.04399v2, section 4, pp. 23-25 (batch 124):

- Lemma 67, p. 23: a preorder Heyting algebra is `⊓`-`⊔`-distributive up to `≡`, and a complete one `⊓`-`⨆`-distributive; section 19, Propositional and first-order logic (b).
- Fact 68, p. 23: every Heyting algebra embeds into a complete one (the MacNeille completion), preserving `0`, `⇒`, `⊓` and `⊔` up to `≡`; section 19, Propositional and first-order logic (b2).
- The definition before Fact 75, p. 25: a Heyting algebra is Boolean when `(x ⇒ y) ⇒ x ≤ x`, equivalent to complements in the quotient; section 19, Propositional and first-order logic (b).

Ferreira and Oliva, arXiv 1101.5442v1, pp. 22-24, and Abramsky and
Tzevelekos, arXiv 1102.1313v1, p. 70 (batch 164):

- Ferreira and Oliva, p. 22: Kuroda's translation (`¬¬` before the formula and after each `∀`), with `CL ⊢ A` iff `IL ⊢ A^Ku`; section 19, Negative translations.
- The same, p. 22: Krivine's (Streicher–Reus) translation `A^Kr :≡ ¬A_Kr`, with `CL ⊢ A` iff `IL ⊢ A^Kr`; section 19, Negative translations.
- The same, p. 22: the Kolmogorov, Gödel-Gentzen, Kuroda and Krivine translations are pairwise intuitionistically equivalent; section 19, Negative translations.
- The same, p. 22: Gödel's implication clause, `¬(A^GG ∧ ¬B^GG) ↔ ¬¬(A^GG → B^GG)` intuitionistically; section 19, Negative translations.
- The same, Lemma 1 (5)-(8), (10), (12)-(16), p. 23: the other intuitionistic equivalences, such as `¬¬(¬A ∧ ¬B) ↔ ¬(A ∨ B)` and `¬∃x¬¬A ↔ ∀x¬A`; section 19, Negative translations.
- The same, Lemma 1 (17)-(22), p. 23: equivalences that hold classically but not intuitionistically, such as `¬¬∀x¬¬A ↔ ¬¬∀xA`; section 19, Kripke semantics (each needs a countermodel).
- The same, Definitions 1-2, p. 24: modular negative translations and the relation `∼` between them, with Krivine's translation an instance; section 19, Negative translations.
- Abramsky and Tzevelekos, section 1.6.6, p. 70: in a general cartesian closed category, `⟦t⟧ = ⟦u⟧` does not imply `t =λ u`; section 19, Proofs as morphisms (d2).

Forster, Kirst and Wehr, arXiv 2006.04399v2, pp. 5-13 and 19-26 (batch 164):

- Lemma 16, p. 10: in the `→, ∀` fragment, a closed `T` and `φ` have a classical model and `ρ` with `M ⊨ρ T`, and `M ⊨ρ φ` implying `T ⊢c φ` (the extension with `φ⊥ := φ`); section 19, Tarski semantics (b3b).
- Corollary 17, p. 10: in the `→, ∀` fragment, `Γ ⊨ φ` implies `Γ ⊢c φ` for closed `Γ` and `φ`, constructively for standard models; section 19, Tarski semantics (b4).
- Theorem 15 (2)-(3), p. 10: `MP` gives completeness of `T ⊢c φ` for enumerable `T`, `EM` for arbitrary `T`; section 19, Tarski semantics (c2).
- Definition 20 and Lemma 21's first clause, p. 11: the de Morgan translation into the `→, ∀, ⊥` fragment, with `Γ ⊢c φ` iff `Γ ⊢c φᴹ`; section 19, Tarski semantics (c).
- Fact 25, p. 12: if `M ⊨ρ φ` iff `M ⊨*ρ φᴹ` for all signatures, models and `ρ`, then `EM`; section 19, Tarski semantics (c).
- Definition 27 and Lemma 28, p. 13: decidable and omniscient models; non-empty omniscient models are decidable, and decidable models with a finite domain omniscient; section 19, Tarski semantics (c).
- Corollary 58, p. 21: `MP` implies `MP_L`; section 19, Kripke semantics (e).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Logic/Syntax.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definitions 1-2, pp. 4-5, text, 2026-11-07 | scoped where theirs is unscoped, named; the substitution laws are original |
| `theories/Logic/ContextIncl.v` | matches | none | cites no work |
| `theories/Logic/Fragments.v` | matches | none | cites no work |
| `theories/Logic/NaturalDeduction.v` | differs, says so | the same, Definition 90, p. 37, text, Definition 91, p. 38, rendered, the quantifier rules and Lemma 3, p. 5, text | one inductive with a mode for their two systems, and scoped formulas, named |
| `theories/Logic/SequentG3.v` | differs, says so | Pfenning, 15-317 Lecture 9 (3 October 2017), the summary, p. L9.9, and Lecture 10 (5 October 2017), Theorem 4, p. L10.9, text | identity on atoms only and `⊤` as `⊥ → ⊥`, named; the quantifier rules are original, as the header says |
| `theories/Logic/G3Structural.v` | overstated, reworded | Pfenning, Lecture 9, Theorems 4-5, p. L9.7, rendered 2026-11-07 | the theorems say "with a structurally identical deduction"; `g3i_weaken` and `g3i_contract` give derivability only, and the header cited them unqualified. It says so now; the structural form is absent row (a2) |
| `theories/Logic/CutAdmissible.v` | differs, says so | Pfenning, Lecture 10, Theorems 1 and 2, pp. L10.2 and L10.6, text | first-order where the notes are propositional, and no derivation height, named |
| `theories/Logic/G3Properties.v` | differs, says so | Pfenning, Lecture 9, section 3 and Theorems 1-3, p. L9.6, text | Theorem 3's "for arbitrary A" at an atom, and the existence property original, named |
| `theories/Logic/NormalDeduction.v` | differs, says so | the same, section 2, pp. L9.2-L9.5, and footnote 1, p. L9.5, text | `↓↑` only at atoms, the footnote's stricter version, named; the quantifier rules are original |
| `theories/Logic/NormalForm.v` | matches | the same, section 2, pp. L9.2-L9.5, text | the notes read the correspondence off the rules; the proofs both ways are original, as the header says |
| `theories/Logic/ClassicalG3.v` | differs, says so | the same, section 5, p. L9.10, text | the notes' one paragraph written out, identity at atoms, named |
| `theories/Logic/ClassicalCut.v` | matches | the same, section 5, p. L9.10, and Lecture 10, Theorem 1, p. L10.2, text | the notes state no classical cut; the statement and proof are original, as the header says |
| `theories/Logic/ClassicalNd.v` | matches | the same, section 5, p. L9.10, text, and Lecture 10, Theorem 2, p. L10.6, text | the notes state no translation; both are original, as the header says |
| `theories/Logic/KripkeModel.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definition 43, p. 17, text, 2026-11-07 | one domain and `∀` at the same world, named; the fragment added to the header |
| `theories/Logic/KripkeSound.v` | differs, says so | the same, Definition 43, Fact 44, p. 17, text | the whole language over expanding domains, named; the header now says the paper's exploding is `K ⊩ ⊥ → φ` and that it gives no countermodel |
| `theories/Logic/UniversalModel.v` | overstated, reworded | the same, Definition 46, p. 18, text, Corollary 48, p. 19, rendered | proves only that the model is exploding; the equivalence is the new absent row Kripke semantics (b2) |
| `theories/Logic/KripkeComplete.v` | overstated, reworded | the same, Lemma 47, p. 18, text, Fact 49, Lemma 50, p. 19, rendered | cited Fact 49 whole; proves (1) only, the header now says so; (2) is in Kripke semantics (b2); Lemma 50's form named |
| `theories/Logic/HenkinSig.v` | differs, says so | the same, proof of Lemma 11, p. 8, rendered, p. 9, text | constants for the paper's fresh variables, named; the proof's pages corrected to 8-9 |
| `theories/Logic/HenkinNd.v` | differs, says so | the same, Lemma 11, step b, p. 8, rendered | constants and `ϕ⊥ := ⊥`, named |
| `theories/Logic/FormEnum.v` | overstated, reworded | the same, Fact 6, p. 6, and proof of Lemma 11, p. 8, rendered | p. 6 has no statement for an enumerable signature; the file proves part of Fact 6, now named, over merely countable symbols; the rest is in `FormDec` and `NdEnum` |
| `theories/Logic/HenkinEnum.v` | differs, says so | the same, proof of Lemma 11, p. 8, rendered | quoted exactly; constants, named, and the whole language in scope 1 for `F*`, added to the header |
| `theories/Logic/ProductLambda.v` | differs, says so | Abramsky and Tzevelekos, arXiv 1102.1313v1, Definition 89 and Table 1.5, p. 63, text, 2026-11-08 | `⊤` added and de Bruijn lists for contexts, named |
| `theories/Logic/ProductLambdaSubst.v` | wrong result or page | the same, Table 1.5, p. 63, text, Exercise 91, pp. 63-64, p. 64 rendered | Exercise 91's rules are on p. 64; corrected |
| `theories/Logic/ProductInterp.v` | differs, says so | the same, Definition 96, p. 67, Proposition 97, Definition 98, Proposition 99, pp. 68-69, text | the empty context and the unit type, named; the file's substitution goes between any two contexts, as the ledger says |
| `theories/Logic/ProductSound.v` | differs, says so | the same, pp. 68 and 70, text | the unit η added with `⊤`, named |
| `theories/Logic/ProductTermModel.v` | differs, says so | the same, Definition 102, Propositions 103-105, pp. 71-72, text | `⊤` as the terminal object for the paper's extra `1`, named |
| `theories/Logic/ProductComplete.v` | differs, says so | the same, p. 72, text | the header now says the paper's equivalence is read in the term model and the theorems quantify over every category; the term-model statement is the new absent row Proofs as morphisms (d2b) |
| `theories/Logic/ProductHeyting.v` | differs, says so | the same, the example after Definition 78, p. 55, text | Heyting algebras for the paper's Boolean algebras, named |
| `theories/Logic/Subobject.v` | overstated, reworded | UniMath at `5ed6c6b7`, `CategoryTheory/Subobjects.v`, lines 57-106, 179-200; Jacobs, *Categorical Logic and Type Theory* (1999), pp. 43, 184, rendered, 2026-11-08 | header credited `make_z_iso_in_Subobjectscategory`, which goes from an isomorphism of domains to one of subobjects; `sub_equiv_iso` goes the other way, now said; new absent row Subobjects and regular logic (a2) |
| `theories/Logic/SubobjectPullback.v` | differs, says so | UniMath as above, lines 86, 300-314; Jacobs pp. 43, 81, rendered | quoted exactly; preorder for the quotient, named |
| `theories/Logic/SubobjectImage.v` | differs, says so | Jacobs, Definition 4.4.2 (i), p. 257, Example 4.4.3, p. 258, rendered | quoted exactly; images chosen, added to the header |
| `theories/Logic/SubobjectExists.v` | differs, says so | the same, Observation 4.4.1, p. 256, Theorem 4.4.4, proof of (i) ⇒ (iii), pp. 258-259, rendered | quoted exactly; the monic case needs images here; Observation 4.4.1 without images is the new absent row (b1b) |
| `theories/Logic/SubobjectStable.v` | differs, says so | the same, Definition 4.4.2 (ii), p. 257, Theorem 4.4.4's proof, pp. 258-259, rendered | quoted exactly; chosen pullbacks and the direct Frobenius, named |
| `theories/Logic/RegularCategory.v` | overstated, reworded | the same, Definition 4.4.2 (iii), p. 257, Theorem 4.4.4 and proof, pp. 258-259, rendered | header cited (i) ⇔ (iii); the file has (i) ⇒ (iii) and the stability step of (iii) ⇒ (i), with images a hypothesis, and the book builds them from the adjoints; the rest is the new absent row (b2a2) |
| `theories/Categories/Coequalizer.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/Limits/Coequalizers.v`, lines 25-37, 116-141, 2026-11-08 | the equation as part of `IsCoequalizer` rather than a parameter, added to the header; `IsCoequalizer` is otherwise upstream's |
| `theories/Logic/RegularEpi.v` | differs, says so | UniMath as above, `RegularAndExact/RegularEpi.v`, lines 34-40, 120, 193-200, `RegularEpiFacts.v`, line 219 | the regular epi on the other side of the chosen pullback, added; the rest named already |
| `theories/Logic/RegularImage.v` | wrong result or page | UniMath as above, `RegularCategory.v`, lines 347-371, 467-493; Jacobs, Definition 4.4.2, p. 257, rendered | header named `regular_epi_mono_factorization`, which upstream does not declare; corrected to `regular_category_epi_mono_factorization`; page `pp. 257` corrected to `p. 257` |
| `theories/Logic/KernelPair.v` | differs, says so | UniMath as above, `RegularCategory.v`, lines 109-135, 307-330 | the stability hypothesis on chosen pullbacks only, named |
| `theories/Logic/KernelPairImage.v` | wrong result or page | the same, lines 43-49, 61-72, 345-371, 439 | header named `regular_epi_mono_factorization`, which upstream does not declare; corrected to `regular_epi_mono_factorization_image` |
| `theories/Logic/RegularSyntax.v` | differs, says so | Butz, BRICS LS-98-2 (1998), section 3, (T1)-(F4), p. 12, rendered, 2026-11-08 | single-sorted, no constants, no names for variables, named; the many-sorted language is the new absent row (c1b) |
| `theories/Logic/RegularCalculus.v` | differs, says so | the same, section 4, rules 1.1-3.5, pp. 19-20, rendered; Lemma 4.2, p. 22, text | contexts as scopes and `rd_frob` named; ledger note 32 said Frobenius was not among the rules, stale since `rd_frob` was added; corrected |
| `theories/Logic/FinitePowers.v` | differs, says so | Butz, BRICS LS-98-2 (1998), Remark 3.1, p. 12, rendered, 2026-11-08 | products bracketed from the left as he has them; chosen pullbacks for chosen products, named already |
| `theories/Logic/ExtensionSquare.v` | differs, says so | the same, Lemma 2.9, p. 10, proof of Lemma 3.3, pp. 14-15, rendered | Butz's square has `h` a projection, added; the map from the chosen pullback, named already |
| `theories/Logic/TermInterp.v` | wrong result or page | the same, (T1)-(T3), p. 13, Lemmas 3.3, p. 14, and 3.4, p. 15, rendered | "the term case of Lemma 3.4 (pp. 14-15)" corrected to the term cases of Lemmas 3.3 (p. 14) and 3.4 (p. 15); one sort and constants named |
| `theories/Logic/RegularSemantics.v` | wrong result or page | the same, (T1)-(F4), p. 13, Lemmas 3.3-3.4 and proofs, pp. 14-16, rendered | Lemma 3.4's proof ends on p. 16, corrected from pp. 14-15; one sort, constants and the substitutability condition named; the many-sorted interpretation is the new absent row (c3b) |
| `theories/Logic/RegularSoundness.v` | differs, says so | the same, Lemma 4.1 and proof, pp. 20-21, rendered | misprint and equaliser named already; one sort, axioms with a scope and the extra rule `rd_frob` added |
| `theories/Logic/RegularDerived.v` | differs, says so | the same, Lemma 4.2, p. 22, rendered; Jacobs (1999), Fig. 4.1, p. 225, rendered | clause (i) for a block in Butz, one variable here, and `rd_frob` from Jacobs's side context `Ξ`, added |
| `theories/Hierarchy/FinBlocks.v` | matches | none | cites no work |
| `theories/Logic/RegularBlock.v` | differs, says so | Butz, BRICS LS-98-2 (1998), section 6, pp. 26-27, rendered, 2026-11-08 | one variable at a time, named already |
| `theories/Logic/RegularFunctional.v` | differs, says so | the same, p. 26, rendered | quoted exactly; data in a record and `ȳ₂` innermost, named already |
| `theories/Logic/RegularCompose.v` | differs, says so | the same, p. 26, rendered | the printed composite has `x̄` and `ȳ` exchanged, in the ledger's note and now in the header |
| `theories/Logic/RegularLaws.v` | wrong result or page | the same, p. 26, rendered | the sentence quoted is on p. 26; `pp. 26-27` corrected |
| `theories/Logic/RegularSynCat.v` | differs, says so | the same, pp. 26-27, rendered | objects kept as formulas named already; the remark on p. 27 and the context a length added; the quotient of objects is the new absent row (d2c2) |
| `theories/Logic/RegularTerminal.v` | matches | the same, Lemma 6.1 (i) and proof, pp. 26-27, rendered | both quotations exact |
| `theories/Logic/RegularProduct.v` | differs, says so | the same, Lemma 6.1 (ii) and proof, pp. 27-28, rendered | `π₁` and `μ` exact; uniqueness by another route, named already |
| `theories/Logic/RegularPullback.v` | differs, says so | Butz, BRICS LS-98-2 (1998), Lemma 6.1 (iv), p. 27, the remark closing its proof, p. 28, and Exercise E.2, p. 33, rendered, 2026-11-08 | mere derivations named already; "leaves the proof to the reader" replaced: he says it follows from products and equalisers, and this proof is direct |
| `theories/Logic/RegularEqualizer.v` | differs, says so | the same, Lemma 6.1 (iii), p. 27, and Exercise E.10, pp. 28, 33, rendered | he prints `ε` with `γ` twice; read with `γ'` second, now named in the header, ledger row and note 36 |
| `theories/Logic/RegularMonic.v` | differs, says so | the same, Lemma 6.2 (i), (iii), p. 28, and Exercise E.11, p. 33, rendered | mere derivation named already; his (iii) printed as "monomorphism iff" now named as read: an arrow iff `p ⊢ q`, then monic |
| `theories/Logic/RegularCover.v` | matches | the same, Lemma 6.2 (ii), p. 28, and Exercise E.11, p. 33, rendered | derivations for the exercise; Exercise E.11 now named |
| `theories/Logic/RegularCoverEpi.v` | differs, says so | the same | mere derivation named already; Exercise E.11 now named |
| `theories/Logic/RegularPbStable.v` | differs, says so | Butz, BRICS LS-98-2 (1998), Proposition 6.3 and proof, p. 29, rendered, 2026-11-08 | every pullback square and the elimination order named already; `φ` and `γ` exchanged from his, now named |
| `theories/Logic/RegularMere.v` | matches | none | cites no work |
| `theories/Logic/RegularSynRegular.v` | differs, says so | the same, Proposition 6.3, p. 29, Definition 2.2, p. 3, and the Prologue, p. 1, rendered | a property with a choice as hypothesis named already; factorisations in place of Definition 2.2's coequalisers of kernel pairs now named; the coequalisers are the new absent row (d4c) |
| `theories/Logic/RegularTuples.v` | differs, says so | the same, section 6, p. 29, rendered | `{x \| ⊤}` for `{x \| x = x}` named already |
| `theories/Logic/RegularGenericPower.v` | differs, says so | the same | chosen products replaced by a comparison, named already |
| `theories/Logic/RegularGeneric.v` | differs, says so | the same, and Exercise E.12, p. 34, rendered | structure over any regular structure named already; constants as arity 0 and Exercise E.12 now named |
| `theories/Logic/RegularInclFactor.v` | matches | the same | quotation exact; "an easy induction" exact |
| `theories/Logic/RegularGenericForm.v` | differs, says so | the same | equality as factoring the same arrows named already |
| `theories/Logic/RegularGenericExists.v` | differs, says so | the same | equality in the preorder of subobjects named already |
| `theories/Logic/RegularCompleteness.v` | differs, says so | the same, Proposition 6.4 and the paragraph before it, p. 30, rendered | the regular structure on R(T) a hypothesis and the derivation merely, named already; the unconditional form is the new absent row (d5e) |
| `theories/Logic/CoherentCategory.v` | differs, says so | Jacobs, *Categorical Logic and Type Theory* (Elsevier, 1999), Definition 4.5.1, Theorem 4.5.3 and proof, pp. 266-267, rendered, 2026-11-08 | chosen joins in a preorder and the first half of the proof named already; the unproved converse now named and the new absent row (e1d) |
| `theories/Logic/HSetCoherent.v` | differs, says so | the same, Lemma 4.5.2, p. 266, and Example 4.5.6 (i), p. 268, rendered | truncated union named already; Lemma 4.5.2 only for sets and no Boolean argument now named; the general lemma is the new absent row (e1c) |
| `theories/Logic/CoherentSyntax.v` | differs, says so | the same, pp. 223 and 227, rendered | quotation exact; one sort and scopes named already; the many-typed language is the new absent row (e2d) |
| `theories/Logic/CoherentCalculus.v` | differs, says so | the same, Fig. 4.1, p. 225, rendered | one formula each side and `cd_distr` for Fig. 4.1's context `Θ` named already |
| `theories/Logic/CoherentSemantics.v` | differs, says so | the same, Theorem 4.5.3 and proof, pp. 266-267, rendered; section 4.3's heading, p. 246, text; Butz as for `Logic/RegularSemantics` | the theorem states only the fibred structure; that it does not mention formulas, and section 4.3's functorial interpretation, now named |
| `theories/Logic/CoherentSoundness.v` | differs, says so | the same, Theorem 4.5.3 and proof; Butz as for `Logic/RegularSoundness` | the sources prove ingredients only, Butz's soundness regular and Jacobs's theorem the structure, named already |
| `theories/Logic/HeytingCategory.v` | differs, says so | Jacobs, *Categorical Logic and Type Theory* (Elsevier, 1999), Definition 4.5.4, Theorem 4.5.5 and proof, pp. 267-268, rendered, 2026-11-08 | chosen `Π_u` in a preorder and Beck-Chevalley by the transposed square named already; the unproved converse now named and the new absent row (e3f) |
| `theories/Logic/HSetHeyting.v` | differs, says so | the same, Example 4.5.6 (i), p. 268, rendered | quotation of `Π` exact; `∀_u` along any function named already |
| `theories/Logic/FirstOrderSyntax.v` | differs, says so | the same, pp. 223 and 225, rendered; p. 224, text | one sort and scopes named already; Jacobs's `¬φ` is defined as `φ ⊃ ⊥` (p. 224), so no connective is lost; the many-typed language is the new absent row (e3g) |
| `theories/Logic/FirstOrderCalculus.v` | differs, says so | the same, Fig. 4.1, p. 225, and Lemma 4.1.8, p. 230, rendered | `[∀]`-mate quotation exact; one formula each side named already |
| `theories/Logic/FirstOrderSemantics.v` | differs, says so | the same, Theorem 4.5.5 and proof, pp. 267-268, rendered; section 4.3's heading, p. 246, text | the theorem states only the fibred structure; that it does not mention formulas, and section 4.3's functorial interpretation, now named |
| `theories/Logic/FirstOrderSoundness.v` | differs, says so | the same, Lemma 4.3.3, p. 249, Definition 4.3.2, p. 249, rendered | Lemma 4.3.3 is for a model that is a morphism of fibrations and has no proof, now named; the structure model and the induction named |
| `theories/Logic/HeytingPreorder.v` | matches | Jacobs, *Categorical Logic and Type Theory* (Elsevier, 1999), Definition 4.2.1, p. 233, rendered, 2026-11-08 | finite products, coproducts and exponents in each preorder fibre |
| `theories/Logic/Hyperdoctrine.v` | differs, says so | the same, Definition 4.2.1 (iii), p. 233, Definition 1.9.1, pp. 94-95, Definition 3.4.1, pp. 190-191, rendered | indexed form, chosen products, derived Frobenius and halves of each law named already; no terminal object now named and the Beck-Chevalley definitions cited; the remainder is the new absent row (a2) |
| `theories/Logic/HyperdoctrineLaws.v` | differs, says so | the same, Definition 4.2.1, p. 233, Lemma 1.9.12, p. 102, rendered; Exercise 3.4.2 (i), p. 199, text | the derivation of Frobenius from exponents is Jacobs's own Lemma 1.9.12, credited only to UniMath before, now cited; that it is the half of an isomorphism now named |
| `theories/Logic/PowersetHyperdoctrine.v` | differs, says so | the same, Example 4.2.3, pp. 235-236, rendered | quotations exact; `HProp`-valued fibres named already; the base, which Jacobs takes to be the sorts of a model, now named in the header; the model's fibration is the new absent row (b2) |
| `theories/Logic/SubobjectHyperdoctrine.v` | differs, says so | the same, Theorem 4.4.4, p. 258, Theorem 4.5.5 and proof, pp. 267-268, rendered | chosen binary products and the form of equality named already; only the first half of the proof, and the unproved converse, now named; the converse is row (e3f) |
| `theories/Logic/HyperdoctrineSemantics.v` | differs, says so | Jacobs, *Categorical Logic and Type Theory* (Elsevier, 1999), section 4.3, pp. 246-248, Notation 3.4.2, p. 191, rendered, 2026-11-08 | one sort and equality over the terminal object named already; the interpretation of `⊥`, `∨`, `⊃`, `∀` is on p. 248, now cited |
| `theories/Logic/HyperdoctrineSoundness.v` | differs, says so | the same, Lemma 4.3.3 and Definition 4.3.2, p. 249, rendered | Lemma 4.3.3 is for a model that is a morphism of fibrations and has no proof, now named in the header; the morphism form is the new absent row (d3) |
| `theories/Logic/FamilyHyperdoctrine.v` | differs, says so | the same, Example 4.2.5, pp. 239-240, Example 3.4.4 (iii), p. 194, rendered | a complete Heyting algebra with `inf` for a frame named already; equality as a join over paths, where Jacobs splits on `j = j'`, now named in the header |
| `theories/Logic/Tripos.v` | differs, says so | Hyland, Johnstone and Pitts, "Tripos theory", Math. Proc. Camb. Phil. Soc. 88 (1980), Definition 1.2 and Remark 1.3 (ii), p. 207, rendered, 2026-11-08, from the authors' copy | power objects as the definition, the base and the variable last named already; Definition 1.2's quantifiers along every map and Beck along every pullback now named, the remainder is the new absent row (f2); Pitts (2002) not read, named already |
| `theories/Logic/GenericPredicate.v` | differs, says so | the same, Definition 1.2 (iii) and Remark 1.3 (ii), p. 207, rendered | code chosen as there, quotation of `∈_I` exact; the base and the exponentials named already |
| `theories/Logic/SetTripos.v` | differs, says so | the same, Example 1.6 (i), pp. 210-211, rendered | locale as a set-valued complete Heyting algebra and univalence for `HProp` named already; quantifiers only along projections now named |
| `theories/Logic/PartialSetoid.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/PERs.v`, lines 1-34, 61-87, 107-114, 163-172, 338-364, 575-587, 622-626, 706-720, 2026-11-08; `Hyperdoctrine.v`, lines 76-100 | axioms at generic elements, relations as predicates, `hd_eqm` for equality, Pitts unread, all named already; UniMath's base (terminal object and binary products) and poset fibres now named |
| `theories/Logic/PartialSetoidMorphism.v` | differs, says so | the same, `PERMorphisms.v`, lines 1-40, 55-132 | the five laws, in order; internal language for reindexing named; Pitts and van Oosten unread named; no remainder |
| `theories/Logic/PartialSetoidCompose.v` | differs, says so | the same, `PERCategory.v`, lines 51-57, 178-183 | the identity and composite formulas as upstream's; laws at every context and originals named |
| `theories/Logic/PartialSetoidCategory.v` | differs, says so | the same, `PERCategory.v`, lines 1-32, 399-419 | hom-sets as a quotient of morphisms, with preorder fibres for posets, and one inclusion per law, named already |
| `theories/Logic/PartialSetoidTerminal.v` | differs, says so | the same, `PERTerminal.v`, lines 32-37, 136-140, 168-173 | the formula as upstream's; uniqueness as one inclusion named already; ledger note 87's "not ported" for section 4 stale, corrected to row (g2e1) |
| `theories/Logic/PartialSetoidProduct.v` | differs, says so | the same, `PERBinProducts.v`, lines 1-30, 71-76, 223-228, 383-388, 539-544, 676-677 | formulas as upstream's; equations as one inclusion and eta for uniqueness named already; header and ledger note 88's "not ported" for section 6 stale, corrected to `Logic/PartialSetoidConstant` |
| `theories/Logic/PartialSetoidEqualizer.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/PEREqualizers.v`, lines 1-20, 46-53, 278-282, 534-538, 2026-11-08 | the narrowed relation reindexed from a predicate on `X`, one inclusion per equation and `Univalence` for the universal property, named already |
| `theories/Logic/PartialSetoidConstant.v` | differs, says so | the same, `PERConstantObjects.v`, lines 1-20, 31-36 | the graph `t(x) = y` as upstream's; functor laws as one inclusion, and the comparison as `ps_iso_of_le` for upstream's explicit inverse, named already |
| `theories/Logic/PartialSetoidFormula.v` | differs, says so | the same, `PERMonomorphisms.v`, lines 74-80, 222-228, 423-432 | restriction of `eq_partial_setoid A` for upstream's direct formula and the morphism from an entailment without `φ(y)`, named already, quotation of the form exact; ledger note 91's "left to" stale, corrected |
| `theories/Logic/PartialSetoidPoint.v` | differs, says so | the same, lines 767-768, 1345-1362, 1420-1431 | point relation as upstream's `ζ`; no displayed functors, `ps_formula_ff` on hom-sets, truncation of `ps_mono_eq` for upstream's untruncated conclusion and `Univalence`, named already; ledger note 92's "left to" stale, corrected |
| `theories/Logic/PartialSetoidMonoFormula.v` | differs, says so | the same, lines 1-48, 740-752, 1178-1182, 1325-1341 | image, map and converse formulas as upstream's; displayed isomorphism as an `Iso` with its triangle, inverse laws proved for upstream's local propositionality, propositional order assumed as in UniMath, named already |
| `theories/Logic/HyperdoctrineIff.v` | matches | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/FirstOrderHyperdoctrine.v`, lines 1531-1625, 2026-11-08 | original, as the header says; the six upstream names exist and each law is upstream's as an inequality in the fibre |
| `theories/Logic/PartialSetoidOmega.v` | differs, says so | the same, `PartialEqRels/PERSubobjectClassifier.v`, lines 1-48, 71-78, 113-135, 180-262; `GenericPredicate.v`, lines 142-153 | relation and truth formula as upstream's; any predicate for `Prf`, generic only for truth, named already; ledger note 94 said UniMath reindexes the code of `⊤` from the terminal object, but it is taken at the law's context, corrected; "left to" stale, corrected |
| `theories/Logic/PartialSetoidCharacteristic.v` | differs, says so | the same, `PERSubobjectClassifier.v`, lines 272-290, 450-478 | formula as upstream's; any morphism for upstream's monic, checked (`Hφ` first used at line 696), and the square by one inclusion, named already; ledger note 95's "left to" stale, corrected |
| `theories/Logic/PartialSetoidCharPullback.v` | differs, says so | the same, lines 540-561, 696-734, 778-792, 893-925, 983, 995-1013 | gap relation as upstream's up to the order of the meet, read as a composite; one inclusion per equation and `Univalence` with propositional entailment, named already |
| `theories/Logic/PartialSetoidClassifier.v` | differs, says so | the same, lines 1016-1045, 1228-1245, 1391-1415 | test object and point as upstream's, at every context; one inclusion for upstream's two, `Univalence` and propositional entailment, named already |
| `theories/Logic/PartialSetoidFunRel.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/ExponentialPER.v`, lines 1-46, 62-112, 2026-11-08 | five laws as upstream's, each quantified once over a product with one meet of hypotheses, named already; van Oosten's Theorem 2.2.1 through UniMath's citation, as the header says, the book unread |
| `theories/Logic/PartialSetoidExpPer.v` | differs, says so | the same, lines 373-380, 482-492, 662-669, 722, 731, 788 | pointwise equality and relation as upstream's, one quantifier over `X × Y`, named already |
| `theories/Logic/PartialSetoidExpEval.v` | differs, says so | the same, `ExponentialEval.v`, lines 37-49, 212 | formula as upstream's; laws at every context for the internal language, named already |
| `theories/Logic/PartialSetoidLamImage.v` | differs, says so | the same, `ExponentialLam.v`, lines 302-352 | image formula over `Z × (X × Y)` for `(X × Y) × (1 × Z)`, two inclusions for the equation of formulas, every term for the variable, named already |
| `theories/Logic/PartialSetoidLam.v` | wrong result or page | the same, lines 51-80, 185, 511-534, 720 | formula as upstream's; header, ledger row and note 100 put section 3's `lam_partial_setoid_eq_image_form` under sections 1, 2 and 4, corrected; other differences named already |
| `theories/Logic/PartialSetoidExpComm.v` | overstated, reworded | UniMath at `5ed6c6b7`, `CategoryTheory/Hyperdoctrines/PartialEqRels/ExponentialEqs.v`, lines 49-133, 150-260, 2026-11-08 | composite as upstream's; `ps_exp_comm_intro` is `to_exp_comm_partial_setoid` at `t₁ = t₂ = x`, `t₃ = z` and `ps_exp_comm_elim` identifies upstream's witnesses (a weaker hypothesis), unnamed, now named in the docstrings, header and note 101; no remainder row, upstream's more general intro follows by compatibility |
| `theories/Logic/PartialSetoidLamBeta.v` | overstated, reworded | the same, lines 322-475 | upstream proves both inclusions (lines 403, 472), the header and note 101 said one; the three `lam_partial_setoid_comm_form` declarations were credited but serve only the inclusion not ported, removed from the header's list and the ledger row; `ps_lam_beta` is the second inclusion, named one way already; no remainder row, the other inclusion follows from `psm_le_ge` |
| `theories/Logic/PartialSetoidLamEta.v` | differs, says so | the same, lines 555-576, 787, 1020-1026 | `ps_lam_eta` is `lam_partial_setoid_unique_left` for `φ := ζ`; `_unique_right` not ported, hypothesis on classes, named already |
| `theories/Logic/PartialSetoidExponential.v` | differs, says so | the same, `PERExponentials.v`, lines 1-46 | exponentials on `- × X` through the swap for upstream's coreflections on `X × -`, over a hyperdoctrine with power objects, named already; `cartesianclosed_ps` original |
| `theories/Categories/PullbackEqualizer.v` | matches | UniMath at `5ed6c6b7`, `CategoryTheory/Limits/Pullbacks.v`, lines 478-525, 2026-11-08 | statement as upstream's, for one product and one equalizer; the contraction for `unique_exists` named already |
| `theories/Logic/PartialSetoidPullback.v` | overstated, reworded | the same, `Hyperdoctrines/TriposToTopos.v`, lines 88-102 | `Univalence`, through `isequalizer_ps`, was in the map row but not in the header or note 103, named now; chosen for representatives, named already; the rest of `tripos_to_topos` is row (g2h2) |
| `theories/Logic/PowerObject.v` | overstated, reworded | UniMath at `5ed6c6b7`, `CategoryTheory/PowerObject.v`, lines 1-13, 46-57, 129-141 | transposes and universal property as upstream's with the factors swapped, named already; the header attributed the relational form to Mac Lane and Moerdijk through UniMath's header, which says only that the file follows chapter IV.1, the book not in the library; reworded, the relational form original |
| `theories/Logic/ElementaryTopos.v` | differs, says so | the same, `ElementaryTopos.v`, lines 40-83 | record as upstream's with products named, named already; "upstream builds no instance" in the header and note 80 was false (`tripos_to_topos`, `psh_topos`), corrected, the topos of sets still original |
| `theories/Logic/SingletonMap.v` | differs, says so | the same, lines 102-125, 189-250 | `KroneckerDelta`, `SingletonArrow`, `SingletonPred` as upstream's; monicity proved directly and only products, classifier and powers assumed, named already |
| `theories/Logic/ToposExponential.v` | differs, says so | UniMath at `5ed6c6b7`, `CategoryTheory/ElementaryTopos.v`, lines 254-557, 2026-11-08 | `v`, `u`, `name_true`, `G0`, `ev`, `h`, `g`, `universality`, `Exponentials_from_Topos` as upstream's with the factors swapped; contractible lift for the coreflection, assumed limits for a topos, `rel_slice_inj` for the transposing uniqueness proof, `sc_char_factor` for `PullbackArrow`, named already |
| `theories/Logic/OmegaConjunction.v` | overstated, reworded | the same, `SubobjectClassifier/Operations.v`, lines 91-121 | monic out of `1` for upstream's `T × T`, named already; laws original, upstream proves none; the header said all the semilattice laws hold as maps `Ω × Ω -> Ω`, but `omega_conj_comm` is commutativity alone, reworded; `sc_holds_ext` takes pullbacks, as the header says |
| `theories/Logic/OmegaImplication.v` | differs, says so | the same, lines 149-165 | `⟨∧, π₁⟩ · δ_Ω` for upstream's characteristic map of the equalizer of `∧` and `π₁`, without its `Equalizers`, named already, `sc_holds_imp_eq` giving the agreement; laws original, upstream proves none |
| `theories/Logic/SyntheticComputability.v` | differs, says so | Kirst and Peters, CSL 2023, LIPIcs 252, Definitions 1, 3, 4, Facts 2, 5, pp. 30:4-30:5, LIPIcs PDF, text, 2026-11-08 | each as the paper's, for `Type`-valued predicates and `hexists`, named in ledger note 60 |
| `theories/Logic/FormalSystem.v` | differs, says so | the same, Definitions 7, 8, 11, Lemma 9, Fact 10, Theorem 12, pp. 30:6-30:7, text | each as the paper's, with a sum for completeness and the decider returned, named in note 60; Theorem 12's contrapositive, "therefore `S′` is incomplete", is not stated separately |
| `theories/Logic/Undecidability.v` | differs, says so | the same, Axiom 13, Definitions 14, 17, 18, Facts 15, 19, Theorems 16, 20, 21, pp. 30:7-30:9, p. 30:8 rendered | each as the paper's; `EPF` a class, points that merely exist for the paper's constructed ones, the separating system not required to be formal, named in note 61 |
| `theories/Logic/Robinson.v` | differs, says so | Kirst and Peters, CSL 2023, LIPIcs 252, section 2.3, p. 30:5, section 5, p. 30:9, LIPIcs PDF, text, 2026-11-08 | Q as the paper's prose, equality axioms and first-argument recursion named already, classical derivability one of the paper's two flavours |
| `theories/Logic/RobinsonIncompleteness.v` | differs, says so | the same, Axiom 24, Definition 27, Theorems 28 (2), 29, 30, pp. 30:10-30:11, text | capture formula as the paper's; no `Σ₁` condition, `EPF` beside `CTQ`, semi-decidable derivability for enumerable axiomatisations, Definition 17 for Definition 27, named already; `Funext` a section hypothesis, the library's convention |
| `theories/Logic/FormDec.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definition 5, Fact 6, p. 6, text, 2026-11-08 | discreteness half of Fact 6, for decidable symbols alone where the paper has data types; `FormEnum` has enumerability |
| `theories/Logic/NdCheck.v` | differs, says so | the same, Fact 6, p. 6 | the paper refers Fact 6 to earlier techniques; the checker the repository's own, as the header says |
| `theories/Logic/NdEnum.v` | overstated, reworded | the same, Fact 6, p. 6; Kirst and Peters, p. 30:5 | both state enumerability, the header claimed it; the file proves semi-decidability (`chk_complete`, `semi_decider_ndctheory`), no enumerator of sequents; header, note 63 and map row (c2) reworded; remainder row (c2b), the enumerator |
| `theories/Logic/RobinsonEnum.v` | differs, says so | Kirst and Peters, p. 30:5, Theorem 29, p. 30:11, text | Theorem 29 for an enumerable theory under `EPF` and `CTQ`, as the paper's axiomatisations are; Q's consistency a hypothesis of `robinson_incomplete`, named already |
| `theories/Logic/RobinsonModel.v` | differs, says so | the same, p. 30:5, text | standard model as the paper's; soundness through the Gödel–Gentzen translation, classical derivations, named already in the header and note 64 |
| `theories/Logic/RobinsonChurch.v` | differs, says so | the same, Definition 23, Axiom 24, Fact 25, p. 30:10, Theorems 29, 30, p. 30:11, text | Definition 23 and `CTQ_sigma1` as the paper's, `hor` for its disjunction, data for the prefix; determinism through consistency, not in the paper, named in note 64; `epf_of_ctq` from the weaker `CTQ` |
| `theories/Logic/CantorNormalForm.v` | wrong result or page | Castéran et al., *Hydras & Co.*, 19 February 2024, chapter 4, `T1`, p. 74, rendered; `compare` and `lt`, pp. 78–79; `nf_b`, `restrict` and `LT`, pp. 80–81, text, 2026-11-08 | cited p. 75 for `T1`, which is on p. 74; p. 75 shows Gaia's version; header, ledger row and map row (d) corrected; the rest as the book's, `cnf_ltb` for `compare`, `cnf_below` for the case on the tail, named in note 65 |
| `theories/Logic/CantorWellFounded.v` | differs, says so | the same, Exercise 4.4, p. 87; `Acc_strong`, `Acc_implies_Acc_strong`, p. 88; `nf_Acc`, `T1_wf`, p. 89, text | `T1_wf` as the book's; `cnf_LT_accessible` drops `nf_Acc`'s hypothesis, since a term out of normal form has nothing below it, named in its docstring and note 65 |
| `theories/Logic/MuRecursive.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, type of algorithms and Figure 2, p. 35:24, rendered, 2026-11-08 | the seven constructors and clauses as the paper's; new arguments last, each `y < x` with its own value, `mu_rel` as data, named in the header and note 66 |
| `theories/Logic/MuRecursiveSteps.v` | matches | the same, Figure 2, p. 35:24, rendered | cited only for what each part computes; `mu_rec_eval_sound` and `mu_search_sound` target the clauses as `MuRecursive` states them |
| `theories/Logic/MuRecursiveEval.v` | differs, says so | the same; Kirst and Peters, CSL 2023, LIPIcs 252, Definition 31, p. 30:12, text | `EPF_mu` indexes the interpreter by algorithms, not numbers, named in the header and note 66; the enumeration is `MuRecursiveEnum` |
| `theories/Logic/MuRecursiveEnum.v` | matches | Kirst and Peters, Definition 3, p. 30:4, Definition 31, p. 30:12, text | `EPF_mu_nat` is Definition 31, `pf_deterministic` for the paper's `ℕ ⇀ ℕ` and `hexists` for its `∃`; the paper leaves the encoding of algorithms to its reference [32], the decoder here is fresh, named in the header and note 67 |
| `theories/Logic/SigmaCompleteness.v` | differs, says so | Kirst and Peters, CSL 2023, LIPIcs 252, Fact 33 and proof, p. 30:12, rendered; `⊢` for both flavours, p. 30:5, text, 2026-11-08 | Fact 33 for a `Δ₁` matrix with a stability hypothesis, classical derivations reaching ℕ through `ggn`, and witnesses one quantifier at a time, named in the header and note 68; remainder row (e3a2), Fact 33 with no hypothesis |
| `theories/Logic/RobinsonOpen.v` | differs, says so | the same, proof of Lemma 32, p. 30:12, rendered | the paper fixes no treatment of open formulas; Q's axioms at every scope and as rules, named in the header and note 69 |
| `theories/Logic/RobinsonLeibniz.v` | differs, says so | the same | the steps the paper calls tedious written out; `Δ₁` closed under the connectives, which the paper does not state, named in note 70 |
| `theories/Logic/RobinsonBounded.v` | differs, says so | the same | the paper decides bounded quantifiers through iterated disjunctions in Q; here case splits and a finite search, no disjunction built, named in note 71 |
| `theories/Logic/RobinsonMerge.v` | matches | the same | `fmerge` is the paper's `ψ(z)`, by `fbex_l` and `fbex_r`, and `z := x + y` its instantiation |
| `theories/Logic/SigmaPrefix.v` | differs, says so | the same, Lemma 32 and proof, p. 30:12, rendered | Lemma 32 with `Q ⊢ φ ↔ ∃ψ` as `qequiv`, both implications at the formula's scope, and a vacuous quantifier for an empty prefix, named in note 73 |
| `theories/Logic/RobinsonFriedman.v` | differs, says so | Kirst and Hermes, J. Autom. Reason. 67:13 (2023), the Springer PDF, Definition 29 to Lemma 33, p. 12, text; Theorem 34, p. 13, rendered, 2026-11-08 | the translation into ℕ by reading `⊥` as `A`, Lemma 33 for every positive sentence and Theorem 34's last step, named in the header and note 74; Q alone, added to both; remainder row (e4a2) |
| `theories/Logic/Diophantine.v` | overstated, reworded | the same, Facts 20, 22, 25, p. 11, rendered, and section 4, pp. 9-10, text; Kirst and Peters, CSL 2023, LIPIcs 252, Definition 27, p. 30:11, and proof of Fact 34, p. 30:12, text | the header and note 75 cited Facts 20 to 25, but Fact 20, `φ_{p,q}` in every model of `Q′`, is not stated and Fact 25 is from Q, not `Q′`; header, ledger and note 75 reworded, Definition 27's page added; remainder row (e4a2) |
| `theories/Logic/DioLogic.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 2.2, Definition 2.1 and Proposition 2.2, pp. 35:6-35:7, text | `dform`, `df_sem` and maps 1-5 as stated; relations `Type`-valued and `∨`, `∃` truncated, named in the header and note 76 |
| `theories/Logic/DioFun.v` | matches | the same, Definition 2.3, Propositions 2.4 to 2.6, pp. 35:7-35:9, text | the maps and the division equivalence as stated; routes for `+`, `×`, `<`, `≠` named in note 76 |
| `theories/Logic/DioConvex.v` | differs, says so | the same, Proposition 4.1, p. 35:12, text | Proposition 4.1 for two pairs, named in the header and note 77; remainder row (e4b3) |
| `theories/Logic/DioSingle.v` | differs, says so | the same, Theorem 4.3 and Corollary 4.4, p. 35:13, rendered; section 3, pp. 35:11-35:12, text | a formula to one equation directly, unknowns `Fin m`, not through section 3's constraint lists, named in the header and note 77; a stale Contents line naming Proposition 4.5 removed; remainder row (e4b3) |
| `theories/Logic/DioFinite.v` | differs, says so | the same, Proposition 4.5 and the paragraph after it, p. 35:13, rendered | the parameters cut down to `Fin n`, the unknowns finite from the start, named in the header and note 77; remainder row (e4b3) |
| `theories/Logic/Pell.v` | differs, says so | Mathlib `NumberTheory/PellMatiyasevic` at `56a005855ea1`, statements `pell_eq`, `xn_add`, `yn_add`, `xn_succ_succ`, `yn_succ_succ`, `xn_ge_a_pow`, `strictMono_x`, `strictMono_y`, `yn_ge_n`, `n_lt_xn`; Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.1, p. 35:15, text, 2026-11-08 | Mathlib's `1 < a` as `a ≥ 1`, the equation as `x² = dy² + 1`, named in the header and note 78; "the equivalent equation" reworded, the paper's form being this one only for `b = 2a` |
| `theories/Logic/PellSolutions.v` | differs, says so | the same, `eq_pell`, read | `a ≥ 1` and the converse added, named in the header |
| `theories/Combinatorics/NatCongruence.v` | matches | none | cites no numbered result, only `Nat.ModEq`'s laws, stated additively as the header says |
| `theories/Logic/PellDivides.v` | differs, says so | Mathlib `NumberTheory/PellMatiyasevic` at `56a005855ea1`, `xy_coprime`, `y_mul_dvd`, `y_dvd_iff`, `yn_modEq_a_sub_one`, `yn_modEq_two`, read | `a ≥ 1` and additive congruences, named in the header |
| `theories/Logic/PellSquare.v` | differs, says so | the same, `xy_modEq_yn`, `ysq_dvd_yy`, `dvd_of_ysq_dvd`, read | the congruences at `k + 1` with `Xᵏ`, named in the header and ledger |
| `theories/Logic/PellCongruence.v` | differs, says so | the same, `xn_modEq_x2n_add`, `xn_modEq_x2n_sub`, `xn_modEq_x4n_add`, `xn_modEq_x4n_sub`, `xy_modEq_of_modEq`, `x_sub_y_dvd_pow`, read | each subtraction moved across, named; `pell_x_sub_y_cong` assumes `y ≤ a` and `y² + 1 ≤ 2ay` where `x_sub_y_dvd_pow` holds for every `y` over ℤ, added to the header and ledger; remainder row (e4c3a) |
| `theories/Logic/PellResidue.v` | matches | the same, `eq_of_xn_modEq'`, `modEq_of_xn_modEq`, read | stated as Mathlib's, with additive congruences |
| `theories/Logic/Matiyasevic.v` | differs, says so | the same, `matiyasevic`, read; `chineseRemainder` in its proof | Mathlib's ten conditions, the equation and congruences rewritten, `b` explicit, named in the header |
| `theories/Logic/DioPell.v` | differs, says so | the same; Larchey-Wendling and Forster, arXiv 2003.04604v5, Definition 2.1, p. 35:6, text | the system with `∨` and `∃` truncated and `d` eliminated, named in the header |
| `theories/Logic/DioPow.v` | differs, says so | the same, `eq_pow_of_pell`, read; the same paper, Theorem 2.7, p. 35:10, text | `w = n + k`, `a − n` named, the Pell equation rewritten, named in the header; `∨`, `∃` truncated, added to the header and ledger |
| `theories/Combinatorics/BinomialParity.v` | wrong result or page | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.2, p. 35:15, text; Lemma B.1, p. 35:36, text; Theorem B.2, Definition B.3, Corollary B.4, p. 35:38, rendered, 2026-11-08 | cited Lemma B.1 as Lucas's theorem, which is Theorem B.2, and did not cite Corollary B.4, its main statement; "by counting" corrected to factorials; remainder row (e4d1a) |
| `theories/Logic/DioBinomial.v` | differs, says so | the same, section 5.2, p. 35:16, and Lemma 2.9, p. 35:10, text | the binomial theorem only as `binom_expand`, named; `is_digit`'s shape matches; "no sums" now "no Σ" |
| `theories/Combinatorics/BinaryMeet.v` | matches | the same, section 5.2, p. 35:15, text | cites no numbered result; the quotation's comma restored |
| `theories/Logic/DioMeet.v` | matches | the same, section 5.2, p. 35:15, text | cites no numbered result; quotation exact |
| `theories/Combinatorics/BaseDigits.v` | differs, says so | the same, Appendix C, pp. 35:39-35:40, text | places `0, …, N − 1` for `φ`, named; that the bounds cover every digit of the family now named |
| `theories/Combinatorics/SparseCipher.v` | overstated, reworded | the same, Appendix C, (C.1)-(C.3), pp. 35:38-35:40, text | header said `cipher_mul_digits` gives the cross terms at `2ⁱ + 2ʲ`, which it does not state; "shows" now "states"; only (C.3) reformulates Matiyasevich's (40); remainder row (e4d3c1) |
| `theories/Combinatorics/CipherMask.v` | differs, says so | the same, (C.3), p. 35:39, text; `q ≥ 1`, p. 35:38, rendered | `cipher_mask_iff`'s bounds `aᵢ + aⱼ < r`, `bᵢcⱼ + bⱼcᵢ < r` now named in the header and note 323 |
| `theories/Combinatorics/DigitShift.v` | matches | none | cites no numbered result |
| `theories/Combinatorics/CipherOnes.v` | overstated, reworded | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.2, p. 35:16, rendered; their Coq library, `theories/H10/Matija/cipher.v` at `11c41e06`, `seqs_of_ones_dio`, statement, 2026-11-08 | the header gave `u²`'s digits as `1` at `2ⁱ⁺¹`, where `cipher_one_sq` states only `εₚ + 2Eₚ` with `Eₚ < 2`; `k ≥ 2` named; the quotation's `w` restored |
| `theories/Combinatorics/BaseSquare.v` | matches | the same library, `const_1_cs`, statement | cites no numbered result; the hypothesis `hz` of `base_val_sq` now named |
| `theories/Combinatorics/CipherOnesUnique.v` | differs, says so | the same library, `seqs_of_ones_dio`, `const_1_cs`, statements; p. 35:16, rendered | the equation for `u₂` not needed, and fresh proof over digit families, named |
| `theories/Logic/DioCipher.v` | differs, says so | the same; p. 35:16, rendered | the library's `u²` equation and `0 < n` not needed, `r − 1` avoided, named; the quotation's `w` restored |
| `theories/Logic/DioElem.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 3, p. 35:11, text | odd and even variables for the source's intervals, named |
| `theories/Logic/DioElemNormal.v` | differs, says so | the same, Theorem 3.1, Definition 3.2, Lemma 3.3, pp. 35:11-35:12, text | the bound `n ≤ 8\|A\|` named already; Definition 3.2's item (2), Lemma 3.3's `a` and the truncated `∃` now named in the header and note 82; remainder row (e4d4a1) |
| `theories/Combinatorics/CipherCode.v` | differs, says so | the library's `Code_dio`, `Const_dio`, `is_cipher_of`, statements; p. 35:16, text | `a ≲ (2^q − 1)u` as `a = a & (2^q − 1)u`, named; no `l = 0` split |
| `theories/Logic/DioCipherCode.v` | matches | the library's `Code_dio`, `Code_mult`, statements; p. 35:16, text | statements only |
| `theories/Combinatorics/CipherNat.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 5.2, p. 35:16, text; their Coq library, `theories/H10/Matija/cipher.v` at `11c41e06`, `CodeNat`, `is_cipher_of`, `CodeNat_dio`, statements, 2026-11-08 | `z = y + u` named already; the library's `l = 0` case and `l + 1 < q` now named in the header and note 328 |
| `theories/Logic/DioCipherNat.v` | differs, says so | the same library, `CodeNat_dio`, statement | `u`, `u′` variables pinned by `cipher_ones`, where the library quantifies them, named in note 84, now in the header |
| `theories/Combinatorics/ChoiceBelow.v` | matches | none | cites no numbered result |
| `theories/Logic/DioMany.v` | matches | the same paper, Theorem 2.8 and its remark, p. 35:10, section 5.2, p. 35:16, text | no statement attributed to the paper; "used without being named", which the sketch does not show, reworded |
| `theories/Logic/DioCipherElem.v` | differs, says so | the same, section 5.2, p. 35:16, text | only `+` and `×` are the paper's; the other tests and `m < 2^q` named as written here |
| `theories/Logic/DioBoundedAll.v` | matches | the same, Theorem 2.8, p. 35:10, section 5.2, p. 35:16, text | `drel_bounded_all` is Theorem 2.8 as stated; "no further detail" corrected, the normalisation by Theorem 3.1 and Matiyasevich's proof now named |
| `theories/Logic/DioIterate.v` | matches | the same, Lemma 2.9, Theorem 2.10, p. 35:10, text | `is_digit` reordered, `Rⁱ` and `R*` truncated, named |
| `theories/Logic/Fractran.v` | matches | the same, section 6.2, p. 35:18, text | the two rules, regularity and halting as the paper's |
| `theories/Logic/DioFractran.v` | matches | the same, Lemmas 7.1, 7.2, Theorem 7.3, pp. 35:19-35:20, text | as stated; the header's "one step of the reflexive-transitive closure" corrected to the closure of one step |
| `theories/Logic/Minsky.v` | differs, says so | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 6.1, pp. 35:17-35:18, text, 2026-11-08 | registers a valuation, the spare registers all those from `n` on, named; `mm_out` is the paper's by `mm_out_iff` |
| `theories/Logic/MinskySelfLoop.v` | matches | the same, Theorem 6.1 and its proof, pp. 35:17-35:18, text | the four replacements and the three-instruction tail as the paper's; "runs from register 0" corrected |
| `theories/Logic/MinskyFractran.v` | matches | the same, Lemma 6.2 and its proof, pp. 35:18-35:19, text | for any start label and state, and any two injective disjoint prime sequences; the remark on `p_j / p_i` reworded to say which states it excludes |
| `theories/Logic/MinskyFractranHalt.v` | matches | the same, Theorem 6.3, p. 35:19, text | as stated; the two sequences of primes named |
| `theories/Logic/DioMinsky.v` | matches | the same paper, Proposition 8.1, Lemma 8.2, Theorem 8.3, pp. 35:20-35:21, text | `dprm` is one equation in `m + n` variables as stated; the projection to `n` parameters named |
| `theories/Logic/MinskySubcode.v` | matches | the same, section 10.2, Definition 10.3, p. 35:26, text | no numbered result stated; Forster and Larchey-Wendling, CPP 2019, named as not read |
| `theories/Logic/MinskyGadgets.v` | matches | the same, Definition 10.3, p. 35:26, text | no numbered result stated; the run shape `ρ{o ← x}` as Definition 10.3's |
| `theories/Logic/MuCompile.v` | matches | Larchey-Wendling and Forster, arXiv 2003.04604v5, section 10.2, Definition 10.3, p. 35:26, rendered 2026-11-08 | as stated, completeness with `hexists`; the header's "constraints on `i`" removed, Theorem 10.4 has none, and "defers the compiler" reworded: the paper leaves out the details and credits [FL19] only for techniques |
| `theories/Logic/MuCompileComp.v` | matches | the same, Definition 10.3 and Theorem 10.4, p. 35:26, rendered | `mu_compiles` is Theorem 10.4's hypotheses over a code family, so the code does not depend on the hypotheses; "defers the compiler" reworded |
| `theories/Logic/MinskyLoop.v` | matches | the same, p. 35:26, rendered | cites no numbered result; "defers the compiler" reworded |
| `theories/Logic/MuCompileRec.v` | matches | the same, Definition 10.3 and Theorem 10.4, p. 35:26, rendered | "defers the compiler" reworded |
| `theories/Logic/MuCompileMin.v` | matches | the same, Definition 10.3 and Theorem 10.4, p. 35:26, rendered | "defers the compiler" reworded |
| `theories/Logic/MuCompiler.v` | differs, says so | the same, Theorems 10.4 and 10.5, p. 35:26, rendered | Theorem 10.5's `P` has registers in `F_(k+1+n)`, here register indices are unbounded; docstring and ledger now say so as the header did. No remainder row: `mm_regs_bound` gives the bound for any machine |
| `theories/Logic/MuGraph.v` | matches | the same, Theorem 10.5, p. 35:26, rendered | cites Theorem 10.5 for halting only and marks the graph as written here |
| `theories/Logic/RobinsonOrder.v` | matches | Kirst and Peters, CSL 2023, LIPIcs 252, proof of Fact 34, p. 30:13, rendered 2026-11-08 | the paper's `ȳ ⊕ k̄` is against numerals, as `qd_fle_total` is; the header had dropped the overbars, restored |
| `theories/Logic/RobinsonRosser.v` | differs, says so | the same, Fact 34 and proof, pp. 30:12-30:13, rendered | `φ'` and `φ` as the paper's; `ψ` positive added, not in the paper, now named in the header and note 104; the tail derived from `Δ₁` decisions, named already |
| `theories/Logic/RobinsonFact34.v` | differs, says so | the same, Fact 34 and proof, pp. 30:12-30:13, rendered; Theorems 29, 30, p. 30:11, text | `CTQ` has no `Σ₁` condition, named in the header and now in the docstring and ledger row; remainder (e5d) added |
| `theories/Logic/CantorArith.v` | matches | Bryce and Goré, arXiv 2603.00487v1, section 2.2, p. 10, text, 2026-11-08 | the paper names the operations and omits them; the header says so, and claims no numbered result |
| `theories/Logic/ArithNnf.v` | differs, says so | the same, Definition 11, p. 10, text | their `¬`, `∨`, `∀` over atoms against negation normal form with `∧`, `∃`, scoped; named in the header and note 107; `nrank` as the longest branch, against their count of all connectives, named in batch 88; no remainder, a restatement |
| `theories/Logic/PAOmega.v` | differs, says so | the same, Definitions 12-14, pp. 11-13, p. 12 rendered | lists for sequents, height and cut bounds, ω-rule over numerals named; their weakening, a height-raising rule, now also named in the header, and in batch 88 rank against their count of all connectives |
| `theories/Logic/PAOmegaInversion.v` | wrong result or page | the same, Theorem 12, p. 24, text; proof of Theorem 14, p. 30, text | Theorem 12 as restated; the false-atom step cited to the proof of Theorem 13 is in Theorem 14's, corrected in the header and note 109 |
| `theories/Logic/PAOmegaReduce.v` | wrong result or page | the same, proof of Theorem 14, pp. 29-31, text; Theorem 14, p. 28, rendered | the cut cases are in the proof of Theorem 14, pp. 29-31, not of Theorem 13, pp. 28-31; corrected in the header, ledger row, note 110 and map row (f3), which also now gives the height bound in full |
| `theories/Logic/PAOmegaCutElim.v` | differs, says so | the same, Theorems 13, 14, p. 28, rendered; proof of Theorem 14, pp. 29-31, Lemma 15, `inconsistent_danger`, pp. 31-32, text | one step to `ω^α` against their `2^α`, named in the header and note 111; remainder (f4b) added; Theorem 13's unknown height is named here |
| `theories/Logic/PAOmegaLem.v` | differs, says so | Bryce and Goré, arXiv 2603.00487v1, section 2.5, pp. 18-19, Theorem 9, p. 20, text, 2026-11-08 | bound `2n` against their `2n + 1`, and over substitutions, named; `n` the rank, now named in the header; no remainder, the bound is stronger |
| `theories/Logic/PAOmegaRules.v` | differs, says so | the same, section 2.6, pp. 20-21, Theorems 10, 11, Definition 19, text | rules of `nd` in place of their Hilbert calculus, named; no remainder, a restatement |
| `theories/Logic/PAOmegaEmbed.v` | differs, says so | the same, section 2.6, Theorems 10, 11, pp. 20-21, Definition 19, p. 21, Theorem 16, p. 32, text | `nd` without axioms, heights computed, named; Theorem 16, the closure of a theorem by any closed term, added to the header, ledger row, note 114 and map row; no remainder |
| `theories/Logic/PAOmegaQ.v` | differs, says so | the same, section 3.5, Examples 14, 15, pp. 34-35, Theorem 17, p. 38, text | `q_axiom` in place of their axioms, named; no derivation of `⊥` against Theorem 17's no `A` with `¬A`, now named; no remainder, one modus ponens away |
| `theories/Logic/PAOmegaPA.v` | differs, says so | the same, section 3.5, Definitions 21-24, pp. 36-37, Examples 16-18, pp. 37-38, height bound and Theorem 17, p. 38, text | numerals in the ω-rule, no chain `C(m)`, named; no derivation of `⊥` against Theorem 17's no `A` with `¬A`, now named; no remainder, one modus ponens away |
| `theories/Categories/BinProduct.v` | matches | UniMath at `5ed6c6b7`, `CategoryTheory.Limits.BinProducts`, the four names checked, 2026-11-08 | cites upstream declarations, no numbered result; `isbinproduct_iso` original |
| `theories/Categories/ExponentialSwap.v` | matches | none | cites no work; states UniMath's form of the universal property and proves it equivalent |
| `theories/Logic/SubobjectClassifier.v` | matches | UniMath at the pinned commit, `SubobjectClassifier.v` lines 32-116 read 2026-11-08 | cites no numbered result; definition and bijection from upstream |
| `theories/Logic/HSetClassifier.v` | matches | UniMath at the pinned commit, `Categories/HSET/Structures.v` lines 425-463 read 2026-11-08 | cites no numbered result; fibres resized, as the header says |
| `theories/OrderTheory/PreorderLattice.v` | overstated, reworded | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definition 66, p. 23, rendered, 2026-11-12 | said the definition's algebras are such preorders; Definition 66 adds an implication, has no top, and defines complete algebras, not treated here; header now says so; remainder row (b2) |
| `theories/OrderTheory/PreorderHeyting.v` | overstated, reworded | the same, Definition 66, p. 23, and the Boolean definition, p. 25, rendered, 2026-11-12 | Boolean here is distributivity with complements, not the paper's `(x ⇒ y) ⇒ x ≤ x`; header and ledger note 316 now say so |
| `theories/Logic/Glivenko.v` | differs, says so | Ferreira and Oliva, arXiv 1101.5442v1, p. 22 (`CL ⊢ A` iff `IL ⊢ A^GG`; Kuroda's translation and Glivenko's theorem for `∀`-free formulas) and Lemma 1 (1)-(4), p. 23, rendered, 2026-11-12 | from a context where the paper's is closed, and the `∀`-free case through `gg` and Lemma 1 where the paper uses Kuroda's translation; both named |
| `theories/Logic/NdNegation.v` | overstated, reworded | Ferreira and Oliva, arXiv 1101.5442v1, Lemma 1 (1)-(4), (9), (11), p. 23, rendered, 2026-11-12 | header and ledger row cited items 1 to 4, which are equivalences; the file states (1) composed with (9), (3) composed with (11), and the left-to-right halves of (2) and (4), as its docstrings say; header and ledger row now say so. The converses follow from lemmas in the file, so no remainder |
| `theories/Logic/NegativeFragment.v` | differs, says so | Ferreira and Oliva, arXiv 1101.5442v1, p. 24, the remark after Definition 2, rendered, 2026-11-12 | the paper only remarks that `(∃xA)^GG :≡ ¬∀x¬A^GG` gives the same translation; the `∨` clause and the proofs are added, named |
| `theories/Logic/NegativeTranslation.v` | differs, says so | Ferreira and Oliva, arXiv 1101.5442v1, p. 22, the table of `A^GG` and `CL ⊢ A` iff `IL ⊢ A^GG`, rendered, 2026-11-12 | `⊥` kept as a primitive, soundness only (the converse is `Glivenko`'s `gg_correct`), from a context, named; the paper's `⊤`, absent from the language, is definable as `⊥ → ⊥` |
| `theories/Logic/ProductConversion.v` | differs, says so | Abramsky and Tzevelekos, arXiv 1102.1313v1, p. 70 (the β and η rules), Definition 92, p. 64, rendered, and Definition 88, p. 61, text, 2026-11-12 | the conversions quoted are p. 70's word for word; unit η added, de Bruijn η for `x ∉ fv(t)`, stability under substitution original, named; Definition 92 states the same rules |
| `theories/Logic/ProductLambdaQuot.v` | differs, says so | Abramsky and Tzevelekos, arXiv 1102.1313v1, p. 70, Definition 92, p. 64, rendered, 2026-11-12 | conversions as equalities of classes in the set quotient, named; the unit law (every class of `⊤` is `⋆`) is not the paper's, as ledger note 23 says |
| `theories/Logic/ProductEmbedding.v` | matches | Abramsky and Tzevelekos, arXiv 1102.1313v1, Definition 89, p. 63, and p. 70, rendered, 2026-11-12 | original; cites the paper only for `ProductLambda`'s calculus, at the right places |
| `theories/Logic/HenkinExtension.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Lemma 11 and its proof (steps a-c), pp. 7-9, rendered, 2026-11-12 | only `ϕ⊥ := ⊥`, so step a is `⊥E`; over `hsig Sg` with the embedded theory; clause (1) concludes the embedded theory's inconsistency; `merely` membership; clause (4) over closed terms; all named; remainder row Tarski semantics (b3b) |
| `theories/Logic/HenkinStep.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, the proof of Lemma 11, step b, p. 8, rendered, 2026-11-12 | step b for `ϕ⊥ := ⊥`, with Henkin constants for fresh variables and no exploding step, named; remainder in row Tarski semantics (b3b) |
| `theories/Logic/HeytingSemantics.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definition 69, p. 24, Corollary 71 and Fact 75, p. 25, rendered, 2026-11-12 | propositional (`prop_sig`) and for all Heyting and Boolean algebras, where the paper has complete algebras and first-order formulas; quantifiers read as their bodies; Boolean by complements, not the paper's inequality; all named; remainder row Propositional and first-order logic (b3) |
| `theories/Logic/KripkeStability.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Theorem 15, p. 10, Fact 55 and Theorem 56, p. 20, Lemmas 60-61, p. 21, rendered, 2026-11-12 | completeness assumed for `neg_fragment`, stability concluded for the whole language through `ggn`; Lemma 60 from stability in the fragment only; Theorem 56 (1) not ported; all named; its remainder is already row Kripke semantics (e) |
| `theories/Logic/Lindenbaum.v` | overstated, reworded | Forster, Kirst and Wehr, arXiv 2006.04399v2, Fact 72 and Theorem 74, p. 25, Fact 76, Lemmas 77-78 and Theorem 79, p. 26, rendered, 2026-11-12 | Fact 76 is for any `⊢i` containing ND, the file's for `⊢` and `⊢c` only, unnamed; Theorems 74 and 79 range over formulas valid in complete algebras, the file's over quantifier-free formulas valid in every algebra, partly named; header, ledger row and note 5 now say so; remainder row Propositional and first-order logic (b3) |
| `theories/Logic/NdcTheoryLaws.v` | wrong result or page | Forster, Kirst and Wehr, arXiv 2006.04399v2, section 2.2, p. 5, and section 2.3, p. 6, rendered, 2026-11-12 | cited "section 2 (p. 6)"; `T ⊢ φ` as derivability from a finite `Γ ⊆ T` is the last paragraph of section 2.2, p. 5, and p. 6 is synthetic computability; header and ledger row corrected |
| `theories/Logic/StandardComplete.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Lemma 52 and Corollary 53, pp. 19-20, Fact 54, p. 20, rendered, 2026-11-12 | G3 for LJT, scoped consistent worlds, `merely`, no split on consistency in the reification, and `∧` added to the fragment, all named; no remainder |
| `theories/Logic/StandardModel.v` | overstated, reworded | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definition 51 and Lemma 52, p. 19, rendered, 2026-11-12 | cited "Lemma 52 (2)", but the file defines only its hypothesis, `CUsable`; the lemma is `StandardComplete`'s `cmodel_reify_reflect`; header, ledger row and note 12 now say so; Definition 51's differences named; no remainder |
| `theories/Logic/SyntacticModel.v` | overstated, reworded | Forster, Kirst and Wehr, arXiv 2006.04399v2, p. 9 (syntactic models, Theorem 12), Lemma 18 and its proof, pp. 10-11, rendered, 2026-11-12 | cited Theorem 12, but the file has only its proof's model; model existence is `TarskiComplete`'s; header now says so; no remainder |
| `theories/Logic/TarskiComplete.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Theorem 12, Facts 13 and 14, p. 9, Lemma 18 and Fact 19, pp. 10-11, rendered, 2026-11-12 | the fragment with `∧`, classical in the fragment, an inhabited domain, one scope up, Fact 13 for closed contexts only, all named; Theorem 12 is the consistent case of `tarski_model_existence`; remainder row Tarski semantics (c2) |
| `theories/Logic/TarskiFull.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, section 3.2, Definition 20 and Lemma 21, p. 11, Lemma 22, Corollary 23, Theorem 24 and Fact 25, p. 12, rendered, 2026-11-12 | `ggn` for the de Morgan translation, Lemma 22 for standard structures, Theorem 24 for finite contexts, named; one scope up is named in ledger note 21; remainder row Tarski semantics (c2) |
| `theories/Logic/TarskiModel.v` | overstated, reworded | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definition 9, p. 7, the `A`-relaxed satisfaction, p. 10, and the clauses for `∨` and `∃`, p. 11, rendered, 2026-11-12 | cited all of Definition 9; the file has its models and satisfaction, the classical models and `T ⊨ φ` being `TarskiSound`'s; header and ledger row now say so; no remainder |
| `theories/Logic/TarskiOpen.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, section 3.2, Lemma 26, p. 13, rendered, 2026-11-12 | Lemma 26 for finite contexts by universal closure, not Henkin constants, one scope up at scope 0, named; remainder row Tarski semantics (c2) |
| `theories/Logic/TarskiSound.v` | differs, says so | Forster, Kirst and Wehr, arXiv 2006.04399v2, Definition 9 and Fact 10, p. 7, Fact 14, p. 9, Theorem 15, p. 10, rendered, 2026-11-12 | Fact 10 for the whole language and every exploding reading of `⊥`, where the paper's is the `→, ∀, ⊥` fragment with `⊥` empty; of Fact 14 and Theorem 15 (2)-(3) only the halves from completeness, named; Fact 14's other half is `TarskiComplete`'s, Theorem 15's in row Tarski semantics (c2) |
