# Citation sweep, section 17: Rewriting and the metatheory of dependent type theory

The sweep's verdicts for the files of section 17 of the concept map
([../../concept-map/17-type-theory.md](../../concept-map/17-type-theory.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

UniMath at `5ed6c6b7` and Coq-HoTT at `fd312335`, section 7's modules (batch 40):

- Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 5, p. 27:
  cartesian closed categories equivalent to small contextual scwfs with
  `N₁`-, `×`- and `⇒`-structures; section 17, Models of dependent type
  theory (e3b2). Sort: row (Models of dependent type theory (e3b2c)) added.
- Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, Proposition 2.3 (2),
  (3), p. 5: a monad morphism restricts to a relative monad morphism, and
  restriction a functor `Mon(C) → RMon(J)`; section 17, Syntax with binding
  (d). Sort: row (Syntax with binding (c4)) added.
- The same, Theorem 3.5, p. 17: `RMon(J) ≅ SkewMon` as categories; section
  17, Syntax with binding (c2). Sort: row (Syntax with binding (c4)) added.
- Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, p. 12: the initial
  ucwf is contextual; p. 18: so is the free scwf over a set; section 17,
  Models of dependent type theory (e3a), (e3b1). Sort: row (Models of
  dependent type theory (e3a3)) added.
- The same, p. 36: a democratic cwf has an `N₁`-structure; section 17,
  Models of dependent type theory (d1). Sort: row (Models of dependent type
  theory (d1b)) added.
- Jacobs (1999), p. 614, examples (ii), (iii): the simple comprehension
  category of a category with products, and the subobject one; section 17,
  Models of dependent type theory (c3). Sort: row (Models of dependent type
  theory (c5)) added.
- Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 7, p. 34:
  the free cwf `T` on one base type bi-initial among cwfs with a base type
  under pseudo cwf-morphisms; section 17, Models of dependent type theory
  (e3c1b2). Sort: in row (Models of dependent type theory (e3c1b2)).
- The same, p. 35, after Definition 24: with extensional identity types,
  `r_{A,a}[γ] = r_{A[γ],a[γ]}`, forced by reflection; section 17, Models of
  dependent type theory (d1). Sort: present, TypeTheory/CwFIdentity
  (`id_refl_subst`).
- The same, p. 36, after Definition 26: a contextual cwf with `N₁`- and
  Σ-structures is democratic, and `Γ · A · B ≅ Γ · Σ(A, B)` in any cwf with
  a Σ-structure; section 17, Models of dependent type theory (d1). Sort: row
  (Models of dependent type theory (d1b)) added.
- The same, p. 40, after Definition 29: a pseudo cwf-morphism preserving
  application preserves abstraction; section 17, Models of dependent type
  theory (e3c3c5). Sort: row (Models of dependent type theory (e3c3c6))
  added.
- The same, Theorem 11, p. 43: the base category of `T^{Iext,N₁,Σ,Π,o}` the
  bifree locally cartesian closed category on one object; Theorem 12, p. 44:
  its equality undecidable; section 17, Models of dependent type theory
  (e3c3c5). Sort: row (Models of dependent type theory (e3c3c6)) added.
- Hofmann, "Syntax and semantics of dependent types" (1997), preprint,
  section 2.1.6, p. 13: rule U-N, a code of the natural numbers in the
  universe, with `El (N̂) = N` as the economic form; section 17, Models of
  dependent type theory (d5). Sort: row (Models of dependent type theory
  (d7)) added.
- The same, pp. 13-14: rules U-∀, U-∀-I, U-∀-E, U-∀-C, impredicative
  quantification in the universe; section 17, Models of dependent type
  theory (d6). Sort: in row (Models of dependent type theory (d6)).
- The same, section 3.5, p. 41: the soundness clauses for context and type
  equality, `[[Γ]] = [[Δ]]` and `[[Γ; σ]] = [[Γ; τ]]`, and the substitution
  lemma on p. 42 relating syntactic and semantic substitution; section 17,
  Models of dependent type theory (e3c2c). Sort: present,
  TypeTheory/CwFSound (`SCtxEq`, `STyEq`, `pdef_tm_sub`).
- The same, section 4.2, p. 46: Π-types in the presheaf model, an element of
  `Π(σ, τ)` at `(I, γ)` a natural family over later stages `w : J → I`;
  section 17, Models of dependent type theory (e1). Sort: present,
  TypeTheory/PresheafPiStr (`psh_pi_str`).
- Fiore, "Semantic analysis of normalisation by evaluation for typed lambda
  calculus", PPDP 2002, author's copy, Proposition 6, p. 8: the forgetful
  functor from the glueing category to `S` preserves the cartesian closed
  structure; section 17, Gluing and normalisation by evaluation (a). Sort:
  present, Categories/GlueExponential (`glue_forget_exp`).
- The same, p. 10, Corollary 13 and the list after it: every interpretation
  of the base types gives the same normalisation function, and normalisation
  commutes with renaming, `(nf t)[ρ] = nf(t[ρ])`; section 17, Gluing and
  normalisation by evaluation (c2). Sort: row (Gluing and normalisation by
  evaluation (c4)) added.
- Altenkirch, Hofmann and Streicher, "Categorical reconstruction of a
  reduction free normalization proof", CTCS 1995, author's copy, p. 1: every
  closed term of type `(o → o) → (o → o)` βη-equals a Church numeral
  `λxy.xⁱy`; section 17, Gluing and normalisation by evaluation (c3). Sort:
  row (Gluing and normalisation by evaluation (c5)) added.
- Coquand, arXiv 1810.09367v1, sections 3.2 and 3.3, p. 5: the universes
  `U*ₙ` and the booleans `N*₂` of the reducibility model; Theorem 4.1, p. 5:
  in the initial model a boolean is `0` or `1`, and `0 ≠ 1`; section 17,
  Gluing and normalisation by evaluation (e). Sort: in row (Gluing and
  normalisation by evaluation (e)).
- Bezem, Coquand and Huber, TYPES 2013, LIPIcs 26 (2014), section 6, p. 114:
  a discrete cubical set `K A` is Kan, with unique fillers; section 17, Kan
  fibrations of cubical sets (c2). Sort: row (Kan fibrations of cubical sets
  (d3)) added.
- Buchholtz and Morehouse, arXiv 1701.08189v2, Proposition 1, p. 6: the
  canonical cube category of a language is isomorphic to the monoidal
  subcategory of Top generated by `[0, 1]`; section 17, Cube categories and
  cubical sets (b1). Sort: row (Cube categories and cubical sets (b5))
  added.
- Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, Theorem 2.12, p. 8:
  the splittings of a relative monad form a category, the Kleisli splitting
  initial and the Eilenberg–Moore one terminal; section 17, Syntax with
  binding (c1). Sort: in row (Syntax with binding (c3)).
- Orton and Pitts, arXiv 1712.04864v4, Theorem 5.13, p. 13: an object `N`
  with decidable equality is fibrant; Theorem 5.14, p. 14: fibrant
  coproducts; section 17, Kan fibrations of cubical sets (d1). Sort: row
  (Kan fibrations of cubical sets (d3)) added.
- The same, Remark 5.16, p. 15: function extensionality for the path types
  of (5.27); section 17, Kan fibrations of cubical sets (e2b). Sort: in row
  (Glue types and a univalent universe (f1b)).
- The same, Corollary 8.5, p. 28: presheaves on a small category with finite
  products and a non-trivial connection algebra `i`, with decidable
  `C(c, i)`, satisfy every axiom of Figure 1 with `I = yi` and
  `Cof = Ω_dec`; section 17, Kan fibrations of cubical sets (f2). Sort: in
  row (Kan fibrations of cubical sets (f2)).
- Hofmann, "Syntax and semantics of dependent types" (1997), preprint,
  section 4.2, p. 46: the presheaf model supports natural numbers and other
  inductive types, and universes when the ambient set theory does, remarked
  without proof; section 17, Kan fibrations of cubical sets (b1). Sort: row
  (Models of dependent type theory (d7)) added.
- Bezem, Coquand and Huber, TYPES 2013, LIPIcs 26 (2014), Theorem 7, p. 120:
  Kan structures on identity types; section 17, Kan fibrations of cubical
  sets (e2b). Sort: present, TypeTheory/KanPath (`kan_path`).
- Angiuli et al., MSCS 31(4) (2021), Theorem 2, p. 461 (stated on p. 434):
  for `Cof ⊆ Ω_dec` closed under `=_I`, `∨` and `∀`, a universe `Uᵢ` of
  families with diagonal Kan composition, closed under Π, Σ, path and glue
  types and itself Kan; section 17, Glue types and a univalent universe.
  Sort: present, TypeTheory/UnivKan (`univ_kan`).
- Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Theorem 14, p. 19:
  the cwf of cubical sets with Π, Σ and natural numbers extends to fibrant
  types; section 17, Kan fibrations of cubical sets (d1). Sort: row (Kan
  fibrations of cubical sets (d3)) added.
- The same, p. 19, and Appendix C: the singular cubical set of a topological
  space is fibrant; section 17, Kan fibrations of cubical sets. Sort:
  proposed; row (Kan fibrations of cubical sets (g)) added on the owner's
  approval, 2026-11-16.
- The same, section 6.1, Figure 4, p. 13: the rules
  `glue [1_F ↦ t] (f t) = t` and `b = glue [φ ↦ b] (unglue b)`, and
  `Γ, φ ⊢ b : T` for `b` in Glue; section 17, Glue types and a univalent
  universe (b2a). Sort: row (Glue types and a univalent universe (b2c))
  added.
- Angiuli et al., MSCS 31(4) (2021), section 2.7, p. 443: "any partial
  element of `A` extends to a total element" is fibrant, a `(−1)`-type, and
  equivalent to `Contractible(A)`, remarked without proof; section 17, Glue
  types and a univalent universe (c1b). Sort: in row (Glue types and a
  univalent universe (c1b)).
- Orton and Pitts, arXiv 1712.04864v4, Corollary 6.14, p. 22: from
  `(A, α) : Fib(Γ|Φ)`, `(B, β) : Fib Γ` and a map
  `f : (x : Γ)(v : [Φ x]) → A(x, v) → B x`, a `(G, γ) : Fib Γ` with
  `(A, α) = (G, γ)[ι]`, by strict glueing (Theorem 6.12, p. 21, which asks
  `f` to be an equivalence) and ax9; section 17, Glue types and a univalent
  universe (c4b). Sort: present, TypeTheory/GlueAligned
  (`glue_kan_aligned_restrict`).
- Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, p.
  16, Remark: the equivalence of a line `E` also as
  `transpⁱ (Equiv A E) id_A`; section 17, Glue types and a univalent
  universe (d4d2). Sort: dropped, a remark giving another construction of
  the equivalence of (Glue types and a univalent universe (d4d2)).
- The same, section 8.3, p. 21: with tiny and small sets, `U₀ ⊆ U₁` and the
  code of `U₀` a term of `U₁`; section 17, Glue types and a univalent
  universe (d1). Sort: row (Glue types and a univalent universe (d6)) added.
- Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450: the full
  univalence axiom from `ua(f)` and `uaβ(f)`, by Licata's internal argument;
  section 17, Glue types and a univalent universe (f1). Sort: row (Glue
  types and a univalent universe (f5)) added.
- Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Remark 7.5, p.
  25: a Tarski-style universe of CCHM fibrations is univalent by Theorem 7.4
  once path equalities between decoded fibrations give paths between their
  codes, which the genericity of Cohen et al.'s universe supplies; section
  17, Glue types and a univalent universe (f1). Sort: row (Glue types and a
  univalent universe (f5)) added.
- Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.2, p.
  16, Corollary 11: for any `t : (A B : U) → Path U A B → Equiv A B`, each
  `t A B` is an equivalence, from Corollary 10 and the contractible
  `(X : U) × Path U A X`; section 17, Glue types and a univalent universe
  (f3e). Sort: row (Glue types and a univalent universe (f4)) added.
- The same, Appendix B, p. 32: two further proofs of the univalence axiom
  for `Path` from glueing alone, one direct and one through Corollary 10's
  formulation; section 17, Glue types and a univalent universe (f3e). Sort:
  row (Glue types and a univalent universe (f4)) added.
- Licata, Orton, Pitts and Spitters, FSCD 2018, LIPIcs 108, section 6, p.
  22:13: in crisp type theory the CwF of crisp CCHM fibrations models
  univalent foundations once (a) it has Π and inductive types, (b) the
  universe of Theorem 5.2 is fibrant and (c) its classifying fibration is
  univalent; section 17, Glue types and a univalent universe (d5f3e). Sort:
  dropped, a summary in crisp type theory of rows Kan fibrations of cubical
  sets (d1), (d2b2) and Glue types and a univalent universe (d5f3e), (f4),
  (f5).

Klop, CWI Note CS-N8701 (1987), section 1, and Fiore, Plotkin and Turi, LICS 1999, read for section 17's last 34 files (batch 161):

- Klop, CS-N8701, Proposition 1.2 (ii)–(iv), p. 3: confluence iff `↠` weakly
  confluent, self-commuting, or subcommutative; section 17, Abstract
  rewriting (a).
- The same, Definition 1.3 (vi)–(viii) and Theorem 1.6 (iv)–(vi), pp. 3–5:
  inductive, increasing and finitely branching systems; `UN & WN ⇒ Ind`,
  `Ind & Inc ⇒ SN`, `WCR & WN & Inc ⇒ SN`; section 17, Abstract rewriting (b).
- The same, Definition 1.4, pp. 3–4: sub-ARSs, every property of section 1
  preserved downwards; section 17, Abstract rewriting (b).
- The same, Exercise 1.7 (3), (4), p. 6: Hindley's and Staples's one-step
  criteria for two relations to commute; section 17, Abstract rewriting (a).
- The same, Exercise 1.7 (15), p. 8: Newman's `WCR¹ & WN ⇒ SN`; section 17,
  Abstract rewriting (b).
- Fiore, Plotkin and Turi, LICS 1999, author's copy, Theorem 3.2, PDF p. 7:
  the terms of a binding signature a substitution algebra; Theorem 3.3:
  substitution algebras and clones equivalent; Theorems 4.1 and 4.2, PDF
  p. 9: the terms the initial Σ-monoid, Σ-substitution algebras and
  Σ-monoids equivalent; section 17, Syntax with binding (a).
- Hofmann, "Syntax and semantics of dependent types" (1997), p. 17: ECC's
  `Prop` contained in `U₀`; section 17, Models of dependent type theory (d4).
- Ahrens, arXiv 1107.5252v3, Definitions 17 and 18, p. 10: constant and
  terminal modules, and postcomposition of a module with a functor;
  section 17, Syntax with binding.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/TypeTheory/SimpleTypes.v` | matches | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Proposition 7, p. 27, text, 2026-11-07 | the simple types over `B` as a set, by Hedberg |
| `theories/TypeTheory/SimpleLambda.v` | matches | the same, Construction 2, p. 28, text | var, λ and ap, as there |
| `theories/TypeTheory/SimpleLambdaSubst.v` | matches | the same, Construction 2, p. 28, text | substitution extended to λ and ap |
| `theories/TypeTheory/CwFArrow.v` | differs, says so | the same, Definition 22 and Remark 8, pp. 26–27, rendered | closed types in any cwf, in Remark 8's form, named; Remark 8's converse not proved, new absent row (e3b2b3) |
| `theories/TypeTheory/SimpleConversion.v` | differs, says so | the same, Construction 2, p. 28, text | βη closed under the term formers, named |
| `theories/TypeTheory/SimpleLambdaQuot.v` | matches | the same, Construction 2, p. 28, text | HoTT's set quotient, no choice |
| `theories/TypeTheory/LambdaCwF.v` | differs, says so | the same, Proposition 7 and Construction 2, pp. 27–28, and Proposition 4, p. 18, text | substitutions as functions on variables, named |
| `theories/TypeTheory/CwFArrowLaws.v` | matches | the same, Definition 22, pp. 26–27, rendered | the second and fourth equations, from Remark 8's form, as the header says |
| `theories/TypeTheory/LambdaInterp.v` | matches | the same, Proposition 7, pp. 27–28, text | proof steps of the initiality, as cited |
| `theories/TypeTheory/LambdaCwFMor.v` | differs, says so | the same, Definition 22's preservation clause and Proposition 7, p. 27, rendered | any cwf with a ⇒-structure on closed types as target, named; uniqueness in `LambdaCwFInitial` |
| `theories/TypeTheory/PresheafTypes.v` | differs, says so | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.1, p. 45, text, 2026-11-07 | `Ty(Γ)` the presheaves over the elements of `Γ` and substitution by composition, as there; valued in a universe of codes, named; source unread in batch 44 |
| `theories/TypeTheory/PresheafTerms.v` | matches | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.1, p. 45, text, 2026-11-07 | terms as compatible families, substituted by composition; source unread in batch 44 |
| `theories/TypeTheory/PresheafCwF.v` | matches | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.1, p. 45, text, 2026-11-07 | `Γ.σ`, `p`, `v` and `⟨f, M⟩`; the verifications Hofmann leaves, carried out, as the header says; source unread in batch 44 |
| `theories/TypeTheory/Binding.v` | differs, says so | Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2 (LMCS 11, 2015), Example 2.4, p. 5, rendered, and p. 4, 2026-11-07 | any signature and renaming proved directly, named; the example's quotients by β- and βη-equality, unnamed, now named in the header; new absent row Syntax with binding (c3) |
| `theories/TypeTheory/Substitution.v` | differs, says so | the same, Definition 2.1, p. 4, and Example 2.4, p. 5, rendered | the three laws as Definition 2.1; the β and βη quotients now named as not taken; (c3) |
| `theories/TypeTheory/SyntaxMonad.v` | differs, says so | the same, Example 2.4, p. 5, rendered, section 2.3, p. 8, Example 2.14, p. 9 | the Kleisli category as section 2.3; the quotients now named, Example 2.14 added as locator; (c3) |
| `theories/TypeTheory/SyntaxSkewMonoid.v` | matches | the same, Theorem 3.4, p. 16, rendered | Theorem 3.4 (1) at `J_f` and one direction of (3), as cited |
| `theories/Categories/RelativeMonad.v` | matches | the same, Definition 2.1, p. 4, Proposition 2.3 (1), p. 5, rendered; UniMath at `5ed6c6b7`, `Monads/RelativeMonads.v` | the laws are Definition 2.1's and UniMath's `RelMonad_axioms` |
| `theories/Categories/RelativeKleisli.v` | differs, says so | the same, section 2.3, p. 8; UniMath at `5ed6c6b7`, `Kleisli_precat` | the relative adjunction not ported, named; (c3) |
| `theories/Categories/SkewMonoidal.v` | matches | the same, Theorem 3.1 (a)–(e), p. 13, rendered; UniMath at `5ed6c6b7`, `SkewMonoidal/SkewMonoidalCategories.v` | the five laws, as UniMath's |
| `theories/Categories/SkewMonoid.v` | matches | UniMath at `5ed6c6b7`, `SkewMonoidal/CategoriesOfMonoids.v`; Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2 (LMCS 11, 2015), Theorem 3.4 (1), p. 16, rendered | the laws and morphism laws are UniMath's |
| `theories/Categories/PointwiseLan.v` | differs, says so | Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2 (LMCS 11, 2015), section 3.1, p. 12, rendered | the uniqueness of `[θ]` for the laws `[ι] = 1` and `f ∘ [θ] = [f ∘ θ]`, equivalent, named in ledger note 81 and now in the header |
| `theories/Categories/PointwiseLanSets.v` | differs, says so | the same, section 3.1, p. 12, rendered | the instance for sets over a quotient, named; small `J` and cocomplete `D` not proved, (c3) |
| `theories/Categories/LanSkewMonoidal.v` | differs, says so | the same, section 3.2 and Theorem 3.1, pp. 12–13, rendered | each functor's pointwise extension for `Lan_J` as a functor, named |
| `theories/Categories/RelativeSkewMonoid.v` | matches | the same, Theorem 3.4 (1), (2), p. 16, rendered | `μ` by `ι k · μ = k*`, the paper's; Theorem 3.5 not ported, named |
| `theories/Categories/RelativeSkewRoundTrip.v` | differs, says so | the same, Theorem 3.4 (3), p. 16, rendered | a path one way and an isomorphism of skew-monoids the other, for the paper's bijection, named; (c3) |
| `theories/TypeTheory/CwF.v` | differs, says so | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 1, pp. 6–7, rendered p. 6 | the Fam-valued presheaf as types and terms on elements, comprehension as an equivalence, named |
| `theories/TypeTheory/CwFFamilies.v` | wrong result or page | the same, section 2.2, pp. 6–7, rendered p. 6, and the text throughout | cited section 2.2 for the families model, which the paper does not give; now an instance of Definition 1; header, ledger note 89 and map row (a) corrected; the other families files go to the backlog |
| `theories/TypeTheory/CwFSimple.v` | wrong result or page | the same, Definition 9, p. 17, Definition 15 and the paragraph before it, p. 22, rendered | cited Definition 15, whose `L(C)` has contexts lists; the file builds the other option on p. 22, contexts `C`, with types a set `S`; header, ledger note 90 and map row corrected; new absent row Models (a2) |
| `theories/TypeTheory/CwFUnit.v` | differs, says so | the same, Definition 25, p. 36, and Definition 11, p. 20, text | the isomorphism with the terminal presheaf as contractibility, named |
| `theories/TypeTheory/CwFIdentity.v` | differs, says so | the same, Definition 24, p. 35, text | `a = a′` and `c = r` as contractibility of pairs, named |
| `theories/TypeTheory/CwFFamiliesUnitId.v` | wrong result or page | the same, Definitions 24–25, pp. 35–36, and section 2.2, text | the definitions right; "the families model of section 2.2" is not in the paper; header and ledger note 107 corrected |
| `theories/TypeTheory/CwFRenaming.v` | differs, says so | the same, Definition 5, pp. 10–11, Proposition 1 and Construction 2, p. 12, rendered | a ucwf as a cwf with contractible types, named; new absent row Models (e3a2) |
| `theories/TypeTheory/UnitypedTuples.v` | matches | the same, section 3.1, pp. 11–12, text | no numbered result cited; the tuples and projections as there |
| `theories/TypeTheory/CwFRenamingInitial.v` | differs, says so | the same, Proposition 1, p. 12, rendered | uniqueness along paths of contexts, not as equality of morphisms, named; (e3a2) |
| `theories/TypeTheory/SimplyTyped.v` | differs, says so | the same, section 4.1 and Definition 9, p. 17, text | constant types as an equivalence, named |
| `theories/TypeTheory/FreeSCwF.v` | differs, says so | the same, Proposition 4's second construction, p. 18, rendered | lists growing at the head, named |
| `theories/TypeTheory/SimplyTypedTuples.v` | matches | the same, sections 3.1 and 4.1, pp. 11–12, 17–18, text | no numbered result cited; the typed form, as the header says |
| `theories/TypeTheory/FreeSCwFInitial.v` | differs, says so | the same, Proposition 4, p. 18, rendered | uniqueness along context paths, any cwf with `I : B -> Ty(1)` as target, named; (e3a2) |
| `theories/TypeTheory/CwFTransport.v` | matches | no text cited, 2026-11-07 | says original, no statement from a source |
| `theories/TypeTheory/TypeCategory.v` | differs, says so | Ahrens, Lumsdaine and Voevodsky, arXiv 1705.04310v2, Definitions 3.2–3.4, 3.8, Construction 3.10, pp. 6–8, rendered p. 8, 2026-11-07 | the regrouped form only, Construction 3.10 not proved, named; new absent row Models (c4) |
| `theories/TypeTheory/TypeCategoryOfModel.v` | matches | the same, Definition 3.11, Construction 3.13, pp. 8–9 | `nm_qq` is Construction 3.13's map |
| `theories/TypeTheory/TypeCategoryLift.v` | matches | the same, Definitions 3.2, 3.8, pp. 6–8 | supporting lemmas, no numbered result |
| `theories/TypeTheory/SectionTerms.v` | matches | the same, Construction 3.15, p. 9 | terms as sections, as there |
| `theories/TypeTheory/ModelOfTypeCategory.v` | matches | the same, Construction 3.15 and the remark after it, pp. 9–10 | Hofmann's observation, as cited |
| `theories/TypeTheory/TermStructure.v` | wrong result or page | the same, Problems 3.6, 3.16, Construction 3.7, pp. 8–9, rendered p. 8, and p. 3 | `equiv_nm_objext_ts` is Problem 3.6 and Construction 3.7, cited as Problem 3.16; header, ledger note 100 and map row (c2b) corrected |
| `theories/TypeTheory/TermStructurePath.v` | differs, says so | the same, Construction 3.17, p. 9, and p. 10, rendered | the univalence step, as cited; that the paper's proof avoids this direct identity (p. 10) is now named |
| `theories/TypeTheory/TermStructureIso.v` | matches | the same, Construction 3.17, p. 9 | the converse half, Univalence named |
| `theories/TypeTheory/TypeCategoryEquiv.v` | differs, says so | the same, Problems 3.16, 3.18, Constructions 3.17, 3.19, p. 9, and p. 3, rendered | Problem 3.18 itself; the header named a difference that is not one, natural models being the paper's CwF structures; header, ledger note 103 and map row reworded |
| `theories/TypeTheory/ComprehensionCat.v` | differs, says so | Jacobs, *Categorical Logic and Type Theory* (1999), Definition 10.4.2, p. 613, examples p. 614, rendered; UniMath at `5ed6c6b7`, `ComprehensionC.v` | over a functor, cloven, pullbacks for cartesian squares, named; the codomain example is p. 614, example (i), now in UniMath ledger note 73; (c4) |
| `theories/TypeTheory/ComprehensionTypeCat.v` | differs, says so | Ahrens and Lumsdaine, *Displayed Categories*, arXiv 1705.04296v4, Problem 6.3 and Construction 6.4, pp. 20:13–14, text; Jacobs, Exercise 10.4.6, p. 622, text | the map row cited only Jacobs's section 10.4; it now cites Problem 6.3 too; the file proves an equivalence where Definition 6.2 omits the split laws |
| `theories/Categories/ElementsFibration.v` | overstated, reworded | UniMath at `5ed6c6b7`, `DisplayedCats/Fibrations.v`, `is_discrete_fibration`, lines 495–503 | said discrete fibration; only every morphism cartesian and a cleaving are proved, no unique lifts; header and ledger row reworded; (c4) |
| `theories/TypeTheory/CwFCalculus.v` | differs, says so | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 5.1.2, pp. 31–34, text, and section 5.3.3, p. 43, text, 2026-11-07 | the raw syntax, per, preservation, congruence and conversion rules and the base type rule as pp. 32–34; the added rules and annotations named as this file's. Said Theorem 10 adds the unit and identity rules; section 5.3.3 adds the identity, unit, Σ and Π rules, now said. Hofmann's section 2.1.6, pp. 12–13, read in batch 46: U-Π-Ty now named beside U-Π, and the unit and Σ codes as analogues p. 13 leaves to the reader |
| `theories/TypeTheory/CwFCalculusBoundary.v` | matches | the same, pp. 32–34, text | the paper states no boundary lemma, as the header says |
| `theories/TypeTheory/CwFTermClasses.v` | matches | the same, Theorem 6, p. 34, text | no numbered result; serves Theorem 6, as cited |
| `theories/TypeTheory/CwFTermCategory.v` | overstated, reworded | the same, Theorem 6, p. 34, and section 5.3.3, p. 43, text | cited Theorem 6's `T`; the calculus has the identity, unit, Σ and Π rules p. 43 adds, so the classes are Theorem 10's `T^{Iext,N₁,Σ,Π,o}`, unnamed. Header, ledger note 172 and map row (e3c1b1) now say so |
| `theories/TypeTheory/CwFTermTypes.v` | overstated, reworded | the same | the same; note 173 |
| `theories/TypeTheory/CwFTermTerms.v` | overstated, reworded | the same | the same; note 174, map row (e3c1b2) |
| `theories/TypeTheory/CwFTermModel.v` | overstated, reworded | the same | the same, note 175; Theorem 6's freeness already named as not proved |
| `theories/TypeTheory/CwFTermLam.v` | matches | the same, Definition 28, p. 40, rendered as text, and p. 43 | `λ` a bijection with inverse `λ⁻¹` for Definition 28's `λ` and `ap`, named in note 178; the rules named as `CwFCalculus`'s |
| `theories/TypeTheory/CwFTermSigma.v` | matches | the same, Definition 26, p. 36, and p. 43, text | as `CwFTermLam`, for Σ |
| `theories/TypeTheory/CwFTermProj.v` | matches | the same | the projections and the Σ-structure, as cited |
| `theories/TypeTheory/CwFTermInterp.v` | matches | the same, Theorem 10, p. 43, text | the paper gives no proof (it refers to [10]); the file is a step of the repository's, cited as such. Hofmann's section 3.5 and Theorem 3.35, pp. 40–41, for the route, read in batch 46 |
| `theories/TypeTheory/CwFTermInterpSub.v` | matches | the same | as `CwFTermInterp` |
| `theories/TypeTheory/CwFTermInterpLaws.v` | matches | the same, and Definition 4, pp. 9–10, text | the equations of a strict morphism, as cited |
| `theories/TypeTheory/CwFTermMor.v` | matches | the same | the strict morphism of Definition 4, preserving `1` and comprehension along paths |
| `theories/TypeTheory/CwFMorUnitId.v` | matches | the same, section 5.2.1, p. 35, and p. 43 after Theorem 10, text | strict preservation on the nose, as there |
| `theories/TypeTheory/CwFTermMorUnitId.v` | matches | the same, Theorem 10, p. 43 | as cited |
| `theories/TypeTheory/CwFMorPi.v` | matches | the same, section 5.3.1, p. 40, text | `Π` and `λ` preserved, `λ⁻¹` derived, named |
| `theories/TypeTheory/CwFTermMorPi.v` | matches | the same, and Theorem 10, p. 43 | as cited |
| `theories/TypeTheory/CwFMorSigma.v` | matches | the same, p. 36 after Definition 26, text | `Σ` and pairing preserved, `fst` derived, named |
| `theories/TypeTheory/CwFTermMorSigma.v` | matches | the same, and Theorem 10, p. 43 | as cited |
| `theories/TypeTheory/CwFMorAgree.v` | differs, says so | the same, p. 10 and Theorem 10, p. 43, text | "small" read as the target's objects a set, named; a step toward uniqueness, cited as such |
| `theories/TypeTheory/CwFMorAgreeExt.v` | matches | the same, Theorem 10, p. 43 | a proof step, cited as such |
| `theories/TypeTheory/CwFMorAgreeUnitId.v` | matches | the same | the same |
| `theories/TypeTheory/CwFMorAgreePi.v` | matches | the same | the same |
| `theories/TypeTheory/CwFMorAgreeSigma.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgree.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeSub.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeUnitId.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreePi.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeSigma.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeCtx.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermUnique.v` | differs, says so | the same | uniqueness as agreement on every class, not yet a path, named |
| `theories/TypeTheory/CwFTermInitial.v` | differs, says so | the same | unique up to agreement, named; `CwFTermContr` gives the path |
| `theories/TypeTheory/CwFMorPath.v` | matches | the same | agreement to equality of strict morphisms, a step, as cited |
| `theories/TypeTheory/CwFTermContr.v` | overstated, reworded | the same, Theorem 10, p. 43, Definition 23, p. 34, Definition 3, p. 9, text | initiality under strict morphisms, the first of Theorem 10's three statements; bi-initiality under pseudo morphisms and democracy unnamed. Header, note 199 and map row (e3c3c4) now say so; (e3c3c5) |
| `theories/TypeTheory/CwFUniverse.v` | matches | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 2.1.6, p. 12, and Definition 3.20, p. 36, text, 2026-11-07 | U-F and El-F; Prop with Prf over it as Definition 3.20 gives them |
| `theories/TypeTheory/CwFUniverseCodes.v` | matches | the same, section 2.1.6, p. 13, text | U-Π and U-Π-Ty, the term formers derived as p. 13 says U-Π-Ty replaces them |
| `theories/TypeTheory/CwFUniverseSigma.v` | matches | the same, p. 13 | the Σ analogue, named as this file's |
| `theories/TypeTheory/CwFUniverseStr.v` | matches | the same, pp. 12–13 | the rules together; U-Π-Ty, which the codes satisfy, now named beside U-Π |
| `theories/TypeTheory/CwFFamiliesUniverse.v` | overstated, reworded | the same, section 2.1.6, pp. 12–13, Definition 3.20 and the set-theoretic model, p. 36, text; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 2.2, pp. 6–7 | cited Definition 3.20 "for the set-theoretic model there", whose universe is the impredicative `Prop = {ff, tt}`; the codes with levels and the hierarchy are the file's, and the families model is not CCD's. Header and note 115 now say so |
| `theories/TypeTheory/CwFFamiliesUniverseCodes.v` | wrong result or page | the same, p. 13; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, section 2.2, pp. 6–7 | the Hofmann rules right; "the families model of section 2.2" is not in the paper, now an instance of Definition 1; note 167 |
| `theories/TypeTheory/CwFFamiliesSigma.v` | wrong result or page | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 26, p. 36, and section 2.2, pp. 6–7, text, 2026-11-07 | the same phrase; Definition 26 right; note 110 |
| `theories/TypeTheory/CwFFamiliesPi.v` | wrong result or page | the same, Definition 28, p. 40 | the same phrase; note 112 |
| `theories/TypeTheory/CwFFamiliesMorphism.v` | wrong result or page | the same, Definition 4, pp. 9–10 | the same phrase; note 120 |
| `theories/TypeTheory/CwFTelescope.v` | wrong result or page | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 3.5 and Theorem 3.35, pp. 40–41, text, 2026-11-07 | cited Theorem 3.35 for the partial interpretation, which section 3.5 defines before it; the theorem is its soundness. Header, note 185 and map row (e3c2b) corrected |
| `theories/TypeTheory/CwFInterp.v` | wrong result or page | the same | the same; Hofmann's for Π-types only, now named |
| `theories/TypeTheory/CwFSound.v` | differs, says so | the same, Theorem 3.35, p. 41 | soundness by induction on derivations, as there; explicit substitution with no substitution lemma named; the theorem's Π-only scope now named. Notes 186–188 and map rows (e3c2c)–(e3c2d2) now read |
| `theories/TypeTheory/CwFSoundSub.v` | matches | the same | as `CwFSound` |
| `theories/TypeTheory/CwFSoundUnitId.v` | matches | the same | the same |
| `theories/TypeTheory/CwFSoundPi.v` | matches | the same | the same |
| `theories/TypeTheory/CwFSoundSigma.v` | matches | the same | the same |
| `theories/TypeTheory/CwFValueSigma.v` | matches | the same | the same |
| `theories/TypeTheory/CwFValueUniv.v` | matches | the same, with section 2.1.6, pp. 12–13 | the same, with the universe |
| `theories/TypeTheory/CwFSoundUniv.v` | matches | the same | the same, rules U-F and El-F |
| `theories/TypeTheory/CwFSoundCodes.v` | matches | the same, p. 13 | the same, U-Π and its Σ analogue |
| `theories/TypeTheory/CwFSoundness.v` | matches | the same | the same; notes 205–207, map rows (e3c4d1)–(e3c4d3) now read |
| `theories/TypeTheory/CwFMorUniv.v` | matches | the same, pp. 12–13; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, pp. 35–36, text | preservation on the nose, which neither source states for universes, as the header says |
| `theories/TypeTheory/CwFMorAgreeUniv.v` | matches | the same; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43 | a step toward uniqueness beyond Theorem 10, named |
| `theories/TypeTheory/CwFMorUnivCodes.v` | matches | the same, p. 13 | as `CwFMorUniv`, for the codes |
| `theories/TypeTheory/CwFMorAgreeUnivCodes.v` | matches | the same | as `CwFMorAgreeUniv` |
| `theories/TypeTheory/CwFTermUniv.v` | overstated, reworded | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 2.1.6, pp. 12–13; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 6, p. 34, and section 5.3.3, p. 43, text, 2026-11-07 | attributed the unit code to section 2.1.6, which has only U-N; and cited Theorem 6's `T` for the term model at `true`, whose calculus has the rules of p. 43 and of the universe. Header now says both |
| `theories/TypeTheory/CwFTermUnivCodes.v` | overstated, reworded | the same, p. 13 | the same `T`; U-Π-Ty now named |
| `theories/TypeTheory/CwFTermMorUniv.v` | matches | the same; Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Theorem 10, p. 43 | as `CwFTermMorUnitId`, beyond Theorem 10, named |
| `theories/TypeTheory/CwFTermMorUnivCodes.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermAgreeUniv.v` | matches | the same | the same |
| `theories/TypeTheory/CwFTermUniqueUniv.v` | matches | the same | neither source states initiality with a universe, as the header says |
| `theories/TypeTheory/CwFTermInitialUniv.v` | matches | the same | the same |
| `theories/Categories/Glue.v` | wrong result or page | Fiore, "Semantic analysis of normalisation by evaluation for typed lambda calculus", PPDP 2002, author's copy (12 pages), section II.2, p. 7, rendered 2026-11-07 | cited pp. 9–10, which give the normalisation function; the glueing category, as the comma category over presheaves, and its terminal object are on p. 7. Header, ledger note 213 and map row (a) now say so |
| `theories/Categories/GlueProducts.v` | wrong result or page | the same, p. 7 | the same pages; Fiore's products over presheaves and a functor preserving limits, here over sets for one preserving binary products, now said |
| `theories/Categories/GlueExponential.v` | wrong result or page | the same, p. 7, and Proposition 6, p. 8 | the same pages, and "written from memory" through the section 17 hint; Fiore's exponential is the pullback written here, the sets being the presheaves on one object. Header now cites p. 7 and Proposition 6 |
| `theories/Categories/PresheafExponential.v` | matches | Leinster, *Basic Category Theory*, arXiv:1612.09375v2, Theorem 6.3.20, printed pp. 165–166, text, 2026-11-07 | the exponential `Â(H_A × Y, Z)` written as natural families; the direct proof named |
| `theories/TypeTheory/SimpleNormal.v` | matches | Abel, *Normalization by Evaluation: Dependent Types and Impredicativity*, Habilitationsschrift, Figure 2.3, printed p. 11, text, 2026-11-07 | without System T's naturals, as the header says |
| `theories/TypeTheory/SimpleNbEModel.v` | matches | the same, section 2.3, printed pp. 10–11; Fiore, "Semantic analysis of normalisation by evaluation for typed lambda calculus", PPDP 2002, author's copy (12 pages), p. 10, rendered | Fiore's part was cited through the section 17 hint; p. 10's presheaf category on contexts and renamings bears it out. Header and note 216 now give the locator |
| `theories/TypeTheory/SimpleNbE.v` | matches | the same; Fiore, p. 1, Corollary 10, p. 9, and (7), p. 10, rendered | properties (1) and (3), cited through the hint at pp. 9–10; they are stated on p. 1 and proved on pp. 9–10, now said |
| `theories/TypeTheory/SimpleNbESound.v` | matches | Abel, section 2.6, printed pp. 15–16, text; Fiore, pp. 1 and 10, rendered; Altenkirch, Hofmann and Streicher, CTCS 1995, author's copy, p. 1, rendered | the relation's two changes named; property (2), cited through the hint, now located, with Fiore's route by glueing named |
| `theories/TypeTheory/Reducibility.v` | wrong result or page | Coquand, arXiv 1810.09367v1, section 3, pp. 4–5, text; Kaposi, Huber and Sattler, FSCD 2019, LIPIcs 131, sections 4–6, pp. 25:8–25:13, text, 2026-11-07 | cited Kaposi, Huber and Sattler's section 4, through the hint, for contexts as a comma; section 4 defines pseudomorphisms, and section 5 glues in the family form, `Con^P Γ := Ty(F Γ)`. The comma form is Coquand's remark on p. 5, now cited; note 218 and map row (d1) too |
| `theories/TypeTheory/ReducibilityCwF.v` | matches | Coquand, the same, section 3, p. 4, Theorem 3.1 and section 4, p. 5, text | the remark of p. 5 checked |
| `theories/TypeTheory/ReducibilityPi.v` | matches | the same, section 3.1, p. 4 | codes for the sets, and the substitution law the source leaves to checking, named |
| `theories/TypeTheory/ReducibilityLam.v` | matches | the same, section 3.1, pp. 4–5 | application as the inverse, named |
| `theories/TypeTheory/CartesianCube.v` | matches | Buchholtz and Morehouse, arXiv 1701.08189v2, Definitions 1 and 2, pp. 5–6, text; Angiuli et al., MSCS 31(4) (2021), p. 427, text; Bezem, Coquand and Huber, TYPES 2013, p. 109, footnote 2, text, 2026-11-07 | the footnote's `I + 2` is the authors' earlier category, as cited |
| `theories/TypeTheory/CubicalSet.v` | wrong result or page | Bezem, Coquand and Huber, TYPES 2013, LIPIcs 26 (2014), pp. 109 and 114, rendered 2026-11-07; Buchholtz and Morehouse, Definition 2, p. 6, and p. 1, rendered 2026-11-11 | the interval as `y{x}` is section 6.1, p. 114, not p. 109, and over their cube category without diagonals. Header, note 223 and map row (a) now say so Re-check (2026-11-11): the presheaf remark is p. 1, not Definition 2; header and note 223 now say so |
| `theories/Categories/RelativeKleisliMor.v` | matches | Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, section 2.3, p. 8, text, 2026-11-07 | only the Kleisli category is cited |
| `theories/TypeTheory/MonotoneBool.v` | differs, says so | Buchholtz and Morehouse, arXiv 1701.08189v2, Proposition 2 and its proof, p. 6, text, 2026-11-07 | the case without reversal, named; the rest of Proposition 2 is a new absent row, Cube categories and cubical sets (b4) |
| `theories/TypeTheory/DedekindCube.v` | matches | the same, Definition 2 and Proposition 2, p. 6 | as `MonotoneBool` |
| `theories/TypeTheory/DeMorganBool.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 3, p. 3, text, 2026-11-07 | the free distributive lattice on `i` and `1 − i` |
| `theories/TypeTheory/DeMorganCube.v` | matches | the same, section 8.1, p. 17; Buchholtz and Morehouse, p. 7, text | `Hom(J, I)` the maps `I → dM(J)`, Kleisli composition |
| `theories/TypeTheory/LatticeTerm.v` | matches | Buchholtz and Morehouse, Definition 2 and Proposition 2, p. 6 | the normal form by Shannon's expansion is the file's, as note 228 says |
| `theories/Categories/ObjectPower.v` | matches | none | cites no work |
| `theories/TypeTheory/CubeUniversal.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 1.2, p. 427, and p. 462, text, 2026-11-07 | stated there without proof, as the header says |
| `theories/TypeTheory/CubeSieve.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 8.3, p. 28, text; Angiuli et al., MSCS 31(4) (2021), p. 462, text, 2026-11-07 | `Ω_dec`, the decidable sieves |
| `theories/TypeTheory/CubeCofibration.v` | differs, says so | Angiuli et al., MSCS 31(4) (2021), Proposition 2, p. 462, text, 2026-11-07 | the Cartesian cubes' case of a proposition about any finite product category with decidable homs into `I`, as the header's description says; the general case is a new absent row, Kan fibrations of cubical sets (a2) |
| `theories/TypeTheory/PresheafLift.v` | matches | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.1, p. 45, text, 2026-11-07 | `Γ.σ`, `p` and `v` |
| `theories/TypeTheory/PresheafSigma.v` | differs, says so | the same, section 4.2, p. 46 | Σ stage-wise; the universe's codes as hypotheses, named, as for `PresheafTypes` in batch 46. No absent row: the codes are a device for sizes, not a part of the result |
| `theories/TypeTheory/PresheafSigmaPair.v` | matches | the same | the term formers Hofmann omits |
| `theories/TypeTheory/PresheafPiData.v` | matches | the same | the fibre of `Π(σ, τ)` at `γ` as natural families over `w : J → I` |
| `theories/TypeTheory/PresheafPi.v` | differs, says so | the same | as `PresheafSigma`, for Π |
| `theories/TypeTheory/PresheafPiSubst.v` | matches | the same | the substitution law Hofmann calls routine |
| `theories/TypeTheory/PresheafPiLam.v` | matches | the same | `λ(M)` and application `f(id, x)` as there |
| `theories/TypeTheory/PresheafPiStr.v` | matches | the same | "dependent function spaces in the strict sense" |
| `theories/TypeTheory/KanFamily.v` | matches | Angiuli et al., MSCS 31(4) (2021), Definition 1, p. 431, rendered; Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 5.7, p. 10, text, 2026-11-07 | tube, cap and composite as in Definition 1 |
| `theories/TypeTheory/KanStructure.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 13, p. 19, text | uniformity as in Definition 13 |
| `theories/TypeTheory/KanSubst.v` | matches | Bezem, Coquand and Huber, TYPES 2013, Theorem 4, p. 118, text; Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 5.8, pp. 10–11 | `α[γ] e p = α e (γ ∘ p)` is on p. 11, inside Definition 5.8 |
| `theories/TypeTheory/CwFStructured.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Definition 5.8 and (5.11)–(5.12), pp. 10–11, text | the same |
| `theories/TypeTheory/KanCwF.v` | matches | the same; Bezem, Coquand and Huber, Theorem 4, p. 118 | `A1 = A` and `(Aσ)τ = A(στ)` with Kan structures |
| `theories/TypeTheory/KanFill.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Lemma 5.10, (5.14)–(5.16), p. 11, text | the connections of their filler, and the diagonal composite used instead, named |
| `theories/TypeTheory/KanSigma.v` | matches | the same, Theorem 5.11, (5.19), p. 12; Bezem, Coquand and Huber, Theorem 6, p. 120, text | fill in `A`, compose in `B` over the filler |
| `theories/TypeTheory/KanCoe.v` | matches | the same, Theorem 5.12, (5.21), p. 13 | `f1 := fill ē α1 p ⊥ elim∅ a1` (the bar, lost in the PDF text, restored by the audit of 2026-11-21) |
| `theories/TypeTheory/KanPiApp.v` | matches | the same; Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 4.2, p. 46 | `f2 u i := f u i (f1 i)` |
| `theories/TypeTheory/KanPiValue.v` | matches | the same, (5.21)–(5.23), p. 13; Bezem, Coquand and Huber, Theorem 5 and its proof, pp. 118–119, text | the family over `f : I − x → K` with its naturality (1) |
| `theories/TypeTheory/KanPiTerm.v` | matches | the same | the same |
| `theories/TypeTheory/KanPi.v` | matches | the same | Theorem 5.12 over the Cartesian cubes, uniformity proved, as the map row says |
| `theories/TypeTheory/PresheafPath.v` | differs, says so | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Theorem 5.15, (5.26)–(5.27), p. 14, and (4.1), p. 6, text | the codes as hypotheses, named, as `PresheafSigma` |
| `theories/TypeTheory/KanJoin.v` | matches | the same, Definition 5.3, (5.4), p. 7, and (5.29), p. 15 | the join of compatible partial elements |
| `theories/TypeTheory/KanPathRead.v` | matches | the same, (4.1), p. 6, and (5.27), p. 14 | |
| `theories/TypeTheory/KanPathProblem.v` | matches | the same, (5.26), p. 14, and (5.29), p. 15 | |
| `theories/TypeTheory/KanPathPoint.v` | matches | the same, (5.29), p. 15 | |
| `theories/TypeTheory/KanPathComp.v` | matches | the same | `α e p' (φ ∨ i = 0 ∨ i = 1) (f' ∪ f0 ∪ f1) (q i)` as there |
| `theories/TypeTheory/KanPath.v` | matches | the same, Theorem 5.15, p. 14, and Definition 5.7, p. 10 | over the cubes, uniformity proved, as the header says |
| `theories/TypeTheory/CubeAxioms.v` | overstated, reworded | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Figure 1, p. 4, Theorems 8.2 and 8.4, pp. 27–28, text; Angiuli et al., MSCS 31(4) (2021), pp. 433–434, text, 2026-11-07 | the header and map row (f) cited ax1 to ax9; ax9, strictness, is not proved, as note 242 said. Both now say so, and ax9 with Theorem 8.2's general case is a new absent row, (f2) |
| `theories/TypeTheory/PresheafUniverse.v` | differs, says so | Hofmann and Streicher, "Lifting Grothendieck universes", unpublished note dated spring 1997, p. 2, text, 2026-11-07 | codes in a set `U0` in place of small sets, whose type is a groupoid, as the header says. No absent row: the codes are a device for sizes, as for `PresheafTypes` in batch 46 |
| `theories/TypeTheory/PresheafUniverseClassify.v` | matches | the same | `sf(F) ≅ Ĉ(F, U)` naturally in `F`, with `χ` and `G` as there, over the codes of `PresheafUniverse` |
| `theories/TypeTheory/PresheafUniverseStr.v` | differs, says so | the same | the codes `uu` and `l0` as hypotheses, named; the note gives no universe structure in a cwf, as the header says |
| `theories/TypeTheory/PresheafCofType.v` | differs, says so | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, "Composition structure", p. 19, text, 2026-11-07 | the codes `cofc` as hypotheses, named; `Γ, φ` a comprehension rather than a subpresheaf, named |
| `theories/TypeTheory/PresheafPartialMap.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 15, p. 20, text | `w` a natural map and `a` an element at `ρ`, in place of terms, as the header says; the same data in the presheaf model |
| `theories/TypeTheory/PresheafGlueFibre.v` | differs, says so | the same, Definition 15 and equations (3), p. 20 | the codes `sigc` and `idc` as hypotheses, named, as `PresheafSigma` |
| `theories/TypeTheory/PresheafPartialMapNat.v` | matches | the same, Definition 15, p. 20 | the two equations that make `glue(φρf, tf, af)` well defined |
| `theories/TypeTheory/PresheafGlueAction.v` | matches | the same | the restriction by cases, as there |
| `theories/TypeTheory/PresheafGlueTop.v` | matches | the same, equations (3), p. 20 | the first equation; the header says the second is elsewhere |
| `theories/TypeTheory/PresheafPartialSubst.v` | matches | the same | parts of the second equation |
| `theories/TypeTheory/PresheafPartialMapSubst.v` | matches | the same | `wσ` in the second equation |
| `theories/TypeTheory/PresheafGlueSubst.v` | matches | the same | the second equation, stated there without proof |
| `theories/TypeTheory/GlueEquivStr.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 16, pp. 20–21, text | uniformity stated as a relation on values, as the header says |
| `theories/TypeTheory/GlueEquivSubst.v` | matches | the same, and Theorem 17, p. 21 | the structure along a substitution, a step toward Theorem 17's equations (3) |
| `theories/TypeTheory/GlueUnglueNat.v` | matches | the same, Definition 15, p. 20 | `unglue` as there; its naturality, which the source does not state, proved |
| `theories/TypeTheory/GlueFamPartial.v` | matches | the same | the partial element `t` of a glued pair |
| `theories/TypeTheory/KanCapRead.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 448, text, 2026-11-07 | `com^{1→0}_B` read back over `x` |
| `theories/TypeTheory/GlueWeakBase.v` | matches | the same | `h : HFiber(f, b)` as the pair of `t` and `ω`, named |
| `theories/TypeTheory/GlueInMor.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 15, p. 20, text | the restriction of glued elements and `unglue` where `φ` holds |
| `theories/TypeTheory/GlueWeak.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 448, text | `wglue (α ↦ h)(b)(β ↦ g)` as there |
| `theories/TypeTheory/GlueEquivCongr.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 16, pp. 20–21, text | the uniformity `eν f = eν(ρf, φf, bf, af, ωf)`, freed from the restricted element |
| `theories/TypeTheory/GlueEquivLift.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 449, text | `f_eq` under `α⟨s'/z⟩`, lifted to `Γ, φ` |
| `theories/TypeTheory/GlueEquivSieve.v` | differs, says so | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 16, pp. 20–21; Angiuli et al., MSCS 31(4) (2021), section 2.7, pp. 442–443, text | the extension `c` is the equivalence structure of Cohen et al.'s Definition 16, not `contr_extend_partial` of contractible fibres, as the header's two citations and note 255 say. The rest is a new absent row, Glue types and a univalent universe (c1b) |
| `theories/TypeTheory/GlueEquivFam.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 449, text | the two components of `c` |
| `theories/TypeTheory/GlueEquivLaws.v` | matches | the same, and `glue_to_fiber`, p. 448 | `c` restricted on `β` and `s = s'` |
| `theories/TypeTheory/GlueIcomProblem.v` | matches | the same, pp. 448–449 | `b'`, the filler at `s'`, taken as the composite itself (note 256) |
| `theories/TypeTheory/GlueIcom.v` | matches | the same, p. 449 | `icom := wglue (α⟨s'/z⟩ ↦ c) (b') [...]` as there |
| `theories/TypeTheory/GlueWeakAt.v` | matches | the same | uniformity, automatic in the source's internal language, proved |
| `theories/TypeTheory/GlueKan.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Theorem 17, p. 21 | `icom_G` as the total structure, from an equivalence structure as in Theorem 17 and `GlueEquivSieve`; uniformity proved, as the header says |
| `theories/TypeTheory/KanAdjustFill.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.7, p. 443, text | the face `β` is `∀z. φ` along the line, as the header says |
| `theories/TypeTheory/KanAdjust.v` | matches | the same | `adjust_com` and its agreement with `pcom` on `β` |
| `theories/TypeTheory/GlueRestrict.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 6.1, Figure 4, p. 13, text | `Glue [1_F ↦ (T, f)] A = T` read under `φ`, as the header says |
| `theories/TypeTheory/GlueAligned.v` | wrong result or page | Angiuli et al., MSCS 31(4) (2021), section 2.11, p. 449, text; Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Theorems 6.8, p. 19, and 6.13, p. 22, rendered, 2026-11-07 | the header is right; map row (c4b) cited Orton and Pitts's Theorem 6.8, the unaligned Glue structure, for the aligning step, which is their Theorem 6.13 (adapting composition structures along `∀(i : I). Φ`). The row now cites 6.13, and the section 17 hint lists it |
| `theories/TypeTheory/FibUniverse.v` | differs, says so | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, Definition 18, p. 21, text, 2026-11-07 | small types as codes, with codes `uf` in `U` as hypotheses, named (note 260); no absent row, as `PresheafUniverse` |
| `theories/TypeTheory/FibDecodeComp.v` | matches | the same, p. 21 | "likewise for the composition structure", which the source does not construct |
| `theories/TypeTheory/FibDecode.v` | matches | the same | `(El T)ρ = (Tρ) id_I` with its composition structure |
| `theories/TypeTheory/FibCode.v` | matches | the same | `⌜A⌝` and `El⌜A⌝ = A`, as a path |
| `theories/TypeTheory/FibCodeDecode.v` | matches | the same | `⌜El T⌝ = T`, as a path |
| `theories/TypeTheory/LineEnds.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, p. 15, text; Angiuli et al., MSCS 31(4) (2021), Definition 1, p. 431 | the product line `Γ, i : I ⊢ E` a special case of the lines here, as the header says |
| `theories/TypeTheory/CoeMap.v` | matches | the same | `f = λx : A. transpⁱ E x`, from any end to any end |
| `theories/TypeTheory/LineGenEl.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, p. 15, text |  |
| `theories/TypeTheory/CoePartial.v` | matches | the same | `u = λx : A. fillⁱ E [] x` for a partial `x`, as the header says |
| `theories/TypeTheory/KanFillValue.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Lemma 5.10, (5.15), p. 11, text, 2026-11-07 | filling stable under re-indexing, compared by values |
| `theories/TypeTheory/CoeExtendUniform.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, pp. 15–16, and Definition 16, p. 21, text | the uniformity of Definition 16 |
| `theories/TypeTheory/CoeFibreUniform.v` | matches | the same |  |
| `theories/TypeTheory/CoeEquivStr.v` | differs, says so | the same; section 5.3, Lemma 7, p. 13, text | coercion given an equivalence structure in the sense of Definition 16, as the header says, where section 7.1 proves `f` an equivalence with contractible fibres; the two are Lemma 7's two directions, now absent row (c1b) |
| `theories/TypeTheory/IdEquivStr.v` | differs, says so | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 16, p. 21 | `e'` an equivalence structure, not a proof that `λx.x` is an equivalence from contractible singletons, as the header says; the rest is row (c1b) |
| `theories/TypeTheory/CoeSameEnds.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | `e` agrees with `e'` under `r = r'`, by values rather than by transport, as the header says |
| `theories/TypeTheory/UnivPartial.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, p. 21, text | decoding over `y c, S` |
| `theories/TypeTheory/UnivCompType.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | the types and base of the composite's Glue |
| `theories/TypeTheory/CpshMapJoin.v` | matches | the same | used there without being stated |
| `theories/TypeTheory/UnivCompMap.v` | matches | the same | `λx.coe^{z:r'→r} T(x)` on `α` and `λx.x` on `r = r'` as one map |
| `theories/TypeTheory/EquivStrSubst.v` | matches | the same | used there without being stated |
| `theories/TypeTheory/EquivStrSides.v` | matches | the same |  |
| `theories/TypeTheory/EquivStrJoin.v` | matches | the same | used there without being stated |
| `theories/TypeTheory/KanFillSubst.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Lemma 5.10, (5.15), p. 11, text |  |
| `theories/TypeTheory/EquivStrTransport.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text |  |
| `theories/TypeTheory/UnivCompStrs.v` | matches | the same | `(λx.coe, e)` and `(λx.x, e')` |
| `theories/TypeTheory/UnivCompEquiv.v` | matches | the same | "agrees with `e'` under `r = r'`" |
| `theories/TypeTheory/FibCodeSubst.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, p. 21, text | "likewise for restrictions" |
| `theories/TypeTheory/UnivCompGlue.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | the composite as Glue, its boundary equations as paths of codes, as the header says |
| `theories/TypeTheory/UnivCompCap.v` | matches | the same | the two boundary equations of a composition structure on `U` |
| `theories/TypeTheory/KanAdjustSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.7, p. 443, text | commutation with substitution, implicit there, proved |
| `theories/TypeTheory/GlueDataSubst.v` | wrong result or page | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, equations (3), p. 20, and Theorem 17, p. 21, text | the composition structure's stability under substitution is Theorem 17, p. 21, which asks equations (3), p. 20, of it; the header cited (3) alone. Header, ledger note and map row now cite Theorem 17 |
| `theories/TypeTheory/GlueWeakSubst.v` | wrong result or page | the same | the same |
| `theories/TypeTheory/GlueValueSubst.v` | wrong result or page | the same | the same |
| `theories/TypeTheory/GlueKanSubst.v` | wrong result or page | the same | the same; map rows (d5f2b1)–(d5f2b2b) also now cite Theorem 17 |
| `theories/TypeTheory/GlueAlignedSubst.v` | matches | the same | equations (3) and Theorem 17 both cited |
| `theories/TypeTheory/UnivCompTypeSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text | "implicitly closed under substitution for the 'shape' context", on p. 428 |
| `theories/TypeTheory/UnivCompMapSubst.v` | matches | the same |  |
| `theories/TypeTheory/KanCase.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, proof of Theorem 7.3, p. 24, text, 2026-11-07 | `C` by cases on the side of a line, for any side, as the header says; a natural line lies on one side without ax1 |
| `theories/TypeTheory/KanCaseSubst.v` | matches | the same | `(C, γ)[⟨id, 0, ∗⟩] = (A, α)` for any map onto one side |
| `theories/TypeTheory/IntervalSides.v` | matches | the same | `C` and `γ` and their ends |
| `theories/TypeTheory/CaseMap.v` | matches | the same | `f'` by cases |
| `theories/TypeTheory/CaseEquivStr.v` | overstated, reworded | the same; Definition 6.7, p. 19, rendered; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 16, pp. 20–21 | Orton and Pitts's `eq` and `idEq` prove `Equiv`, contractible fibres; the file combines equivalence structures, which the header did not say. Header and ledger note 298 now name it; the bridge is absent row (c1b) |
| `theories/TypeTheory/IntervalSidesMap.v` | overstated, reworded | the same | the same, for `eq'` |
| `theories/TypeTheory/IntervalGlue.v` | overstated, reworded | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Theorem 7.3, pp. 23–24, and Definition 6.7, p. 19, text | Theorem 7.3 takes `e : Equiv f`; `line_ty` takes an equivalence structure `E`, unnamed. Header, ledger note 299 and map row (e4) now name it; the theorem as stated is absent row (f1b) |
| `theories/TypeTheory/UaLine.v` | overstated, reworded | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, p. 21 | the same, for `equivToPath` as a code; ledger note 300 |
| `theories/TypeTheory/UaCoerce.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, Theorem 7.4, p. 25, text | `coerce (P, ρ) x a = ρ 0 ⟨x, id⟩ ⊥ elim∅ a`, for the line of IntervalGlue |
| `theories/TypeTheory/UaCoercePath.v` | overstated, reworded | the same; Definition 6.7, p. 19 | the path `f ∼ coerce` as a map over `Γ × I`, by another proof, as the header says; but for an equivalence structure `E` where Theorem 7.4 takes `eq : Equiv f`, unnamed. Header, ledger note 302 and map row (e6b) now name it |
| `theories/TypeTheory/UaPath.v` | overstated, reworded | the same | pointwise, in the path type over `Γ.A`, as the header says; `E` a structure, unnamed, now named in the header, ledger note 303 and map row (f1). Both remainders are absent row (f1b) |
| `theories/TypeTheory/UnglueEquivSieve.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.2, proof of Theorem 9, p. 16, rendered, 2026-11-07 | `t` and `β` from Lemma 7 on `φ`, for a path `ω` that need not be constant |
| `theories/TypeTheory/UnglueEquivFam.v` | matches | the same | `t` and `β` as families over `x` |
| `theories/TypeTheory/UnglueEquivLaws.v` | matches | the same | `t : T [ψ ↦ b]` and `β : Path A u (f t) [ψ ↦ α]`, paths reversed, as the header says |
| `theories/TypeTheory/UnglueEquivFill.v` | matches | the same | the header quoted `α̃ = Comp^i A …`, the LaTeX macro's name; the page prints `fill^i`, now quoted, as in ledger note 306 |
| `theories/TypeTheory/UnglueEquivGlue.v` | matches | the same | `b̃ = glue [φ ↦ t] ã`; the quotation of `α̃` fixed as in `UnglueEquivFill` |
| `theories/TypeTheory/UnglueEquivUniform.v` | matches | the same | stability of judgements in `Γ` as uniformity |
| `theories/TypeTheory/UnglueEquiv.v` | differs, says so | the same; section 5.3, Lemma 7, p. 13 | `unglue` given an equivalence structure, "in the form of their Lemma 7", as the header says, where Theorem 9 states an equivalence; the rest is absent row (c1b) |
| `theories/TypeTheory/UnglueRestrict.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.2, p. 16, rendered | "unglue extends f", as a path of maps over a path of types, as the header says |
| `theories/TypeTheory/UnglueEquivExtends.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Appendix B, p. 32, footnote 11, text | the proof of Theorem 9 extends `f.2`, pointwise |
| `theories/TypeTheory/UnglueEquivRestrict.v` | matches | the same | the same, as one path of structures |
| `theories/TypeTheory/UnglueSubst.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 8.2, equation (3) and the definition of `unglue(φ, w)`, p. 20, text | `unglue` along `σ`; (3) is cited for the types, not a composition structure |
| `theories/TypeTheory/UnglueEquivFamSubst.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.2, proof of Theorem 9, p. 16, rendered | `t` and `β` stable under substitution, by values |
| `theories/TypeTheory/UnglueEquivFillSubst.v` | matches | the same | `ã`, `b̃` and `α̃` stable under substitution, by values |
| `theories/TypeTheory/UnglueEquivSubst.v` | matches | the same | Theorem 9's structure stable under substitution |
| `theories/TypeTheory/CoeExtDecode.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text, 2026-11-07 | "implicitly closed under substitution for the 'shape' context", for coercion's extension in decoded types, by values |
| `theories/TypeTheory/CoeFibPathDecode.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, pp. 15–16, text | the same, for the fibre path |
| `theories/TypeTheory/UpartCoeSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428, text | the same, along a map of cubes |
| `theories/TypeTheory/UnivStrLSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text | `(λx.coe, e)` along a map of cubes |
| `theories/TypeTheory/IdDecodePush.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428, text | the identity's fill and extension, pushed |
| `theories/TypeTheory/UnivStrRSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text | `(λx.x, e')` along a map of cubes |
| `theories/TypeTheory/UnivEquivStrSubst.v` | matches | Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | the joined structure along a map of cubes |
| `theories/TypeTheory/UnivGlueEqvSubst.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definitions 16 and 18, pp. 20–21, text | the quoted uniformity and "simply substitution along y f" as on the page |
| `theories/TypeTheory/GlueAlignedPath.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Theorem 17 and Definition 18, p. 21, text | Theorem 17 cited for the stability of Glue's composition structure, as batch 50 asked |
| `theories/TypeTheory/UnivCodeSubst.v` | matches | the same; Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450 | the composite's code along `h` |
| `theories/TypeTheory/UnivKan.v` | wrong result or page | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, p. 21, text; Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450; Licata, Orton, Pitts and Spitters, FSCD 2018, LIPIcs 108, Theorems 3.1, p. 22:7, and 5.2, p. 22:11, and section 6, p. 22:13, text; Orton and Pitts, arXiv 1712.04864v4, Theorem 8.4, p. 28, text | the header and ledger note 291 are right; map row (d5f3e) also cited Licata et al.'s Theorems 3.1 (no internal universe) and 5.2 (a universe from a tiny interval) and Orton and Pitts's Theorem 8.4 (ax9 for `Ω_dec`), none a Kan structure on the universe. The row now cites Cohen et al. and Angiuli et al.; Licata et al.'s section 6, (b), leaves the fibrancy of their universe open |
| `theories/TypeTheory/UnivCompTypeVal.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Definition 18, p. 21; Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450, text | the decoded data by values |
| `theories/TypeTheory/UnivCompMapVal.v` | matches | Angiuli et al., MSCS 31(4) (2021), p. 428 and section 2.12, p. 450, text | `λx.coe` on `α` and `λx.x` on `r = r'`, by values |
| `theories/TypeTheory/UnivStrLVal.v` | matches | the same | `(λx.coe, e)` by values |
| `theories/TypeTheory/UnivStrRVal.v` | matches | the same | `(λx.x, e')` by values |
| `theories/TypeTheory/UnivEquivStrVal.v` | matches | the same; Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, p. 21 | the joined structure by values |
| `theories/TypeTheory/UnivKanSubst.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, p. 21, after Definition 18, text | "so that U ∈ FTy(Γ)"; its stability under substitution, implicit there, proved, as the header says |
| `theories/TypeTheory/IntervalCof.v` | matches | Orton and Pitts, LMCS 14(4:23) (2018), arXiv 1712.04864v4, proof of Theorem 7.3 and (7.3), p. 24, text | `Φ` and the side of a line, without ax1 and ax2, as the header says |
| `theories/Categories/Adamek.v` | matches | UniMath at `5ed6c6b7`, `Chains/Adamek` (`colimAlgIsInitial`, lines 43–210), read 2026-11-12 | the same hypotheses (initial object, ω-cocontinuous `F`, a colimit of the initial chain); Adámek (1974) as UniMath cites it, as the header says |
| `theories/Categories/Chain.v` | wrong result or page | the same, `Chains/Chains`, `Limits/Graphs/Diagrams`, `Limits/Graphs/Colimits` | cites no numbered result; `mapdiagram` is in `Limits.Graphs.Diagrams` at the pin, not `Colimits`; header and UniMath ledger row corrected |
| `theories/Categories/FunctorAlgebra.v` | matches | the same, `FunctorAlgebras` (sections `Algebra_Definition`, `Nats`, `Lambeks_lemma`) | every named declaration present |
| `theories/Categories/RelativeModule.v` | matches | the same, `Monads/RelativeModules`; Ahrens, arXiv 1107.5252v3, Definitions 9, 14 and 16, pp. 8–10, text, 2026-11-12 | codomain any `E`, as Ahrens; UniMath takes `E = D`, as the header says |
| `theories/Categories/RelativeModuleConstructions.v` | differs, says so | Ahrens, arXiv 1107.5252v3, Definitions 19, 21 and 23, p. 10, text | products of set-valued modules over any index type where Definition 23 has a binary product in any `E`, named; no remainder |
| `theories/Categories/RelativeMonadMor.v` | wrong result or page | the same, Definitions 6 and 7, pp. 7–8, text; UniMath at `5ed6c6b7`, `Monads/RelativeMonads` | Definition 6 runs to p. 8 and `RMon(F)` is the paragraph after it; Definition 7 is the category of ordinary monads; UniMath's `RelMonad_precategory` is `precategory_RelMonad` at the pin. Header corrected |
| `theories/TypeTheory/CoeExtend.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, pp. 15–16, text, 2026-11-12 | `θ₁` read at `i0`, as the square `Q` read at `ρ`, as the header says |
| `theories/TypeTheory/CoeFibrePath.v` | matches | the same, p. 16 | the path `⟨k⟩ (ω(j/k), ⟨j⟩ δ)`, as the extension of `ω` that `EquivStr` asks |
| `theories/TypeTheory/CoeFibreTube.v` | differs, says so | the same, p. 16 | `δ`'s composite from `ρ` to `ρ'` with tube `u a'` on `j = 0`, named |
| `theories/TypeTheory/CoeSquare.v` | differs, says so | the same, p. 15 | `θ₁` filled from any end with the tube on `j = 0` and a total cap, where the source fills from `i1` along the reversed line, named |
| `theories/TypeTheory/CwFMorphism.v` | matches | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 4, pp. 9–10, text, 2026-11-12 | the `Fam`-valued transformation as maps of types and terms, object equalities as paths; the category of p. 10 not claimed (map (e2): laws not proved) |
| `theories/TypeTheory/CwFPi.v` | matches | the same, Definitions 22 and 28 and Remark 8, pp. 26–27 and 40, text | abstraction an equivalence and `ap = λ⁻¹(c)[⟨id, a⟩]`, Remark 8's form, as the header says |
| `theories/TypeTheory/CwFSigma.v` | matches | the same, Definitions 12 and 26, pp. 20 and 36, text | pairing an equivalence, the isomorphism after Definition 26 |
| `theories/TypeTheory/CwFTermPi.v` | matches | the same, Definition 28, p. 40, Theorem 6, p. 34, and Theorem 10, p. 43, text | as `CwFTermLam`; Theorem 10 gives no proof, as the header says |
| `theories/TypeTheory/CwFTermUnitId.v` | matches | the same, Definitions 24 and 25, pp. 35–36, and Theorem 10, p. 43, text | as `CwFTermPi`, for `N₁` and `Iext` |
| `theories/TypeTheory/CwFUniverseHierarchy.v` | matches | Hofmann, "Syntax and semantics of dependent types" (1997), preprint of 54 pages (archived copy of the author's LMU page), section 2.1.6, pp. 12–13, and p. 17, text, 2026-11-12 | "closure under other type formers including another universe"; ECC's `U₀, U₁, …`; cumulativity added, as the header says |
| `theories/TypeTheory/CwFWeaken.v` | matches | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definitions 26 and 28, pp. 36 and 40, text | `⟨γ ∘ p, q⟩` and `⟨id, a⟩` |
| `theories/TypeTheory/FreeLambdaMor.v` | matches | the same, Proposition 4, p. 18, and Construction 2, p. 28, text | the morphism only; uniqueness in `FreeSCwFInitial` |
| `theories/TypeTheory/GlueEquivExtension.v` | overstated, reworded | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, Corollary 10 and footnote 4, p. 16, Lemma 5 and footnote 3, p. 12, footnote 11, p. 32, text, 2026-11-12 | stated as "Corollary 10" but proves the step before Lemma 5, the extension of a partial element; contractibility not proved. Header, note 315 and map (f3e) reworded; new absent row (f3f), and (f4) now over it |
| `theories/TypeTheory/LambdaCwFInitial.v` | differs, says so | Castellan, Clairambault and Dybjer, arXiv 1904.00827v2, Definition 22 and Proposition 7, pp. 26–27, text | uniqueness along paths of contexts, as `FreeSCwFInitial`, named |
| `theories/TypeTheory/LineGenElEnd.v` | matches | Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, section 7.1, p. 15, text | `E(i0) = A` |
| `theories/TypeTheory/NaturalModel.v` | differs, says so | Awodey, arXiv 1406.3219v4, Definitions 1 and 3, pp. 2 and 5, and p. 4, text, 2026-11-12 | representability chosen, as Awodey assumes from p. 5; the pullback pointwise, proved the square (1) in `NaturalModelPullback`, named |
| `theories/TypeTheory/NaturalModelCwF.v` | matches | the same, Proposition 2, p. 5, and pp. 3–4 | both directions of Proposition 2's correspondence |
| `theories/TypeTheory/NaturalModelPullback.v` | matches | the same, Definition 1 and square (1), pp. 2–3 | the fibre condition iff the square (1) is a pullback |
| `theories/TypeTheory/NaturalModelRoundTrip.v` | differs, says so | the same, Proposition 2, p. 5 | the round trips isomorphic on terms, not equal, named; Proposition 2 has no proof there |
| `theories/TypeTheory/NaturalModelUniverse.v` | wrong result or page | the same, pp. 2–5 and section 2, p. 8 | p. 3 does not state that a universe of sets gives a natural model, and nor does the paper; p. 8 only likens `p : Ũ → U` to Voevodsky's universes. Header and note 93 now cite Definitions 1 and 3 and say so |
| `theories/TypeTheory/Newman.v` | matches | Klop, CWI Note CS-N8701 (1987), CWI repository copy, Definition 1.1 (iv), p. 2, Theorem 1.6 (ii), p. 5, Figure 3, p. 6, rendered, 2026-11-12 | Figure 3 is `a ← b ⇄ c → d`; SN as in `NormalForm` |
| `theories/TypeTheory/NormalForm.v` | differs, says so | the same, Definition 1.3 (i)–(v), p. 3, Theorem 1.6 (i), (iii), p. 5, text | strong normalisation as accessibility of the converse, normal forms carried with their reductions, named |
| `theories/TypeTheory/Rewriting.v` | matches | the same, Definition 1.1, p. 2, Proposition 1.2 (i), (v), (vi), p. 3, text | semi-confluence is (v) |
| `theories/TypeTheory/RewritingDiamond.v` | overstated, reworded | the same, Definition 1.1 (iii), (v), p. 2, Exercise 1.7 (1), (2), p. 6, (10), p. 7, text | Hindley's (2) is for any family of pairwise commuting relations, the file for two; header, note 73 and map (a) say so; new absent row Abstract rewriting (a2) |
| `theories/TypeTheory/SignatureMorphism.v` | differs, says so | Ahrens, arXiv 1107.5252v3, Definitions 6, pp. 7–8, and 39, p. 14, text | the relative monad on `Fin` in sets for Ahrens's `Δ : Set → Pre`; morphisms of signatures added, named |
| `theories/TypeTheory/SyntaxModule.v` | differs, says so | the same, Definitions 25, 27, 32, 34 and 35, pp. 11–13, text | the same base, arities a family of binder counts, named |
| `theories/TypeTheory/TermAlgebra.v` | differs, says so | Fiore, Plotkin and Turi, LICS 1999, extended abstract, author's copy (Turi's Edinburgh page), section 2, equation (10) and Theorem 2.1, PDF p. 5, text, 2026-11-12 | scopes a discrete `nat` in place of presheaves on `F`, renaming as `Binding`'s, named |
| `theories/TypeTheory/TermSet.v` | matches | Coq-HoTT at `fd312335`, `Types/IWType` (`istrunc_iwtype`, after Hugunin), read 2026-11-12 | cites no numbered result; the declaration present |
