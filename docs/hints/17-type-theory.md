# Hints: 17. Rewriting and the metatheory of dependent type theory

Hints for the absent original nodes of section 17 of the
[concept map](../concept-map/17-type-theory.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`. Declarations marked "proposed shape"
stand for definitions of absent nodes; a batch may change them, and
updates the later hints when it does.

Two nodes are left: dependent canonicity, the last row of gluing, and
Glue and the universe, the last of the chain cubes, Kan fibrations,
Glue. The landed rows' files and headers hold the routes of the rest.

## Abstract rewriting (a2)

No existing section; starts "Abstract rewriting". Over the landed (a),
whose `hindley_rosen` is the two-relation case.

**Statements.**

- F1. Klop, Exercise 1.7 (2), printed p. 6 (PDF 10), credited there to
  Hindley [64]: for an ARS `⟨A, (→α)α∈I⟩` in which `→α` commutes with
  `→β` for all `α, β ∈ I`, the union `→ = ∪α∈I →α` is confluent. Klop
  gives no proof.
- F2. Definitions, Klop, Definition 1.1, printed p. 2 (PDF 6): (iii)
  `α` commutes with `β` if `↠α` and `↠β` commute weakly; (vi) `→` is
  confluent if it is self-commuting.

The hypothesis covers `α = β`, so each `→α` is confluent (F2 (vi)).
Quince's `Commute` and `IsConfluent` agree with F2: an `R`-reduct and
an `S`-reduct of one element are joined by an `S`-reduction and an
`R`-reduction; `IsConfluent R` is definitionally `Commute R R`
(checked: `Example commute_self_of_confluent ... : Commute R R := h`).

**Route.**

1. Index the union by a type `I`: `union_family R a b := {i & R i a b}`.
   No decidable equality on `I` is needed.
2. Generalise `isdiamond_either_reduces`: the relation "reduces in some
   `R i`" has the diamond property; the reduct is the one `h i j`
   returns.
3. Close as `hindley_rosen` does: `confluent_of_same_reduces` with
   `confluent_of_diamond`, the two inclusions by `reduces_map` and
   `reduces_flatten`.
4. The existing `hindley_rosen` is the instance `I := Bool`, with
   `commute_sym` for the off-diagonal case. Do not add a second
   declaration of that statement ("One name, one statement",
   `naming.md`); re-proving `hindley_rosen` from the family version is
   optional.

**Lemmas in build order** (all proved).

The union of a family of relations.

```coq
Definition union_family {A I : Type} (R : I -> Relation A) : Relation A
  := fun a b => {i : I & R i a b}.
```

If the `R i` commute pairwise, "reduces in some `R i`" has the
diamond property (a `Local Definition` in the file).

```coq
Local Definition some_reduces : Relation A := fun a b => {i : I & reduces (R i) a b}.

Lemma isdiamond_some_reduces (h : forall i j, Commute (R i) (R j))
  : IsDiamond some_reduces.
Proof.
  intros a b c [i p] [j q].
  exact ((h i j a b c p q).1; ((j; fst (h i j a b c p q).2), (i; snd (h i j a b c p q).2))).
Defined.

Example isdiamond_some_reduces_reduct (h : forall i j, Commute (R i) (R j))
  (a b c : A) (i j : I) (p : reduces (R i) a b) (q : reduces (R j) a c)
  : (isdiamond_some_reduces h a b c (i; p) (j; q)).1 = (h i j a b c p q).1
  := idpath.
```

F1: pairwise commuting relations have a confluent union.

```coq
Theorem hindley_rosen_family (h : forall i j, Commute (R i) (R j))
  : IsConfluent union_family.
Proof.
  refine (confluent_of_same_reduces _ _ (confluent_of_diamond (isdiamond_some_reduces h))).
  - intros a b p. refine (reduces_flatten (reduces_map (fun u v q => _) p)).
    destruct q as [i q]. exact (reduces_map (fun _ _ r => (i; r)) q).
  - intros a b p. refine (reduces_map (fun u v s => _) p).
    destruct s as [i r]. exact (i; reduces_step (R := R i) r).
Defined.
```

Commuting is symmetric.

```coq
Lemma commute_sym {A : Type} {R S : Relation A} (h : Commute R S) : Commute S R.
Proof.
  intros a b c p q. destruct (h a c b q p) as [d [pc pb]]. exact (d; (pb, pc)).
Defined.
```

**Already in Quince.** `RewritingDiamond`: `Commute`, `union_rel`,
`IsDiamond`, `isdiamond_either_reduces`, `hindley_rosen`,
`confluent_of_diamond`, `confluent_of_same_reduces`; `Rewriting`:
`IsConfluent`, `reduces_map`, `reduces_flatten`, `reduces_step`.

**Obstacles.** `reduces_step r` in `(i; reduces_step r)` fails with
"has type `{x : _ & reduces ?R ?a x}`": the relation is not inferred
through the sigma. Give it by name, `reduces_step (R := R i) r`
(`pitfalls.md`, Other tactics: arguments, names and unification, the
entry on implicit arguments not inferred through a definition).

**Split.** None; one file of the four lemmas above.

**Faults in the source.** Exercise 1.7 (2) prints "(Hindley [64 )",
with the closing bracket missing. Harmless.

**Checked against.** Klop, CWI Note CS-N8701, pp. 2, 6 (rendered pages).
Printed pages equal the PDF's except Klop's (PDF − 4) and Jacobs's (PDF −
19). CCD is Castellan, Clairambault and Dybjer, arXiv 1904.00827v2; AHS is
Altenkirch, Hofmann and Streicher, CTCS 1995. The Quince declarations named
were found by `git grep` at `a2c0a23c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Syntax with binding (c4)

No existing section; starts "Syntax with binding". Over (c2), and
(c3d)'s `relmonad_skewmonoid_equiv`.

**Statements.**

- F1. Altenkirch, Chapman and Uustalu, Proposition 2.3 (2), p. 5: a
  monad morphism `σ` between monads `T`, `T'` on `C` restricts to a
  relative monad morphism `σ♭` between `T♭`, `T'♭` on `J`, with
  `σ♭_X = σ_{J X}`.
- F2. Proposition 2.3 (3), p. 5: `(−)♭` is a functor from `Mon(C)` to
  `RMon(J)`. The paper adds that the laws "follow immediately" from
  the monad and monad-morphism laws.
- F3. Theorem 3.5, pp. 17–18, assuming `Lan_J` exists: (1) a morphism of
  relative monads is a morphism of the corresponding skew monoids;
  (2) conversely; (3) the correspondence is an isomorphism of the
  categories of relative monads on `J` and of skew monoids in
  `([J, C], J, ·^J, λ, ρ, α)`. Proof on p. 18: (1) by a ten-line
  calculation; (2) and (3) one sentence each.

**Route.**

1. Monad morphisms are absent from Quince. Define `IsMonadMor` (unit
   and multiplication laws, diagrammatic composition) and `MonadMor` as
   a sigma over `NatTrans`, as `RelMonadMor` is.
2. Derive the Kleisli form `monadmor_bind` from the multiplication law
   and naturality (`bind T k = fmor T k ; μ`).
3. `monadmor_restrict` is then definitional: the restricted unit law is
   the unit law at `J c`, and the restricted Kleisli law is
   `monadmor_bind`. Checked: the definition below typechecks with no
   proof obligations.
4. Identity, composition and `monad_precategory` (Funext, for the
   path of sigma pairs); then `monad_restrict_functor`, whose laws hold
   on components by `idpath`.
5. Theorem 3.5: build `relmonadmor_skewmonoidmor` by F3 (1)'s
   calculation, using the `Lan_J` laws of `LanSkewMonoidal`; its inverse
   by F3 (2); the functor; then a `Catiso` whose object part is
   `relmonad_skewmonoid_equiv` and whose hom part is the bijection of
   the two morphism maps.

**Lemmas in build order.**

A monad morphism: a natural transformation preserving unit and
multiplication.

```coq
Definition IsMonadMor (T T' : Monad C) (σ : NatTrans T T') : Type
  := (forall c : C, cat_comp (monad_unit T c) (σ c) = monad_unit T' c)
     * (forall c : C, cat_comp (monad_mult T c) (σ c)
          = cat_comp (cat_comp (fmor T (σ c)) (σ (T' c))) (monad_mult T' c)).

Definition MonadMor (T T' : Monad C) : Type := {σ : NatTrans T T' & IsMonadMor T T' σ}.
```

`σ ∘ k* = (σ ∘ k)'* ∘ σ`, in diagrammatic order.

```coq
Lemma monadmor_bind {T T' : Monad C} (σ : MonadMor T T') {a b : C} (k : hom a (T b))
  : cat_comp (σ.1 a) (bind T' (cat_comp k (σ.1 b))) = cat_comp (bind T k) (σ.1 b).
Admitted.
```

`Mon(C)`.

```coq
Definition monadmor_id (T : Monad C) : MonadMor T T.
Admitted.

Definition monadmor_comp {T T' T'' : Monad C} (σ : MonadMor T T') (τ : MonadMor T' T'')
  : MonadMor T T''.
Admitted.

Definition monad_precategory `{Funext} : PreCategory.
Admitted.
```

F1: `σ♭_c = σ_{J c}`, in section `Context {C D : PreCategory} (J : Functor C D)`.

```coq
Definition monadmor_restrict {T T' : Monad D} (σ : MonadMor T T')
  : RelMonadMor (monad_restrict J T) (monad_restrict J T')
  := (fun c => σ.1 (J c); (fun c => fst σ.2 (J c), fun c d k => monadmor_bind σ k)).

Example monadmor_restrict_component {T T' : Monad D} (σ : MonadMor T T') (c : C)
  : (monadmor_restrict σ).1 c = σ.1 (J c)
  := idpath.
```

F2.

```coq
Definition monad_restrict_functor `{Funext}
  : Functor (@monad_precategory D _) (@relmonad_precategory C D J _).
Admitted.
```

F3, in section `Context `{fs : Funext} {A C : PreCategory} (J : Functor A C)
(L : forall F : Functor A C, PointwiseLan J F)`, with
`Local Notation V := (lan_skewmonoidal J L)`.

```coq
Definition relmonadmor_skewmonoidmor {T T' : RelMonad J} (α : RelMonadMor T T')
  : SkewMonoidMor V (relmonad_skewmonoid J L T) (relmonad_skewmonoid J L T').
Admitted.

Definition skewmonoidmor_relmonadmor {T T' : RelMonad J}
  (f : SkewMonoidMor V (relmonad_skewmonoid J L T) (relmonad_skewmonoid J L T'))
  : RelMonadMor T T'.
Admitted.

Definition relmonad_skewmonoid_functor
  : Functor (@relmonad_precategory A C J _) (skewmonoid_precategory V).
Admitted.

Theorem relmonad_skewmonoid_catiso
  : Catiso (@relmonad_precategory A C J _) (skewmonoid_precategory V).
Admitted.
```

**Already in Quince.** `Categories/Monad` (`Monad`), `RelativeMonad`
(`RelMonad`, `monad_restrict`, Proposition 2.3 (1)),
`RelativeMonadMor` (`IsRelMonadMor`, `RelMonadMor`,
`relmonad_precategory`), `SkewMonoid` (`SkewMonoid`, `SkewMonoidMor`,
`skewmonoid_precategory`), `LanSkewMonoidal` (`lan_skewmonoidal`),
`PointwiseLan`, `RelativeSkewMonoid` (`relmonad_skewmonoid`,
`skewmonoid_relmonad`), `RelativeSkewEquiv`
(`relmonad_skewmonoid_equiv`), `CategoryIso` (`Catiso`). The header of
`RelativeSkewMonoid` says Theorem 3.5 was not ported.

**Obstacles.** `relmonad_precategory` takes `J` implicitly and a
`Funext` instance; write `@relmonad_precategory C D J _`. A definition
closed by `Admitted` must not carry a `:=` body: write the type, then
`Admitted.`

**Split.**

- (x1) `IsMonadMor`, `MonadMor`, `monadmor_bind`, `monadmor_id`,
  `monadmor_comp`, `monad_precategory`, `monadmor_restrict`,
  `monad_restrict_functor`: Proposition 2.3 (2), (3), p. 5.
- (x2) `relmonadmor_skewmonoidmor`, `skewmonoidmor_relmonadmor`,
  `relmonad_skewmonoid_functor`, `relmonad_skewmonoid_catiso`: Theorem
  3.5, pp. 17–18.

**Faults in the source.** Theorem 3.5 (1), p. 17, names the target skew
monoid "(T, η′, μ′)"; it should be `(T′, η′, μ′)`. Theorem 3.5 (2),
p. 18, names the target relative monad "(T, η′, (−)*′)"; it should be
`(T′, η′, (−)*′)`. Both checked on renders.

**Checked against.** Altenkirch, Chapman and Uustalu, arXiv 1412.7148v2, pp.
5, 17–18 (rendered pages). Printed pages equal the PDF's except Klop's (PDF
− 4) and Jacobs's (PDF − 19). CCD is Castellan, Clairambault and Dybjer,
arXiv 1904.00827v2; AHS is Altenkirch, Hofmann and Streicher, CTCS 1995. The
Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Models of dependent type theory (c5)

No existing section; starts "Models of dependent type theory". Over
(c3).

**Statements.**

- F1. Jacobs (1999), section 10.4, p. 614 (PDF 633), example (ii): for
  `B` with Cartesian products, the simple comprehension category
  `s(B) → B→`, sending `(I, X)` to the projection `I × X → I`.
  "In this example there is no real type dependency."
- F2. The same page, example (iii): for `B` with pullbacks, the
  subobject comprehension category `Sub(B) → B→`, taking a subobject to
  a representing arrow.
- F3. Definition of `s(B)`: Jacobs, section 1.3, pp. 40–41; Definition
  1.3.1, p. 41 (PDF 60). A morphism `(I, X) → (J, Y)` is a pair
  `(u, f)` with `u : I → J`, `f : I × X → Y`; composite of `(u, f)` and
  `(v, g)` is `(v ∘ u, g ∘ ⟨u ∘ π, f⟩)`; identity `(id_I, π′)`; the
  Cartesian lift of `u : I → J` at `(J, Y)` is `(u, π′)`.
- F4. Comprehension categories: Definition 10.4.2, p. 613 (PDF 632);
  the examples first appear in section 9.3, Theorem 9.3.4, p. 539, and
  Example 9.3.6 (i), (iii), pp. 541–542 (text layer only). Section 9.3
  states (iii) for "B with finite limits", p. 614 for "B with
  pullbacks".

The p. 614 heading reads "important examples of (full) comprehension
categories"; both examples are full. Fullness is not part of the row,
but is cheap and is included below.

**Route.**

1. Simple: objects `B * B`, morphisms as F3, composition in Quince's
   diagrammatic order. Prove the category laws with the `bp_pair`
   laws of `BinProduct`.
2. The projection `fst` is a functor with identity and composition
   laws by `idpath` (checked).
3. Cleaving: the lift of `u` at `(J, Y)` is `(u, bp_pr2)`. Its
   cartesian factorisation of `(w, g)` over `v` with `v ; u = w` is
   `(v, g)`.
4. Comprehension: `(I, X) ↦ I × X`, its projection `bp_pr1`; a morphism
   `(u, f)` goes to `⟨π₁ ; u, f⟩`. For `cm_pullback`, compare an
   arbitrary cartesian morphism with the chosen lift by
   `cartesian_lift_iso`; the lift's square `I × Y → J × Y` over
   `I → J` is a pullback; transport along the isomorphism. Lemmas:
   `iscartesian_iso`, `iscartesian_comp`.
5. Fullness: a square `(h, u)` from `I × X → I` to `J × Y → J` is the
   image of `(u, h ; π₂)`, since `h = ⟨π₁ ; u, h ; π₂⟩`.
6. Subobject: departure. Quince keeps subobjects as monics (as
   `Logic/Subobject` does), so the total category is the full
   subcategory of the arrow category on monics, and the functor is
   the codomain. Taking isomorphism classes would need a choice of
   representative for "a representing arrow". The cleaving is by
   pullback, monic by `ismonic_pullback`; cartesian morphisms are
   pullbacks by `pullback_iscartesian`, through
   `full_subcategory_pr1`; the comprehension is the inclusion into
   `arrow_category`, so it is full.

**Lemmas in build order**, in a section
`Context {B : PreCategory} (PS : BinProducts B)` with
`Local Notation prod I X := (bp_ob (PS I X))`.

The hom-sets, identity and composite of `s(B)` (F3).

```coq
Definition simple_hom (s t : B * B) : Type
  := hom (fst s) (fst t) * hom (prod (fst s) (snd s)) (snd t).

Definition simple_id (s : B * B) : simple_hom s s
  := (cat_id (fst s), bp_pr2 (PS (fst s) (snd s))).

Definition simple_comp {s t r : B * B} (m : simple_hom s t) (n : simple_hom t r)
  : simple_hom s r
  := (cat_comp (fst m) (fst n),
      cat_comp (bp_pair (PS (fst t) (snd t)) (cat_comp (bp_pr1 _) (fst m)) (snd m)) (snd n)).

Lemma isprecategory_simple
  : @IsPreCategory (B * B) simple_hom simple_id (@simple_comp).
Admitted.

Definition simple_precategory : PreCategory
  := Build_PreCategory (B * B) simple_hom simple_id (@simple_comp) isprecategory_simple.
```

The simple fibration `(I, X) ↦ I` and its cleaving.

```coq
Definition simple_fib : Functor simple_precategory B
  := Build_Functor simple_precategory B fst (fun s t m => fst m)
       (fun s => idpath) (fun s t r m n => idpath).

Example simple_fib_fmor {s t : simple_precategory} (m : hom s t) : fmor simple_fib m = fst m
  := idpath.

Definition simple_cleaving : Cleaving simple_fib.
Admitted.
```

F1: comprehension `(I, X) ↦ (π₁ : I × X → I)`.

```coq
Definition simple_compmor
  : CompMor simple_fib (fun s => prod (fst s) (snd s)) (fun s => bp_pr1 (PS (fst s) (snd s))).
Admitted.

Definition simple_comprehension_str : ComprehensionStr simple_fib
  := @Build_ComprehensionStr _ _ simple_fib _ _ simple_compmor.

Definition simple_comprehension_cat : ComprehensionCat B
  := Build_ComprehensionCat B simple_precategory simple_fib simple_cleaving
       simple_comprehension_str.

Example simple_comprehension_ext (I X : B)
  : cs_ext (cc_str simple_comprehension_cat) ((I, X) : simple_precategory) = prod I X
  := idpath.

Lemma isfull_simple_comprehension_cat : IsFullComprehension simple_comprehension_cat.
Admitted.
```

F2, with monics for subobjects (section `Context {B : PreCategory}`, then
the pullback hypothesis).

```coq
Definition mono_precategory : PreCategory
  := full_subcategory (arrow_category B) (fun e => IsMonic e.2.2).

Definition mono_cod : Functor mono_precategory B
  := functor_compose (full_subcategory_pr1 (arrow_category B) _) codomain_functor.

Example mono_cod_fobj (e : mono_precategory) : mono_cod e = e.1.2.1 := idpath.

Context (pb : forall (a b c : B) (f : hom a c) (g : hom b c),
           {P : B & {p₁ : hom P a & {p₂ : hom P b & IsPullback f g p₁ p₂}}}).

Definition mono_cleaving : Cleaving mono_cod.
Admitted.

Definition mono_compmor : CompMor mono_cod (fun e => e.1.1) (fun e => e.1.2.2).
Admitted.

Definition mono_comprehension_cat : ComprehensionCat B
  := Build_ComprehensionCat B mono_precategory mono_cod mono_cleaving
       (@Build_ComprehensionStr _ _ mono_cod _ _ mono_compmor).

Lemma isfull_mono_comprehension_cat : IsFullComprehension mono_comprehension_cat.
Admitted.
```

**Already in Quince.** `TypeTheory/ComprehensionCat` (`CompMor`,
`ComprehensionStr`, `ComprehensionCat`, `IsFullComprehension`,
`codomain_comprehension_cat`, `isfull_codomain_comprehension_cat`, the
model for step 6); `Categories/Fibration` (`Cleaving`,
`CartesianLift`); `CartesianMorphism` (`IsCartesian`,
`cartesian_lift_iso`, `iscartesian_comp`, `iscartesian_iso`);
`CodomainFibration` (`codomain_functor`, `iscartesian_pullback`,
`pullback_iscartesian`); `Equalizer` (`IsPullback`); `LimitMonic`
(`ismonic_pullback`); `SigmaCategory` (`full_subcategory`,
`full_subcategory_pr1`); `Comma` (`arrow_category`); `BinProduct`,
`Exponential` (`BinProducts`).

**Obstacles.** `Build_ComprehensionStr _ _ simple_fib` misreads its
arguments; use `@Build_ComprehensionStr _ _ simple_fib _ _ m`.
`CwFSimple` already uses `simple_tm`, `simple_cwf`; the `simple_*` names
above do not clash (checked by `git grep -w`), but a file prefix such as
`sfib_` would keep them apart.

**Split.**

- (x1) the simple comprehension category, F1, F3: `simple_hom` …
  `isfull_simple_comprehension_cat`, Jacobs pp. 40–41, 614.
- (x2) the subobject one, F2: `mono_precategory` …
  `isfull_mono_comprehension_cat`, Jacobs p. 614.

**Faults in the source.** None. (Sections 9.3 and 10.4 state the
hypothesis of (iii) differently, finite limits and pullbacks; only
pullbacks are used.)

**Checked against.** Jacobs, *Categorical Logic and Type Theory*, pp. 41,
614 (rendered pages), pp. 539, 541–542, 613 (page text). Printed pages equal
the PDF's except Klop's (PDF − 4) and Jacobs's (PDF − 19). CCD is Castellan,
Clairambault and Dybjer, arXiv 1904.00827v2; AHS is Altenkirch, Hofmann and
Streicher, CTCS 1995. The Quince declarations named were found by `git grep`
at `a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Models of dependent type theory (d1b3)

Continues the "Models of dependent type theory" section begun above.
A short hint: the source's proof is one sentence a session can follow,
and the proof below closes it.

- Locator: CCD, p. 36, the paragraph after Definition 26: "It follows by
  induction on the length of a context that a *contextual* cwf with an
  ℕ₁-structure and a Σ-structure is democratic." (checked on the render;
  italics and the subscript as typeset there). Democracy: Definition 3, p. 9.
- Gap: needs (e3a3)'s `Contextual` and `contextual_ctx_ind`. Blocked on
  (e3a3) only.
- Starting declarations: `unit_ctx_rep` (`CwFDemocratic`), `ctx_rep_ext`
  (`CwFSigmaExt`), `CtxRep`, `Democratic`.

```coq
Theorem democratic_contextual `{Funext} {C : PreCategory} (M : CwF C) (L : Contextual M)
  (N : UnitStr M) (S : SigmaStr M)
  : Democratic M.
Proof.
  exact (contextual_ctx_ind M L (CtxRep M) (unit_ctx_rep M N)
           (fun Δ A r => ctx_rep_ext M S r A)).
Defined.
```

Typechecked against the statement of
`contextual_ctx_ind` given under (e3a3).

**Checked against.** CCD, pp. 9, 36 (rendered pages). Printed pages equal
the PDF's except Klop's (PDF − 4) and Jacobs's (PDF − 19). CCD is Castellan,
Clairambault and Dybjer, arXiv 1904.00827v2; AHS is Altenkirch, Hofmann and
Streicher, CTCS 1995. The Quince declarations named were found by `git grep`
at `a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Models of dependent type theory (d7)

Continues the "Models of dependent type theory" section. Over (d5).

**Statements.**

- F1. Hofmann (1997), section 2.1.3, p. 9: rules N-F, N-I-0, N-I-S
  (formation, `0`, `Suc(M)`), N-E (the recursor
  `R^N_{[n:N]σ}(H_z, [n:N, x:σ]H_s, M) : σ[M/n]` from
  `Γ, n:N ⊢ σ type`, `H_z : σ[0/n]`, `Γ, n:N, x:σ ⊢ H_s : σ[Suc(n)/n]`),
  N-C-0 and N-C-S (its two equations).
- F2. Section 2.1.6, p. 13, rule U-N: `Γ ⊢ N̂ : U`, with term formers
  witnessing that `El(N̂)` behaves like `N`, or instead the equality
  `El(N̂) = N` "if the type theory already contains natural numbers".
- F3. Exercise E3.25, p. 37: define what it means for a model to
  support natural numbers; the set-theoretic model does with
  `N = ω` (text layer).
- F4. Section 4.2, p. 46, last paragraph: "We remark without proof that
  K̂ supports natural numbers and other inductive types" (render; the
  line break in "sup-ports" removed).

**Route.**

1. `NatData`: `N`, `0`, `Suc`, stable under substitution, in the style
   of `UnitStr` (paths, transports along `nat_ty_subst`).
2. The substitution `⟨p, Suc(q)⟩ : Γ.N → Γ.N` (`nat_suc_sub`), and the
   equation `nat_suc_sub_inst` that turns `H_s[⟨⟨id, m⟩, r⟩]` into a
   term of `σ[Suc(m)/n]`. Prove it from `cwf_pair`'s laws
   (`cwf_ext_mor_pair`) and `nat_suc_subst`.
3. `NatElim`: N-E, N-C-0, N-C-S, with `H_s` a term in
   `Γ.N.σ` of type `σ[p ; ⟨p, Suc(q)⟩]`.
4. `UnivNat` as `UnivUnit`, taking Hofmann's equality form of U-N.
   Departure: the alternative with `0̂`, `Ŝuc`, `R̂^N` is not taken.
5. Presheaf model (F4): over `psh_cwf U El K`, given a code `nc : U` and
   `El nc ≃ nat`, take `N` the constant presheaf `codepsh_const _ nc`.
   `0` and `Suc` are pointwise; the recursor at stage `I` and `γ` is
   recursion on the value of `m` there. Naturality holds because `N`'s
   restriction maps are identities. Departure: Quince's presheaf model
   is over codes, so `nat` enters as a code with a hypothesis; Hofmann
   works with all presheaves of sets.

**Lemmas in build order**, in a section
`Context `{Funext} {C : PreCategory} (M : CwF C)` with `Ty`, `Tm` the
local notations of `CwFUnit`.

F1, formation and introduction, stable under substitution.

```coq
Record NatData := {
  nat_ty : forall Γ : C, Ty Γ ;
  nat_ty_subst : forall (Γ Δ : C) (s : hom Δ Γ), ty_subst Ty s (nat_ty Γ) = nat_ty Δ ;
  nat_zero : forall Γ : C, Tm (Γ; nat_ty Γ) ;
  nat_suc : forall Γ : C, Tm (Γ; nat_ty Γ) -> Tm (Γ; nat_ty Γ) ;
  nat_zero_subst : forall (Γ Δ : C) (s : hom Δ Γ),
    transport (fun B => Tm (Δ; B)) (nat_ty_subst Γ Δ s) (tm_subst Ty Tm s (nat_zero Γ))
    = nat_zero Δ ;
  nat_suc_subst : forall (Γ Δ : C) (s : hom Δ Γ) (m : Tm (Γ; nat_ty Γ)),
    transport (fun B => Tm (Δ; B)) (nat_ty_subst Γ Δ s) (tm_subst Ty Tm s (nat_suc Γ m))
    = nat_suc Δ (transport (fun B => Tm (Δ; B)) (nat_ty_subst Γ Δ s) (tm_subst Ty Tm s m)) }.
```

`q : N` in `Γ.N`, and `⟨p, Suc(q)⟩` (with `Context (Nd : NatData)`).

```coq
Definition nat_var (Γ : C) : Tm (cwf_ext M Γ (nat_ty Nd Γ); nat_ty Nd (cwf_ext M Γ (nat_ty Nd Γ)))
  := transport (fun B => Tm (_; B)) (nat_ty_subst Nd _ _ (cwf_p M Γ (nat_ty Nd Γ)))
       (cwf_q M Γ (nat_ty Nd Γ)).

Definition nat_suc_sub (Γ : C) : hom (cwf_ext M Γ (nat_ty Nd Γ)) (cwf_ext M Γ (nat_ty Nd Γ))
  := cwf_pair M (cwf_p M Γ (nat_ty Nd Γ))
       (transport (fun B => Tm (_; B)) (nat_ty_subst Nd _ _ (cwf_p M Γ (nat_ty Nd Γ)))^
          (nat_suc Nd _ (nat_var Γ))).
```

`⟨⟨id, m⟩, r⟩`, then `p`, then `⟨p, Suc(q)⟩`, is `⟨id, Suc(m)⟩`.

```coq
Lemma nat_suc_sub_inst {Γ : C} (P : Ty (cwf_ext M Γ (nat_ty Nd Γ))) (m : Tm (Γ; nat_ty Nd Γ))
  (r : Tm (Γ; ty_subst Ty (cwf_inst M m) P))
  : cat_comp (cwf_pair M (cwf_inst M m) r) (cat_comp (cwf_p M _ P) (nat_suc_sub Γ))
    = cwf_inst M (nat_suc Nd Γ m).
Admitted.
```

F1, elimination and computation.

```coq
Record NatElim := {
  nat_elim : forall (Γ : C) (P : Ty (cwf_ext M Γ (nat_ty Nd Γ)))
    (z : Tm (Γ; ty_subst Ty (cwf_inst M (nat_zero Nd Γ)) P))
    (h : Tm (cwf_ext M _ P; ty_subst Ty (cat_comp (cwf_p M _ P) (nat_suc_sub Γ)) P))
    (m : Tm (Γ; nat_ty Nd Γ)),
    Tm (Γ; ty_subst Ty (cwf_inst M m) P) ;
  nat_elim_zero : forall Γ P z h, nat_elim Γ P z h (nat_zero Nd Γ) = z ;
  nat_elim_suc : forall Γ P z h m,
    transport (fun B => Tm (Γ; B))
      ((ty_subst_comp Ty (cwf_pair M (cwf_inst M m) (nat_elim Γ P z h m))
          (cat_comp (cwf_p M _ P) (nat_suc_sub Γ)) P)^
       @ ap (fun s => ty_subst Ty s P) (nat_suc_sub_inst P m (nat_elim Γ P z h m)))
      (tm_subst Ty Tm (cwf_pair M (cwf_inst M m) (nat_elim Γ P z h m)) h)
    = nat_elim Γ P z h (nat_suc Nd Γ m) }.
```

F2, the code `N̂` with `El(N̂) = N`.

```coq
Record UnivNat (V : UnivStr M) := {
  univ_nat_code : forall Γ : C, Tm (Γ; univ_ty V Γ) ;
  univ_nat_el : forall Γ : C, univ_el V (univ_nat_code Γ) = nat_ty Nd Γ ;
  univ_nat_subst : forall (Γ Δ : C) (s : hom Δ Γ),
    univ_subst V s (univ_nat_code Γ) = univ_nat_code Δ }.
```

F4, in section `Context `{Funext} (U : HSet) (El : U -> HSet)
(K : PreCategory) (nc : U) (El_nc : El nc <~> nat)`.

```coq
Definition psh_nat_data : NatData (psh_cwf U El K).
Admitted.

Definition psh_nat_elim : NatElim (psh_cwf U El K) psh_nat_data.
Admitted.
```

**Already in Quince.** `CwFUnit` (`UnitStr`, the pattern for
`NatData`), `CwFUniverse` (`UnivStr`, `UnivUnit`, `univ_subst`),
`CwFWeaken` (`cwf_inst`), `CwF` (`cwf_pair`), `PresheafTypes`
(`CodePsh`, `codepsh_const`), `PresheafCwF` (`psh_cwf`). No natural
numbers in a cwf exist at `f34319d0`.

**Obstacles.** The first statement of `nat_suc_sub_inst` composed
`cwf_inst M r` with `p`; `r` lives over `Γ`, not over `Γ.N.σ`, and the
build failed with a type mismatch at `cat_comp`. The substitution
into `Γ.N.σ` is `cwf_pair M (cwf_inst M m) r`. No pitfalls entry
applies.

**Split.**

- (x1) `NatData`, `nat_var`, `nat_suc_sub`, `nat_suc_sub_inst`,
  `NatElim`: F1, p. 9, with F3, p. 37.
- (x2) `UnivNat`: F2, p. 13.
- (x3) `psh_nat_data`, `psh_nat_elim`: F4, p. 46.

`NatElim` has no law that `nat_elim` commutes with substitution. A model
of the syntax with `N` needs it; Hofmann's rules leave it implicit. It
is a gap in this hint, to be added to (x1) as a field `nat_elim_subst`
over `cwf_weaken` if a later row needs initiality.

**Faults in the source.** p. 9 derives `n̄ + m̄ = m+n` "by m-fold
application of rule N-C-S followed by N-C-Z"; the rule is named N-C-0
above it. Harmless.

**Checked against.** Hofmann, "Syntax and semantics of dependent types", pp.
9, 13, 46 (rendered pages), p. 37 (page text). Printed pages equal the PDF's
except Klop's (PDF − 4) and Jacobs's (PDF − 19). CCD is Castellan,
Clairambault and Dybjer, arXiv 1904.00827v2; AHS is Altenkirch, Hofmann and
Streicher, CTCS 1995. The Quince declarations named were found by `git grep`
at `a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Models of dependent type theory (e3a3)

Continues the "Models of dependent type theory" section. Over (e3a).

**Statements.**

- F1. CCD, Definition 2 (Contextuality), p. 8: a cwf is contextual iff
  there is a length function `l : C₀ → ℕ` with `l(Γ) = 0` iff `Γ = 1`,
  and `l(Γ) = n+1` iff there are unique `Δ ∈ C₀` and `A ∈ Ty(Δ)` with
  `Γ = Δ · A`, and `l(Δ) = n`.
- F2. P. 12, after Construction 2: "This initial ucwf is contextual."
  No proof.
- F3. P. 18, after Proposition 4: "Just as for ucwfs, the free scwf
  over a set B is contextual." No proof.

F1 can be read with "and `l(Δ) = n`" inside or outside the uniqueness.
This hint reads it outside: the decomposition is unique, and its `Δ`
has length `n`. Either reading gives the induction principle below.
Neither gives `l(Δ · A) = l(Δ) + 1` without `1 ≠ Δ · A`.

**Route.**

1. `IsContextual l` as a product of two logical equivalences, with
   uniqueness as `Contr` of the decompositions; `Contextual` the sigma
   over `l`. Departure: the length function is structure, not merely
   existing, so that induction can compute.
2. `contextual_ctx_ind`: strong induction on `l Γ`; at `S n`, take the
   centre of the `Contr` and transport along `Γ = Δ · A`.
3. Renamings: `renaming_cwf` has contexts `nat` and `cwf_ext n A =
   S n` (Construction 2); length the identity; uniqueness of `(Δ, A)`
   from injectivity of `S` and the unit type of types.
4. Free scwf: contexts `list B`, `cwf_ext Γ A = cons A Γ`, length
   `length`; uniqueness from injectivity of `cons`.

**Lemmas in build order**, in a section
`Context `{Funext} {C : PreCategory} (M : CwF C)`.

F1.

```coq
Definition IsContextual (l : C -> nat) : Type
  := (forall Γ : C, (l Γ = 0%nat) <-> (Γ = cwf_empty M))
     * (forall (Γ : C) (n : nat),
          (l Γ = S n)
          <-> {c : Contr {Δ : C & {A : cwf_ty M Δ & Γ = cwf_ext M Δ A}}
               & l (@center _ c).1 = n}).

Definition Contextual : Type := {l : C -> nat & IsContextual l}.
```

Induction on contexts.

```coq
Definition contextual_ctx_ind (L : Contextual) (P : C -> Type)
  (p0 : P (cwf_empty M)) (pS : forall (Δ : C) (A : cwf_ty M Δ), P Δ -> P (cwf_ext M Δ A))
  : forall Γ : C, P Γ.
Admitted.
```

F2.

```coq
Lemma iscontextual_renaming `{Funext} : IsContextual renaming_cwf (fun n : nat => n).
Admitted.

Definition contextual_renaming `{Funext} : Contextual renaming_cwf
  := ((fun n : nat => n); iscontextual_renaming).

Example contextual_renaming_length `{Funext} : contextual_renaming.1 3%nat = 3%nat := idpath.
```

F3 (needs `From Quince.Hierarchy Require Import List` for `length`).

```coq
Lemma iscontextual_free_scwf `{Funext} (B : HSet)
  : IsContextual (free_scwf B) (fun Γ : list B => length Γ).
Admitted.

Example free_scwf_ext_length `{Funext} (B : HSet) (Γ : list B) (A : B)
  : length (cwf_ext (free_scwf B) Γ A) = S (length Γ)
  := idpath.
```

**Already in Quince.** `CwFRenaming` (`renaming_cwf`), `FreeSCwF`
(`free_scwf`, `fvar`), `CwF`.

**Obstacles.** "The reference list was not found" without
`From Quince.Hierarchy Require Import List`. No pitfalls entry applies.

**Split.**

- (x1) `IsContextual`, `Contextual`, `contextual_ctx_ind`: Definition
  2, p. 8.
- (x2) `iscontextual_renaming`, `contextual_renaming`: p. 12.
- (x3) `iscontextual_free_scwf`: p. 18.

**Faults in the source.** None; F1's reading is ambiguous, as above.

**Checked against.** CCD, pp. 8, 12, 18 (rendered pages). Printed pages
equal the PDF's except Klop's (PDF − 4) and Jacobs's (PDF − 19). CCD is
Castellan, Clairambault and Dybjer, arXiv 1904.00827v2; AHS is Altenkirch,
Hofmann and Streicher, CTCS 1995. The Quince declarations named were found
by `git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with
their proofs `Admitted` unless a proof is shown, in a scratch file outside
the repository.

## Models of dependent type theory (e3b2c)

Continues the "Models of dependent type theory" section. Over (e3b2b1).
Blocked; the pieces below are the parts that stand alone.

**Statements.**

- F1. CCD, Theorem 5, p. 27: the categories CCCs and
  `Scwf^{N₁,×,⇒}_ctx` are equivalent. The latter has small contextual
  scwfs with `N₁`-, `×`- and `⇒`-structures as objects and, as
  morphisms, strict cwf-morphisms preserving the structure on the nose
  (p. 27). Proof: "Straightforward extension of Theorem 3".
- F2. Theorem 3, p. 23: the functors `C` and `L` form an equivalence
  between cartesian categories and `Scwf^{N₁,×}_ctx` (text layer).
- F3. Definition 15, p. 22: `L(C)` (text layer). Lemma 1, p. 21: the
  closed types and terms of an scwf with `N₁` and `×` form a cartesian
  category.
- F4. Definitions 21, 22, p. 26, and Remark 8, p. 27: cartesian closed
  categories with structure, and `⇒`-structures.

**Route.**

1. `C(M)` of an scwf with `N₁`, `×`, `⇒` is cartesian closed: the
   exponential of `A`, `B` is `A ⇒ B`, by Remark 8's
   `Tm(− · A, B) ≅ Tm(−, A ⇒ B)` at the empty context.
2. `L(C)` of a cartesian closed `C` has a `⇒`-structure: `A ⇒ B` the
   exponential, `λ` its transpose through `Π[Γ] × A`.
3. `C(L(C)) ≅ C`. Departure: Quince's `ListContexts` sets
   `Π[A] = 1 × A`, so the source's equality is an isomorphism of
   precategories here.
4. Blocked: the categories CCCs and `Scwf^{N₁,×,⇒}_ctx`, the functors on
   morphisms, `L(C(M)) ≅ M` for contextual `M` (by (e3a3)'s induction),
   and Theorem 3 itself, which has no row.

**Lemmas in build order.**

Step 1 (Lemma 1 with `⇒`). The hint drops an unneeded `IsSimplyTyped`
hypothesis.

```coq
Theorem cartesian_closed_ty_one `{Funext} {C : PreCategory} (M : CwF C) (U : N1Str M)
  (P : ProdStr M) (E : ArrowStr M)
  : CartesianClosed (ty_precategory M (cwf_empty M)).
Admitted.
```

Step 2.

```coq
Definition lcwf_arrow `{Funext} {C : PreCategory} `{hC : IsHSet (cat_ob C)} (one : C)
  (hone : IsTerminal one) (prod : forall a b : C, BinProduct a b) (X : Exponentials prod)
  : ArrowStr (lcwf one hone prod).
Admitted.
```

Step 3.

```coq
Definition catiso_ty_one_lcwf `{Funext} {C : PreCategory} `{hC : IsHSet (cat_ob C)} (one : C)
  (hone : IsTerminal one) (prod : forall a b : C, BinProduct a b)
  : Catiso (ty_precategory (lcwf one hone prod) (cwf_empty (lcwf one hone prod))) C.
Admitted.
```

**Already in Quince.** `CwFProductTypes` (`N1Str`, `ProdStr`),
`CwFArrow` (`ArrowStr`), `CwFTypeCat` (`ty_precategory`), `CwFList`
(`lcwf`), `ListContexts`, `CartesianClosed` (`Exponentials`,
`CartesianClosed`), `CategoryIso` (`Catiso`).

**Obstacles.** Blockers, not tactics. (e2) records "category laws not
proved" for strict cwf-morphisms, so `Scwf^{N₁,×,⇒}_ctx` is not a
precategory in Quince. There is no category of cartesian closed
categories, and Theorem 3 (F2) has no row. `L(C(M)) ≅ M` needs (e3a3).

**Split.**

- (x1) `cartesian_closed_ty_one`: Lemma 1, p. 21, Remark 8, p. 27.
- (x2) `lcwf_arrow`: Definition 15, p. 22, Definition 22, p. 26.
- (x3) `catiso_ty_one_lcwf`: Theorem 3's `C ∘ L`, p. 23.
- (x4) the categories CCCs and `Scwf^{N₁,×,⇒}_ctx`, with the category
  laws of strict morphisms: p. 27.
- (x5) `L(C(M)) ≅ M` for contextual `M`: Theorem 3's proof, p. 23; needs
  (e3a3).
- (x6) the equivalence, F1, p. 27; needs (x1)–(x5).

**Faults in the source.** None found.

**Checked against.** CCD, p. 27 (rendered pages), pp. 21–23, 26–27 (page
text). Printed pages equal the PDF's except Klop's (PDF − 4) and Jacobs's
(PDF − 19). CCD is Castellan, Clairambault and Dybjer, arXiv 1904.00827v2;
AHS is Altenkirch, Hofmann and Streicher, CTCS 1995. The Quince declarations
named were found by `git grep` at `a2c0a23c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Models of dependent type theory (e3c3c6)

Continues the "Models of dependent type theory" section. Over
(e3c3c5). The first part is proved; Theorems 11 and 12 are blocked.

**Statements.**

- F1. CCD, p. 40, after Definition 29 (pseudo cwf-morphisms): "It is
  sufficient to require preservation of application, preservation of
  abstraction then follows." (text layer).
- F2. Theorem 11, p. 43: "The base category of `T^{Iext,N1,Σ,Π,o}` is
  the bifree lccc on one object." It follows from Theorem 9 (the
  biequivalence `LCC ≃ Cwf^{2,Iext,Σ,Π}_dem`, p. 43) and Theorem 10
  (`T^{Iext,N1,Σ,Π,o}` bi-initial, p. 43, "Details appear in [10]").
- F3. Theorem 12, p. 44: equality is undecidable in the bifree lccc on
  one base type. The proof is sketched on p. 44 (an encoding of
  combinatory logic in a context `Γ_CL`) and carried out in [10],
  Castellan, Clairambault and Dybjer, LMCS 13(4), 2017.

**Route.**

1. F1 in Quince's form: `PseudoPreservesPi` gives an isomorphism
   `ppi_iso` and preservation of uncurried application `ppi_unlam`.
   Then `λ` is preserved: apply `pi_lam_equiv`'s section and
   retraction on both sides. Proved below.
2. F2 needs 2-categories, lcccs, Theorem 9 and Theorem 10's
   bi-initiality. None has a row; (e3c3c4) gives strict initiality only.
3. F3 needs combinatory logic and its undecidability. Quince has
   synthetic undecidability (`Logic/Undecidability`, under `EPF`) but no
   combinatory logic.

**Lemmas in build order**, in a section
`Context `{Funext} {C D : PreCategory} {M : CwF C} {N : CwF D}
(P : PseudoCwFData M N) {Q : PiStr M} {Q' : PiStr N}
(h : PseudoPreservesPi P Q Q')`, `Local Notation F := (pm_fun P)`.

F1: `i(F(λ b)) = λ(F b[ρ⁻¹])`.

```coq
Theorem pseudo_preserves_pi_lam {Γ : C} {A : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)}
  (b : cwf_tm M (cwf_ext M Γ A; B))
  : ty_iso_tm N (F Γ) (ppi_iso h Γ A B) (pm_tm P (pi_lam Q b))
    = pi_lam Q' (Γ := F Γ) (A := pm_ty P A) (B := pm_ty_ext P B)
        (tm_subst (cwf_ty N) (cwf_tm N) (pm_rho_inv P Γ A) (pm_tm P b)).
Proof.
  refine ((@eisretr _ _ _ (pi_lam_equiv N Q' _ _ _) _)^ @ _).
  apply ap. refine ((ppi_unlam h Γ A B (pi_lam Q b))^ @ _).
  exact (ap (fun t => tm_subst _ _ _ (pm_tm P t)) (@eissect _ _ _ (pi_lam_equiv M Q _ _ _) b)).
Qed.
```

**Already in Quince.** `CwFPi` (`PiStr`), `CwFPseudoMor`
(`PseudoCwFData`), `CwFPseudoPreserves` (`PseudoPreservesPi`,
`pm_rho_inv`, `pm_ty_ext`), `CwFTypeCat` (`ty_iso_tm`).

**Obstacles.** `pi_lam Q Γ A B b` fails: `Γ`, `A`, `B` are implicit;
write `pi_lam Q b`, and name them for `Q'`. `pi_lam_equiv` takes the
cwf first: `pi_lam_equiv N Q' _ _ _` (`pitfalls.md`, Other tactics:
arguments, names and unification, the entry on positional arguments).

**Split.**

- (x1) `pseudo_preserves_pi_lam`: p. 40. Ready.
- (x2) Theorem 11, p. 43: blocked on 2-categories, lcccs, Theorem 9 and
  bi-initiality (Theorem 10), none with a row.
- (x3) Theorem 12, p. 44: blocked on combinatory logic in Quince and on
  [10], which is not stored.

**Faults in the source.** None found.

**Checked against.** CCD, pp. 40, 43–44 (page text). Printed pages equal the
PDF's except Klop's (PDF − 4) and Jacobs's (PDF − 19). CCD is Castellan,
Clairambault and Dybjer, arXiv 1904.00827v2; AHS is Altenkirch, Hofmann and
Streicher, CTCS 1995. The Quince declarations named were found by `git grep`
at `a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Gluing and normalisation by evaluation

**Statements.**

- Altenkirch, Hofmann and Streicher, "Categorical reconstruction of a
  reduction free normalization proof", CTCS 1995 (LNCS 953), read in
  the authors' PDF, section 1, p. 1: a computable `nf` with
  `M ≃ N ⇒ nf(M) = nf(N)` and `nf(M) ≃ M` for βη-equality `≃`.
  Decidability of `≃` is a consequence. Only p. 1 was read; the text
  layer of that PDF does not extract.
- Fiore, "Semantic analysis of normalisation by evaluation for typed
  lambda calculus", PPDP 2002, read in the author's PDF, p. 1: three
  properties of `nf_{τ,Γ} : L_τ(Γ) -> N_τ(Γ)`. (1) `nf(N) = N` for
  normal `N`; (2) `nf(t) =βη t`; (3) `t =βη t'` implies
  `nf(t) = nf(t')`. On pp. 9–10, terms are interpreted in the glued
  category `Set^{F↓T}↓(s)` over contexts and renamings; the normal form
  is read off by unquote/quote maps (Proposition 9). Corollaries 10, 11
  and 13 and Theorem 12 give properties (3), (2) and (1).
- Coquand, "Canonicity and normalization for dependent type theory",
  arXiv 1810.09367v1, read in the PDF and source. Theorem 3.1 (p. 5):
  the reducibility model `M*` is a model. Its contexts are a context
  `Γ` of `M` with a family of sets over the closed substitutions
  `|Γ|`; its types carry proof-relevant predicates. Theorem 4.1
  (p. 5): in the initial model every closed boolean is `0` or `1`, and
  `0 ≠ 1`. Theorem 6.1 (p. 7): equality in the initial model is
  decidable.
- Kaposi, Huber and Sattler, "Gluing for type theory", FSCD 2019
  (LIPIcs 131, paper 25), read in the published PDF. Gluing works
  along any pseudomorphism of cwfs (section 4, p. 25:8; section 5 and
  Figure 3, pp. 25:10–11). Gluing along the global sections functor
  gives canonicity (sections 6–7, pp. 25:13–14).

**Route.**

1. Artin gluing of `F : S -> M` is the comma category
   `(id_M ↓ F)`: objects `(X, Γ, X -> F Γ)`. `Categories/Comma`
   already gives it. Its terminal object is `(F 1, 1, id)`.
2. For `M` the sets and `F` preserving binary products, the glued
   category has products pointwise. It is cartesian closed when `S`
   is: the exponential of `(X, Γ, x)` and `(Y, Δ, y)` lies over `Γ ⇒ Δ`,
   and pairs a point of `F(Γ ⇒ Δ)` with a map `X -> Y` lying over it, a
   pullback in sets. (This is the textbook construction, here from
   memory; Fiore uses it with presheaves in place of sets.)
3. Presheaf exponentials. Fiore glues into presheaves on contexts and
   renamings, so presheaves must be cartesian closed. No row or file
   has this: `Categories/Presheaf` has products and a terminal object,
   not exponentials. Hofmann (1997, section 4.2, p. 46) gives the
   dependent version, which is `TypeTheory/PresheafPi`'s Π.
4. Simply typed NbE. Define neutral and normal terms (η-long, normal
   at base type only through neutrals) over `SimpleTypes`' arrow
   types. Interpret types in the glued category over `FreeSCwF`'s
   contexts and renamings, so each type has a semantic object and
   unquote/quote maps. `normalise` evaluates and then quotes, and
   Fiore's three properties follow. Decidability of `qtm` follows from
   decidable equality of normal forms.
5. Dependent canonicity. Build Coquand's reducibility model as a cwf
   over `M`. Contexts are comma objects over the global sections
   functor. Types are a type `A` of `M` with a predicate, valued in a
   universe of codes, on the closed terms of `A`. The projection is a
   strict morphism to `M`. Applied to (e3c)'s syntax with booleans,
   initiality gives a section of the projection, and canonicity
   follows as in Theorem 4.1.

**Lemmas in build order.**

```coq
(* (a) Artin gluing *)
(* in a section over F : Functor S M *)
Definition glue_cat : PreCategory := comma (functor_identity M) F.
Definition glue_forget : Functor glue_cat S := comma_pr2 (functor_identity M) F.
Lemma isterminal_glue (t : S) (ht : IsTerminal t)
  : IsTerminal (C := glue_cat)
      ((F t; (t; cat_id (F t))) : comma_ob (functor_identity M) F).
(* over CS : CartesianClosed S and F : Functor S hset_precategory *)
Definition PreservesBinProducts : Type
  := forall a b : S, IsBinProduct (C := hset_precategory)
       (fmor F (bp_pr1 (ccc_prods S CS a b))) (fmor F (bp_pr2 (ccc_prods S CS a b))).
(* with hF : PreservesBinProducts as a section variable *)
Definition glue_binproducts : BinProducts (glue_cat F).
Theorem glue_cartesian_closed : CartesianClosed (glue_cat F).

(* (b) presheaf exponentials *)
Definition presheaf_binproducts : BinProducts (presheaf_precategory K)
  := binproduct_presheaf K.
Definition exponential_presheaf (A B : presheaf_precategory K)
  : Exponential presheaf_binproducts A B.
Definition cartesian_closed_presheaf : CartesianClosed (presheaf_precategory K).

(* (c) simply typed NbE, over B : HSet; T := stype_hset B *)
Inductive ne : list T -> T -> Type :=
| ne_var {Γ : list T} {A : T} : fvar Γ A -> ne Γ A
| ne_app {Γ : list T} {A A' : T} : ne Γ (tarr A A') -> nf Γ A -> ne Γ A'
with nf : list T -> T -> Type :=
| nf_ne {Γ : list T} {b : B} : ne Γ (tbase b) -> nf Γ (tbase b)
| nf_lam {Γ : list T} {A A' : T} : nf (cons A Γ) A' -> nf Γ (tarr A A').
Fixpoint ne_emb {Γ : list T} {A : T} (n : ne Γ A) : ltm B Γ A    (* and nf_emb *)
Global Instance decidablepaths_nf (Γ : list T) (A : T) : DecidablePaths (nf Γ A).
Definition normalise {Γ : list T} {A : T} : qtm B Γ A -> nf Γ A.
Theorem normalise_nf {Γ : list T} {A : T} (m : nf Γ A) : normalise (qcl (nf_emb m)) = m.
Theorem normalise_sound {Γ : list T} {A : T} (t : qtm B Γ A) : qcl (nf_emb (normalise t)) = t.
Corollary decidablepaths_qtm (Γ : list T) (A : T) : DecidablePaths (qtm B Γ A).

(* (d) the reducibility model, over M : CwF C and a universe of codes (U, El) *)
Definition cwf_global : Functor C hset_precategory
  := Build_Functor C hset_precategory (fun Γ => Build_HSet (hom one Γ))
       (fun Γ Δ s g => cat_comp g s) cwf_global_id cwf_global_comp.
Definition canon_ctx : PreCategory := comma (functor_identity hset_precategory) cwf_global.
Definition canon_ty_ob (G : canon_ctx) : HSet
  := Build_HSet {A : Ty G.2.1 & forall xi : G.1, Tm (one; ty_subst Ty (G.2.2 xi) A) -> U}.
Definition canon_cwf : CwF canon_ctx.
Definition canon_proj : CwFMor canon_cwf M.
```

**Already in Quince.**

- `Categories/Comma` (`comma`, `comma_pr1`, `comma_pr2`,
  `comma_square`) is Artin gluing. `Terminal`, `BinProduct`,
  `Exponential` and `CartesianClosed` hold the structures, with
  `cartesian_closed_hset` for sets.
- `Categories/Presheaf` gives `terminal_presheaf` and
  `binproduct_presheaf`, but no exponentials.
- `SimpleTypes`, `SimpleLambda` (`ltm`, `Ren`), `SimpleConversion`
  (`lconv`) and `SimpleLambdaQuot` (`qtm`, `qcl`, `qren`) are the
  terms. `FreeSCwF`'s `fvar` and `fsub` give contexts and renamings.
- `LambdaCwFInitial` gives the initial interpretation that step 4
  evaluates through.
- `CwF`, `CwFMorphism` and the families model are step 5's targets.

**Obstacles.**

- The row's "free cartesian closed categories" needs product and unit
  types. `SimpleTypes` has arrows only, so (e3b2b)'s λ-terms up to βη
  are the free cartesian closed category only after adding `×` and
  `1`. Fiore's normal forms include both. NbE for arrows alone, as
  above, is the first batch.
- Presheaf exponentials are a prerequisite that no row holds (step 3).
  The corrected row lists them.
- Fiore's glued category is over presheaves on `F↓T`. Quince's
  renamings are `FreeSCwF`'s `fsub` lists, not functions on finite
  sets of variables. Check that the category of renamings is a
  `PreCategory` before gluing over it.
- In step 5, Coquand's predicates are arbitrary sets. Quince's `CwF`
  needs types to form a set, so predicates take codes in a universe
  `(U, El)`, as the families model does. The model's universes then
  need codes in `U` for the predicates on codes, again hypotheses.
- Dependent canonicity needs (e3c)'s syntax with booleans, which no
  row defines. It is the last sub-node.

**Split.** (a) Artin gluing and the cartesian closed glued category
over sets, one batch; (b) presheaf exponentials, one batch; (c) simply
typed NbE for arrow types, one or two batches; (d) the reducibility
model as a cwf with Π and its projection, one batch; (e) canonicity,
after (e3c).

Split 2026-10-28 into rows (a) to (e) as above; (a) landed the same
day. `Categories/Glue` has `glue_cat F := comma (functor_identity M) F`
over any `F : Functor S M`, `glue_forget`, `glue_terminal t` and
`isterminal_glue`. `GlueProducts` defines `PreservesBinProducts F PS`
for a chosen `PS : BinProducts S`, not for a cartesian closed record as
the sketch above has it, and over sets the pairing `fpair` into
`F (a × b)` with `fpair_pr1`, `fpair_pr2`, `fpair_ext` and `fpair_map`;
`glue_binproducts` pairs pointwise (`glue_pair`, computing).
`GlueExponential` has `glue_exp_set`, `glue_eval`, `glue_curry` (both
computing), `glue_exponentials` over `ES : Exponentials PS`, and
`glue_cartesian_closed CS F hF`. For (c), `glue_cat F` is built over
any precategory, so the renamings only need to form one.
(b) landed on 2026-10-29 in `Categories/PresheafExponential`: the
exponential `exp_presheaf A B` holds at `c` the natural families
`hom d c -> A d -> B d` (`exp_presheaf_set`, `IsNaturalFamily`),
`eval_presheaf` applies a family at the identity, `lam_presheaf`
curries, and `cartesian_closed_presheaf` uses `terminal_presheaf` and
`presheaf_binproducts := binproduct_presheaf C`. Since
`isbinproduct_presheaf` is opaque, `bp_map` of presheaves does not
compute; `bp_map_presheaf` gives it pointwise. `exp_lam` of
`exponential_presheaf` computes (`exp_lam_presheaf`).
(c) was split on 2026-10-29 into (c1), the normal forms, and (c2),
the evaluation. (c1) landed the same day in `TypeTheory/SimpleNormal`:
the mutual inductives `ne` and `nf` as sketched above, `ne_emb` and
`nf_emb`, `ne_ren` and `nf_ren` with `_ext`, `_id`, `_ren` and
`ne_emb_ren`/`nf_emb_ren` (embedding commutes with renaming), the
erasure `ne_tree`/`nf_tree` to `Binding`'s `LamTree` through
`fvar_index`, and `decidablepaths_nf`, `decidablepaths_ne`,
`ishset_nf`, `ishset_ne`. No `DecidablePaths B` is needed: neutral
terms infer their type (`ne_tree_inj` returns the path of types), so
erasure is injective over any set of base types. `stype_encode` is in
`SimpleTypes`. For (c2), the semantic arrow type should hold natural
families (as `exp_presheaf`), so that `eval` is natural in the
environment and η is sound; `Sem` must be a set, which the base case
`ne Γ (tbase b)` now is. Renamings as functions (`Ren`) compose
definitionally, so the functor laws of the arrow case reduce to the
naturality proof, a proposition.
(c2) was split on 2026-10-29 into (c2), the model and the
normaliser, and (c3), soundness and decidability. (c2) landed the same
day, over `Funext`. `TypeTheory/SimpleNbEModel` has `sem A : RenSet` (a set
in each context with an action of `Ren`), the arrow `exp_renset` of
families satisfying `IsRenNatural`; `sren` with `sren_id`, `sren_comp`;
`rr A : ReflectReify A` bundles `reflect`, `reify` and their naturality
(`reflect_ren`, `reify_ren`), built by `rr_arr`. In `SimpleNbE`, `eval_nat` evaluates
with its naturality `IsEnvNatural` (`eval_ren_env`); `eval_lren`,
`eval_lsubst`, `eval_beta`, `eval_eta`, `eval_conv`; `seval t γ` is its value, `nbe t`
reifies `seval t (env_id Γ)` and `normalise : qtm B Γ A -> nf B Γ A` is its
lift (`normalise_beta` computes). `eval_ne`/`reify_eval_nf` evaluate
embedded normal forms in `env_var ρ`, giving `normalise_nf`.
`normalise_conv` is property (3). For (c3): a relation
`R : ltm B Γ A -> Sem A Γ -> Type` by recursion on `A` (base:
`lconv t (ne_emb n)`; arrow: for every renaming `ρ` and related `u`,
`x`, `R (lapp (lren t ρ) u) (f.1 _ ρ x)`), closed under conversion
and renaming; `reflect` of a neutral convertible to `t` is related to
`t`, and a value related to `t` reifies to a normal form convertible
to `t` (η at arrows); the fundamental lemma relates `lsubst t σ` to
`seval t γ` for related `σ`, `γ`; then `normalise_sound` and
`decidablepaths_qtm` from `decidablepaths_nf`.
(c3) landed on 2026-10-29 in `TypeTheory/SimpleNbESound`, following
Abel's section 2.6 (printed pp. 15-16, rendered), as planned above:
`Glued A t x` with `glued_conv` and `glued_ren` (the arrow case needs no
induction, `lren_lren` and `ren_comp` agreeing), `glued_reflect_reify`
(transparent, so `gluedsub_id_zero` computes), `GluedSub`,
`gluedsub_id`, `glued_fund` (its λ case is a β-step, then
`lren_lsubst` and `lsubst_lsubst`, with `lsubst_beta_sub` for the
renamed substitution), `nbe_sound` (property (2)), `nbe_complete`,
`decidable_lconv`, `normalise_sound`, `equiv_qtm_nf` and
`decidablepaths_qtm`. The row's remaining sub-nodes are (d) and (e);
product and unit types, which Fiore's free cartesian closed category
needs, remain outside every row.
(d) was split on 2026-10-29 into (d1) contexts, types and terms,
(d2) comprehension and the projection, and (d3) Π; (d1) landed the
same day in `TypeTheory/Reducibility`, after Coquand's section 3
(p. 4, rendered). Over `M : CwF C` and `(U, El)`: `cwf_global` (`hom 1
Γ`, acting by `cat_comp g s`), `red_ctx := glue_cat cwf_global` with
`red_sq m y : ξ (f y) = cat_comp (η y) s`; `RedTy G` pairs `A : Ty Γ`
with `forall x, Tm (1; A[ξ x]) -> U`, and `red_ty_fmor m` reads the
predicate along `red_ty_sq` (`ty_subst_comp` and the square);
`RedTm G T` pairs `a : Tm (Γ; A)` with `forall x, El (T.2 x
(a[ξ x]))`, and `red_tm_sub` moves the witness by `transport El (ap
_ (red_tm_sq ...))`. Every equation of closed terms goes through
total terms (`path_tm_total`, `total_transport_fwd`,
`total_tm_fmor_comp`), and every equation of witnesses through
`transport El` along paths of codes, which are all equal since `U` is
a set (`transport_el_path`, `transport_el_three`); a family `fun t =>
El (F t)` does not match `El ?u` in Ltac, so the witnesses are
transported along `El` itself from the start. For (d2): the
comprehension of `(X, Γ, ξ)` by `(A, P)` is `({x : X & {t : Tm (1;
A[ξ x]) & El (P x t)}}, Γ.A, (x, t, _) ↦ cwf_pair (ξ x) t)`, with `p`
`(pr1, cwf_p)` (square by `cwf_p_pair`) and `q` `(cwf_q, witness)`
(`cwf_q_pair`); the equivalence of `cwf_ext_equiv` pairs a
substitution with a term in both parts.
(d2) landed on 2026-10-29 in `TypeTheory/ReducibilityCwF`, as planned
above (Coquand, p. 4, and p. 5 for Theorem 3.1 and the projection,
rendered): `red_ext_set`, `red_ext`, `red_p`, `red_q` (its witness
moved along `red_q_tm`), the inverse `red_pair` (square by
`path_cwf_pair` and `CwFWeaken`'s `cwf_pair_comp`), `red_ext_map_pair`,
`red_pair_ext_map`, `isequiv_red_ext_map` (transparent, so
`cwf_pair red_cwf` computes to `red_pair`), `red_cwf` with terminal
object `glue_terminal (cwf_global M) 1`, and `red_proj : CwFMor red_cwf
M`, every field of which is `idpath`. Transports of terms along a
family of types go through `red_tm_transport_fam_fst` and
`red_tm_transport_fam`; a chain of `transport El` back to the same code
closes by `rewrite <- !transport_pp; apply transport_el_loop` after
`cbn`.
(d3) was split on 2026-10-29 into (d3a), the Π type and its
substitution law, and (d3b), abstraction and the Π-structure; (d3a)
landed the same day in `TypeTheory/ReducibilityPi`, after Coquand's
section 3.1 (p. 4, rendered). It is over `P : PiStr M`, `pic : forall u,
(El u -> U) -> U` and `tmc : Ty 1 -> U` with `El_tmc X : El (tmc X) <~>
Tm (1; X)`; no decoding of `pic` is assumed yet. `ClSig` is the closed
data `{X : Ty 1 & Ty (1.X)}`, `clsig_at A B g := (A[g]; B[g⁺])`, and
`red_pi_pred S Pp Qp w` is `pic (tmc S.1) (c ↦ pic (Pp u) (v ↦ Qp u v
(psh_pi_app P w u)))` with `u := El_tmc _ c`; `path_red_pi_pred` moves it
along a path of closed data by path induction, for predicates agreeing
at terms equal with their types. `red_pi_ty T B` takes at `x` the data
`clsig_at T.1 B.1 (ξ x)`, `T.2 x`, `B.2 (x; u; v)` read along
`red_inst_ty` (`B[g⁺][⟨id, u⟩] = B[⟨g, u⟩]`, from `cwf_inst_weaken`)
and `w` along `pi_ty_subst`. `red_pi_ty_subst` is the law of
`pi_ty_subst` for `red_cwf`: its path of data is `path_clsig`, from
`cwf_weaken_comp` (`(h · s)⁺ = h⁺ · s⁺` along `A[h · s] = A[s][h]`,
through `transport_ext_*`, which carry substitutions out of `1.X`
along paths of `X`) and `red_weaken_snd` (the second part of `m⁺` is
`s⁺`). (d3b) landed the same day in `TypeTheory/ReducibilityLam`,
after section 3.1, pp. 4–5 (rendered), over the decoding `El_pic :
El (pic u b) <~> forall x, El (b x)`, as `CwFFamiliesPi`'s. Its
witness `red_lam_wit` is `red_pi_wit` (`El_pic⁻¹` twice) of `b'` read
along `red_lam_pt` (`b[⟨g, u⟩] = app((λb)[g], u)`, from `red_app_tm`
and `eissect`); `red_lam_wit_equiv` writes the same map as currying,
`equiv_functor_forall_pb (El_tmc _)`, `El_pic⁻¹` twice and
`equiv_transport`, so `isequiv_functor_sigma` makes `red_lam` an
equivalence with no round-trip proof. Stability: `transport_el_pic`
moves an `El_pic⁻¹` witness along any path of codes, given paths of
the domain and family (path induction on the family's path, after
`path_ishprop` replaces the given path); `transport_red_pi_wit` lifts
it to the Π predicate with the hypotheses of `path_red_pi_pred`, so
`red_lam_subst` reuses `red_pi_ty_subst`'s, with the point path
`red_weaken_pt` now a lemma of `ReducibilityPi`. `pres_pi_ty` and
`pres_pi_lam` of `red_proj` are `idpath`.

**Checked against.** Altenkirch, Hofmann and Streicher (1995), p. 1
(rendered); Fiore (2002), pp. 1, 9, 10 (rendered; its text layer
does not extract); Coquand, arXiv 1810.09367v1, pp. 5–7 (text, source
and the rendered p. 6); Kaposi, Huber and Sattler (2019), pp. 25:8–25:14 (text). Step 2's construction is from memory. The statements
typechecked at `05b6a89`.

## Gluing and normalisation by evaluation (c4)

Continues "Gluing and normalisation by evaluation". Over (c2).

**Statements.**

- F1. Fiore (PPDP 2002), p. 10, the list after Corollary 13: for all
  context renamings `ρ : Γ → Γ′`, `(nf_{τ,Γ} t)[ρ] = nf_{τ,Γ′}(t[ρ])`.
  In the paper this is naturality: `nf` is a morphism of
  `Set^{F↓T̃}`.
- F2. Corollary 13, p. 10: for every interpretation `s : T → S` of base
  types in a cartesian closed category, and the universal one
  `f : T → F[T]`, `s-nf_τ = f-nf_τ : L_τ → N_τ` in `Set^{F↓T̃}`. Its
  proof rests on (7), p. 10: `s-nf` fixes normal forms; and on
  Corollary 10, p. 9.

**Route.**

1. F1 by quotient induction, with three existing lemmas: `eval_lren`
   moves the renaming into the environment; `reify_ren` and
   `eval_ren_env` move it out of the value; `reflect_ren` matches the
   two environments pointwise. Proved below.
2. F2. Departure: Quince's normaliser is the one for the trivial
   interpretation (Fiore's "Normalisation algorithm" paragraph, p. 10);
   there is no NbE over an arbitrary cartesian closed category. Fiore's
   argument for F2 is that any such normaliser fixes normal forms and
   is invariant under βη. In Quince that is a uniqueness statement: a
   function on terms up to conversion that fixes normal forms is
   `normalise`. Proved below from `normalise_sound`.

**Lemmas in build order** (all proved), in a section
`Context `{Funext} {B : HSet}` with `Local Notation T := (stype_hset B)`.

The renamed identity environment is the renaming environment.

```coq
Lemma env_ren_env_id {Γ Δ : list T} (ρ : Ren Γ Δ) (A : T) (v : fvar Γ A)
  : env_ren ρ (env_id Γ) A v = env_var ρ A v.
Proof. exact (reflect_ren ρ (ne_var v)). Defined.
```

F1: `nf(t[ρ]) = (nf t)[ρ]`.

```coq
Theorem normalise_ren {Γ Δ : list T} {A : T} (t : qtm B Γ A) (ρ : Ren Γ Δ)
  : normalise (qren t ρ) = nf_ren (normalise t) ρ.
Proof.
  revert t. srapply Quotient_ind_hprop. intro t.
  change (reify (seval (lren t ρ) (env_id Δ)) = nf_ren (reify (seval t (env_id Γ))) ρ).
  refine (ap reify (eval_lren t ρ (env_id Δ)) @ _).
  refine (_ @ (reify_ren ρ _)^).
  refine (ap reify (_ @ (eval_ren_env t (env_id Γ) ρ)^)).
  apply eval_env. intros A0 v. exact (env_ren_env_id ρ A0 v)^.
Qed.
```

F2 in Quince's form.

```coq
Theorem normalise_unique {Γ : list T} {A : T} (n : qtm B Γ A -> nf B Γ A)
  (hn : forall m : nf B Γ A, n (qcl (nf_emb m)) = m)
  : forall t : qtm B Γ A, n t = normalise t.
Proof.
  intro t. exact (ap n (normalise_sound t)^ @ hn (normalise t)).
Defined.
```

**Already in Quince.** `SimpleNbE` (`nbe`, `normalise`, `normalise_nf`,
`normalise_conv`, `eval_lren`, `eval_ren_env`, `eval_env`, `env_id`,
`env_var`, `env_ren`), `SimpleNbEModel` (`reify_ren`, `reflect_ren`),
`SimpleNbESound` (`normalise_sound`, `equiv_qtm_nf`),
`SimpleLambdaQuot` (`qtm`, `qcl`, `qren`), `SimpleNormal` (`nf_ren`,
`nf_emb`, `ishset_nf`, which `Quotient_ind_hprop` needs).

**Obstacles.** None met.

**Split.** None; two theorems and a helper, one file.

**Faults in the source.** None found. The row's second half, "the same
function for every interpretation of the base types", has no direct
counterpart in Quince, which has one interpretation; `normalise_unique`
is the substitute (route step 2).

**Checked against.** Fiore, PPDP 2002, p. 10 (rendered pages). Printed pages
equal the PDF's except Klop's (PDF − 4) and Jacobs's (PDF − 19). CCD is
Castellan, Clairambault and Dybjer, arXiv 1904.00827v2; AHS is Altenkirch,
Hofmann and Streicher, CTCS 1995. The Quince declarations named were found
by `git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with
their proofs `Admitted` unless a proof is shown, in a scratch file outside
the repository.

## Gluing and normalisation by evaluation (c5)

Continues "Gluing and normalisation by evaluation". Over (c3).

**Statements.**

- F1. AHS, section 1, p. 1: "every closed term M with the type
  (o → o) → (o → o) is βη-equivalent to a Church numeral of the form
  λxy.xⁱy for some number i" (render; `xⁱ` is a superscript there).
  Stated as a corollary of normalisation; no proof.

**Route.**

1. Fix a base type `b0 : B`, `o := tbase b0`. The numeral `λxy.xⁱy` is
   `church i`, with body `church_body i` in the context
   `y : o, x : o → o` (the head of the list is the last variable).
2. The numerals are normal: `church_nf i`, with
   `nf_emb (church_nf i) = church i`, so
   `normalise (qcl (church i)) = church_nf i` by `normalise_nf`.
   Proved below.
3. Classify the normal forms (`nf_church_body`): a normal form of base
   type in `y : o, x : o → o` is `nf_ne n`; a neutral at type `o` is
   `y` or `x` applied to a normal form of `o`. Prove a lemma for every
   type index at once (neutral terms in this context have type `o` or
   `o → o`, and at `o → o` are `x`), using `stype_code` to refute the
   other indices.
4. A normal form at `(o → o) → (o → o)` in the empty context is
   `nf_lam (nf_lam m)`, again by `stype_code` (`nf_ne` needs a base
   index). Then `church_complete`: `t = qcl (nf_emb (normalise t))`
   by `normalise_sound`, and step 3.
5. Extra, not in the source: `church_inj`, from step 2 and a count of
   applications on `church_ne`.

**Lemmas in build order**, in a section `Church` inside
the section of (c4), with `Context (b0 : B)`,
`Local Notation ob := (tbase b0 : T)` and
`Local Notation Γxy := (cons ob (cons (tarr ob ob) nil) : list T)`.

`x` and `xⁱy`; the numeral.

```coq
Definition church_x : ltm B Γxy (tarr ob ob)
  := lvar (inl (inr idpath) : fvar Γxy (tarr ob ob)).

Fixpoint church_body (i : nat) : ltm B Γxy ob
  := match i with
     | 0%nat => lzero
     | S k => lapp church_x (church_body k)
     end.

Definition church (i : nat) : ltm B nil (tarr (tarr ob ob) (tarr ob ob))
  := llam (llam (church_body i)).

Example church_two
  : church 2 = llam (llam (lapp church_x (lapp church_x lzero)))
  := idpath.
```

The numerals are normal forms (proved).

```coq
Fixpoint church_ne (i : nat) : ne B Γxy ob
  := match i with
     | 0%nat => ne_var (inr idpath : fvar Γxy ob)
     | S k => ne_app (ne_var (inl (inr idpath) : fvar Γxy (tarr ob ob))) (nf_ne (church_ne k))
     end.

Definition church_nf (i : nat) : nf B nil (tarr (tarr ob ob) (tarr ob ob))
  := nf_lam (nf_lam (nf_ne (church_ne i))).

Lemma ne_emb_church_ne (i : nat) : ne_emb (church_ne i) = church_body i.
Proof. induction i as [|k IH]; [reflexivity | exact (ap (lapp church_x) IH)]. Qed.

Lemma nf_emb_church_nf (i : nat) : nf_emb (church_nf i) = church i.
Proof. exact (ap (fun t => llam (llam t)) (ne_emb_church_ne i)). Qed.

Lemma normalise_church (i : nat) : normalise (qcl (church i)) = church_nf i.
Proof. exact (ap (fun t => normalise (qcl t)) (nf_emb_church_nf i)^ @ normalise_nf _). Qed.
```

Normal forms of `o` in `y : o, x : o → o`; F1; injectivity.

```coq
Theorem nf_church_body (m : nf B Γxy ob) : {i : nat & nf_emb m = church_body i}.
Admitted.

Theorem church_complete (t : qtm B nil (tarr (tarr ob ob) (tarr ob ob)))
  : {i : nat & t = qcl (church i)}.
Admitted.

Theorem church_inj (i j : nat) (e : qcl (church i) = qcl (church j)) : i = j.
Admitted.
```

**Already in Quince.** `SimpleTypes` (`stype`, `stype_code`),
`SimpleLambda` (`ltm`, `lzero`, `lren`), `FreeSCwF` (`fvar`),
`SimpleNormal` (`ne`, `nf_emb`), `SimpleNbE` (`normalise`,
`normalise_nf`), `SimpleNbESound` (`normalise_sound`), `SimpleLambdaQuot`
(`qcl`).

**Obstacles.**

- `Context (o : B)` fails with "Syntax error: [name] expected after
  '('": `o` is composition (`pitfalls.md`, Other tactics: arguments,
  names and unification, first entry). The hint names it `b0`.
- `lvar (inl (inr idpath))` fails with "has type `?A1 + (?a = ?a) + ?B1`
  while it is expected to have type `fvar ?Γ0 ?A0`": `fvar` is a
  `Fixpoint`, so annotate, `(inl (inr idpath) : fvar Γxy (tarr ob ob))`.
- Steps 3–4 invert indexed inductives at fixed indices; match on the
  index through `stype_code`, as `SimpleTypes` does, rather than
  `inversion`.

**Split.**

- (x1) `church_x`, `church_body`, `church`, `church_ne`, `church_nf`,
  `ne_emb_church_ne`, `nf_emb_church_nf`, `normalise_church`,
  `nf_church_body`, `church_complete`: AHS p. 1.
- (x2) `church_inj`: not in the source; optional.

**Faults in the source.** None found.

**Checked against.** AHS, p. 1 (rendered pages). Printed pages equal the
PDF's except Klop's (PDF − 4) and Jacobs's (PDF − 19). CCD is Castellan,
Clairambault and Dybjer, arXiv 1904.00827v2; AHS is Altenkirch, Hofmann and
Streicher, CTCS 1995. The Quince declarations named were found by `git grep`
at `a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Cube categories and cubical sets (b5)

New section: the hint file has no section for the cube rows yet.

**Statements.**

- F1. Buchholtz and Morehouse, arXiv 1701.08189v2, Proposition 1, p. 6:
  the canonical cube category `C_(a,b)` is isomorphic to the monoidal
  subcategory of **Top** generated by `[0, 1]` with respect to the
  language `L_(a,b)`. `C_(a,b)` is defined on the same page (Definition 2)
  as the syntactic category of `Th([0, 1])`, the theory of the
  topological interval with `x ∨ y = max{x, y}`, `x ∧ y = min{x, y}`. The
  paper gives no proof. The paragraph after Proposition 1 says that,
  since the forgetful functor **Top** → **Set** is faithful, the same
  monoidal subcategory arises in **Set**.
- The row is "over (b1)", so the hint states F1 for `L_(wec,∨∧)`, whose
  cube category Quince has as `dedekind_cube` (monotone Boolean
  functions). Departure: Quince reads `C_(wec,∨∧)` through `2`
  (Proposition 2, first sentence, p. 6, cited by `MonotoneBool`), so F1
  here needs the direction "terms equal on `2` are equal on `[0, 1]`".
  The paper proves Proposition 2 by cutting `[0, 1]` into `2` between two
  points. This hint replaces that with Shannon's expansion in any bounded
  distributive lattice, which needs no case split on reals.
- F1 in Quince's form: for every bounded distributive lattice `L` with
  `⊥ ≠ ⊤`, hence for the unit interval of `R` with `Rmin`, `Rmax`, `0`,
  `1`, the map `hom (dcube m) (dcube n) → (L^m → L^n)`, `f ↦ (v ↦ (j ↦
  f̂_j(v)))`, is functorial and is a bijection onto the term functions
  (the tuples of lattice-term functions, the maps the interval
  generates).
- F2 (corollary for row (a)): the same for the Cartesian cubes, the
  language `L_(wec,·)`, through `DedekindCube.cart_to_dedekind`, which is
  injective on morphisms.

**Route.**

1. R1. Evaluate a lattice term in any `L` with `⊓, ⊔, ⊤, ⊥`
   (`lt_eval_lat`). On `Bool` it is `LatticeTerm.lt_eval`.
2. R2. In a distributive lattice, prove that a term in `n + 1` names is
   monotone in the last name, `t(0) ⊔ t(1) = t(1)`, by induction on `t`.
   Then prove Shannon's expansion `t(z) = t(0) ⊔ (z ⊓ t(1))`, also by
   induction on `t`. The meet case uses R2's monotonicity to absorb the
   cross terms `z ⊓ t₁(0) ⊓ t₂(1)`.
3. R3. Prove that two terms with the same `lt_eval` have the same value in
   `L` (`lt_eval_lat_of_bool`), by induction on `n`. Expand both by
   Shannon's expansion. Substitute `⊥` and `⊤` for the last name by
   `lt_bind`, and use `lt_eval_bind` to see that the two substituted
   terms again agree on `2`.
4. R4. Define the extension `mbf_ext f := lt_eval_lat (mbf_nf n f)`. R3
   with `lt_eval_nf` gives `mbf_ext (lt_eval t) = lt_eval_lat t`, and
   with `lt_eval_bind` it gives `mbf_ext_bind`, so `dcube_fun` is a
   functor (`dcube_fun_id`, `dcube_fun_comp`).
5. R5. Faithfulness: at a `0/1`-valued point the extension is `f`, read
   through `Bool → L` (`mbf_ext_bool`). With `⊥ ≠ ⊤` this gives
   `isinj_mbf_ext`.
6. R6. Image: `dcube_hom_terms` gives each morphism as terms, so its
   function is a term function. Conversely, a term function has a mere
   tuple of terms, whose `lt_eval` is a morphism determined uniquely by
   R5. Since `hom` is a set, unique choice out of the truncation gives
   `dcube_term_fun_equiv`.
7. R7. Instance: `R` is a distributive lattice, by cases on
   `ordered_field_trichotomy` in each distributive law. Then the interval
   `unit_ival` is a sub-bounded-lattice, with `0 ≠ 1`.

**Lemmas in build order.**

L1, value in a lattice (definition, not admitted), with tests on `2`:

```coq
Fixpoint lt_eval_lat {L : Type} `{Meet L, Join L, Top L, Bot L} {n : nat} (t : lat_term n)
  (v : Fin n -> L) : L
  := match t with
     | lt_var i => v i
     | lt_top => ⊤
     | lt_bot => ⊥
     | lt_meet s t => lt_eval_lat s v ⊓ lt_eval_lat t v
     | lt_join s t => lt_eval_lat s v ⊔ lt_eval_lat t v
     end.

Lemma lt_eval_lat_bool {n : nat} (t : lat_term n) (v : Fin n -> Bool)
  : lt_eval_lat t v = (lt_eval t).1 v.

Example lt_eval_lat_bool_test
  : lt_eval_lat (lt_join (lt_var (inr tt : Fin 1)) lt_bot) (fun _ => true) = true
  := idpath.
```

L2–L5, in `Context {L : Type} `{IsBoundedLattice L} `{!IsDistributiveLattice L}`:
`t(0) ⊔ t(1) = t(1)`; `t(z) = t(0) ⊔ (z ⊓ t(1))`; terms equal on `2`
are equal in `L`; the extension.

```coq
Lemma lt_eval_lat_mono {n : nat} (t : lat_term (S n)) (v : Fin n -> L)
  : lt_eval_lat t (fin_snoc v ⊥) ⊔ lt_eval_lat t (fin_snoc v ⊤) = lt_eval_lat t (fin_snoc v ⊤).
Lemma lt_eval_lat_shannon {n : nat} (t : lat_term (S n)) (v : Fin n -> L) (z : L)
  : lt_eval_lat t (fin_snoc v z)
    = lt_eval_lat t (fin_snoc v ⊥) ⊔ (z ⊓ lt_eval_lat t (fin_snoc v ⊤)).
Theorem lt_eval_lat_of_bool {n : nat} (s t : lat_term n) (e : lt_eval s = lt_eval t)
  (v : Fin n -> L)
  : lt_eval_lat s v = lt_eval_lat t v.
Definition mbf_ext {n : nat} (f : mono_bool n) (v : Fin n -> L) : L
  := lt_eval_lat (mbf_nf n f) v.
```

L6–L9: the extension of a term's function is the term's value; it
commutes with substitution; at Boolean points it is `f`; it is injective
when `⊥ ≠ ⊤`.

```coq
Lemma mbf_ext_eval `{Funext} {n : nat} (t : lat_term n) (v : Fin n -> L)
  : mbf_ext (lt_eval t) v = lt_eval_lat t v.
Lemma mbf_ext_bind `{Funext} {m n : nat} (σ : Fin m -> mono_bool n) (f : mono_bool m)
  (v : Fin n -> L)
  : mbf_ext (mbf_bind σ f) v = mbf_ext f (fun i => mbf_ext (σ i) v).
Lemma mbf_ext_bool `{Funext} {n : nat} (f : mono_bool n) (v : Fin n -> Bool)
  : mbf_ext f (fun i => if v i then ⊤ else ⊥) = if f.1 v then ⊤ else ⊥.
Theorem isinj_mbf_ext `{Funext} {n : nat} (ne : ⊥ <> (⊤ : L)) (f g : mono_bool n)
  (p : mbf_ext f = mbf_ext g) : f = g.
```

L10–L13, in `Context `{Funext} {L : Type} `{IsBoundedLattice L}
`{!IsDistributiveLattice L} `{IsHSet L}`: the term functions, the functor
on morphisms, and F1 hom-set by hom-set.

```coq
Definition term_fun (m n : nat) : Type
  := {g : (Fin m -> L) -> (Fin n -> L)
      & merely {τ : Fin n -> lat_term m & g = fun v j => lt_eval_lat (τ j) v}}.
Definition dcube_fun {m n : nat} (f : hom (dcube m) (dcube n)) : (Fin m -> L) -> (Fin n -> L)
  := fun v j => mbf_ext (f j) v.
Lemma dcube_fun_id (n : nat) : dcube_fun (cat_id (dcube n)) = idmap.
Lemma dcube_fun_comp {l m n : nat} (f : hom (dcube l) (dcube m)) (g : hom (dcube m) (dcube n))
  : dcube_fun (cat_comp f g) = (fun v => dcube_fun g (dcube_fun f v)).
Theorem dcube_term_fun_equiv (ne : ⊥ <> (⊤ : L)) (m n : nat)
  : hom (dcube m) (dcube n) <~> term_fun m n.
```

L14–L16: the reals and the interval (instances, then F1 at `[0, 1]`).

```coq
Definition unit_ival : Type := {x : R & prod (0 ≤ x) (x ≤ 1)}.
Global Instance isdistributivelattice_R : IsDistributiveLattice R.
(* and Meet, Join, Top, Bot, IsBoundedLattice, IsDistributiveLattice, IsHSet on unit_ival *)
Lemma ival_bot_ne_top : ⊥ <> (⊤ : unit_ival).
Definition dcube_ival_equiv `{Funext} (m n : nat)
  : hom (dcube m) (dcube n) <~> term_fun (L := unit_ival) m n
  := dcube_term_fun_equiv ival_bot_ne_top m n.
```

Tests (checked by `idpath` on `L = Bool`): the extension of the first of
two names at `(1, 0)` is `1`, and of their meet is `0`.

```coq
Example mbf_ext_bool_test
  : mbf_ext (L := Bool) (mbf_var (inl (inr tt) : Fin 2)) (fun i => match i with inl _ => true | inr _ => false end)
    = true
  := idpath.
Example mbf_ext_bool_test2
  : mbf_ext (L := Bool) (mbf_meet (mbf_var (inl (inr tt) : Fin 2)) (mbf_var (inr tt : Fin 2)))
      (fun i => match i with inl _ => true | inr _ => false end)
    = false
  := idpath.
```

By hand: in the five-element lattice `N₅`, which is not distributive, the
distributive law fails although both sides agree on `2`. So L4 needs
`IsDistributiveLattice`.

**Already in Quince.**

- `TypeTheory/LatticeTerm.v`: `lat_term`, `lt_bind`, `lt_eval`,
  `lt_eval_bind`, `mbf_restrict`, `mbf_nf`, `lt_eval_nf`,
  `dcube_hom_terms`, `dcube_comp_terms`. `MonotoneBool.v`: `mono_bool`,
  `mbf_var`, `mbf_bind`, `path_mono_bool`. `DedekindCube.v`:
  `dedekind_cube`, `dcube`, `cart_to_dedekind`, `isinj_cart_to_dedekind`.
  `Hierarchy/FinSnoc.v`: `fin_snoc`, `fin_snoc_eta`.
- `Hierarchy/DistributiveLattice.v`: `IsDistributiveLattice`,
  `meet_join_distr_l`, `isdistributivelattice_bool`.
  `Hierarchy/BoundedLattice.v`: `IsBoundedLattice`.
- `Reals/MinMax.v`: `Rmin`, `Rmax`, `R_meet`, `R_join`, `R_islattice`
  (a lattice, not yet distributive).
  `Hierarchy/OrderedRing.v`: `ordered_field_trichotomy`.
- Missing: lattice-term evaluation outside `2`, distributivity of `R`, a
  unit-interval type, and every lemma above.

**Obstacles.**

- Constructivity. Buchholtz and Morehouse's proof of Proposition 2 maps
  `[0, 1]` to `2` by a cut, which needs a decision `x < c` or not. The
  route above avoids it: Shannon's expansion holds in any distributive
  lattice. Only L14 (`R` distributive) splits cases, on
  `ordered_field_trichotomy` (a field of `IsOrderedField`,
  `Hierarchy/OrderedRing.v`, which `R` gets from its axioms in
  `Reals/Axioms`), not on `ExcludedMiddle`.
- Top versus Set. Continuity of `max` and `min` is not needed. The paper
  itself notes that the generated subcategory is the same in **Set**.
  State F1 in sets (`hset_precategory`) and do not import Topology.
- "Isomorphic to the generated subcategory" is read as: the functor is
  injective on morphisms (L9) and its hom-images are the term functions
  (L13). Quince has no notion of a generated subcategory. `term_fun` is a
  Σ with a mere witness, so it is a set, and L13 needs unique choice
  through `isinj_mbf_ext`.
- Pitfalls: the meet and join notations are in `hierarchy_scope`; open it
  locally. `*` there is multiplication, so write `prod` for pairs of
  inequalities (met while typechecking `unit_ival`).

**Split.**

- (b5x1) L1–L9: evaluation, Shannon's expansion, the extension and its
  injectivity, in one file. Locators: Prop. 1 and Prop. 2, p. 6.
- (b5x2) L10–L16: the functor, the term-function equivalence, `R`
  distributive, the unit interval, F2. Locators: Def. 2, Prop. 1, p. 6.

**Faults in the source.** None found. Proposition 1 has no proof to check.

**Checked against.** Buchholtz and Morehouse, arXiv 1701.08189v2, p. 6
(rendered pages). Printed pages equal the PDF's except Bezem, Coquand and
Huber's (PDF + 106) and Angiuli et al.'s (PDF + 423). The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Kan fibrations of cubical sets (d3)

New section: the hint file has no section for the Kan rows yet.

**Statements.**

- F1. Constant types are fibrant, with unique fillers. Bezem, Coquand
  and Huber, TYPES 2013, section 6, p. 114 (PDF p. 8): a set `A` gives
  the discrete cubical set `K A` (the constant presheaf, restrictions the
  identity). In an open box all components are equal, and that common
  value is the unique filler. In Quince: for any `Γ` and code `u`,
  `codepsh_const (elements Γ) u` has a Kan structure whose composite is
  the cap's value. Every Kan structure on it equals this one.
- F2. Orton and Pitts, Theorem 5.13, p. 13: if `N` has decidable
  equality, the constant family `λ(_ : Γ) → N` is fibrant; with a
  natural-number object, the cwf of CCHM fibrations has one. Departure:
  over Quince's Cartesian cubes F1 needs no decidable equality. The
  hypothesis serves Orton and Pitts's internal use of axiom ax1, and
  here the representables give that connectedness directly (route
  step 2).
- F3. Orton and Pitts, Theorem 5.14, pp. 13–14: for fibrations `A₁`,
  `A₂` over `Γ`, the pointwise coproduct is fibrant, stably under
  re-indexing, (5.24) on p. 14. Departure: their proof uses ax1 and unique
  choice (5.25). Here a tube's values all lie in the summand of the cap,
  decided by matching on the cap's value.
- F4. Cohen et al., arXiv 1611.02108v1, Theorem 14, p. 19: the cwf on
  cubical sets with Π, Σ and natural numbers extends to fibrant types. In
  Quince this means a `SigmaStr` and a `PiStr` on `KanCwF.fib_cwf`, which
  need `kan_sigma` and `kan_pi` stable under substitution, and an
  `N`-structure, which needs Models (d7).

**Route.**

1. R1. Constant composite. For a problem `(x, r, r', φ, t, b)` in
   `codepsh_const _ u`, every value of the cap `b` equals `b` at
   `dim_inst n r`. Any `f` in the face `z = r` factors as
   `(f ∘ wk) ; ⟨id, r⟩`, and `cpsh_mor` is the identity. Let the
   composite be the constant family with that value. The cap and
   naturality laws are immediate.
2. R2. Tube agreement. A tube lives on `φ` pulled back along `cube_wk n`.
   Two maps `f`, `f'` with the same composite with `cube_wk n` both factor
   through `cube_lift (f ∘ wk)` (by `dim_inst` of their last
   components), which lies in the tube's sieve. So the tube's values at
   them are equal (`const_tube_wk`). Take `f'` in the face `z = r`: the
   tube equals the cap there, so it equals the composite on `φ`.
3. R3. Uniformity: the restricted composite is the cap's value at
   `dim_inst k (r h)`, which equals the cap's value at `dim_inst n r`, since
   `dim_inst k (r h) ; cube_lift h = h ; dim_inst n r`.
4. R4. Uniqueness. Given any `K`, form the problem over `[n + 1]`:
   restrict `x`, `r`, `φ`, `t`, `b` along `cube_wk n`, and take the new
   name as the target `r'`. Its composite `c` is constant (R1's cap
   argument). Restricted along `dim_inst n r'`, it is the original
   problem; along `dim_inst n r`, it is a diagonal problem, where `K`'s
   composite is the cap by `kan_comp_cap`. `kan_comp_uniform` and
   `KanPiApp.kan_comp_elv` (to compare problems with equal values) give
   that `K`'s composite is the cap's value, and `path_kanstr` concludes.
5. R5. Coproducts, with code hypotheses `sumc`, `El_sumc : El (sumc a b)
   <~> El a + El b`. The type `psh_sum_ty A B` acts by `functor_sum`.
   By R2's factoring, every tube value lies in the summand of the cap's
   value at `dim_inst n r`. Match on that value. If it is `inl`, read the
   tube and cap in `A` (each value with a proof that it is `inl`),
   compose with `KA` and return `inl`; likewise for `inr`. Uniformity
   follows from `KA`'s uniformity, since restriction keeps the summand.
6. R6. `N`: with `natc : U`, `El_natc : El natc <~> nat`, the type is
   `codepsh_const _ natc` and its Kan structure is R1's. The cwf-level
   natural numbers (zero, successor, recursion into fibrant motives) are
   Models (d7)'s structure on `psh_cwf` carried to `fib_cwf`. The Kan
   structures are carried by `const_kan_subst` (by uniqueness).
7. R7. `fib_cwf` has Σ and Π: prove `kan_sigma_subst`, then
   `fib_sig_str` from `PresheafSigmaPair.psh_sig_str` with the Kan
   structures paired in. Do the same for Π (`kan_pi_subst`, then
   `fib_pi_str` from `PresheafPiStr.psh_pi_str`). Orton and Pitts state
   the stability for Π in Theorem 5.12 (pp. 12–13, "stable under
   re-indexing (cf. 5.18)").

**Lemmas in build order.**

L1–L2, the cap's point and the factoring through the generic line
(`Section ConstKan`, `Context {Γ : Psh} (u :
U)`, `C := codepsh_const U El (elements Γ) u`). The `Example` was checked
by `idpath` at `n = 0`.

```coq
Lemma cap_sieve_inst (n : nat) (r : dim_term n) : ds_holds (cap_sieve n r) (dim_inst n r).
Example cap_sieve_inst_test : ds_holds (cap_sieve 0 (inr true)) (dim_inst 0 (inr true))
  := idpath.
Lemma const_tube_wk {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} {φ : DSieve (cube n)}
  (t : Tube C x φ) {m : cart_cube} (f f' : hom m (cube (S n)))
  (q : cat_comp f (cube_wk n) = cat_comp f' (cube_wk n))
  (h : ds_holds (ds_pull φ (cube_wk n)) f) (h' : ds_holds (ds_pull φ (cube_wk n)) f')
  : t.1 m f h = t.1 m f' h'.
Lemma const_cap_value {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} {r : dim_term n}
  (b : Cap C x r) {m : cart_cube} (f : hom m (cube (S n))) (h : ds_holds (cap_sieve n r) f)
  : b.1 m f h = b.1 (cube n) (dim_inst n r) (cap_sieve_inst n r).
```

L3–L6: the composite, the structure, its value, and uniqueness (F1).

```coq
Definition const_comp {n : nat} (x : GenEl (Γ := Γ) (cube (S n))) (r r' : dim_term n)
  (b : Cap C x r) : Cap C x r'.
Definition const_kan : KanStr C.
Lemma const_kan_value {n : nat} (x : GenEl (Γ := Γ) (cube (S n))) (xn : IsNaturalEl x)
  (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube C x φ) (b : Cap C x r)
  (a : PAgree (A := C) t b) (m : cart_cube) (f : hom m (cube (S n)))
  (h : ds_holds (cap_sieve n r') f)
  : (kan_comp const_kan x xn r r' φ t b a).1 m f h
    = b.1 (cube n) (dim_inst n r) (cap_sieve_inst n r).
Theorem const_kan_unique (K : KanStr C) : K = const_kan.
Global Instance contr_kanstr_const : Contr (KanStr C)
  := Build_Contr _ const_kan (fun K => (const_kan_unique K)^).
```

L7–L8, stability (after the section; the second is proved, from L6):

```coq
Lemma const_ty_subst `{Funext} (U : HSet) (El : U -> HSet)
  {Γ Δ : Functor (opposite cart_cube) hset_precategory} (σ : NatTrans Δ Γ) (u : U)
  : psh_ty_mor U El cart_cube σ (codepsh_const U El (elements Γ) u)
    = codepsh_const U El (elements Δ) u.
Lemma const_kan_subst `{Funext} (U : HSet) (El : U -> HSet)
  {Γ Δ : Functor (opposite cart_cube) hset_precategory} (σ : NatTrans Δ Γ) (u : U)
  : transport KanStr (const_ty_subst U El σ u) (kan_subst σ _ (const_kan U El (Γ := Γ) u))
    = const_kan U El u.
Proof. apply const_kan_unique. Qed.
```

L9–L12, coproducts (F3), in `Context (sumc : U -> U -> U) (El_sumc :
forall a b : U, El (sumc a b) <~> El a + El b)`:

```coq
Definition psh_sum_ty {Γ : Psh} (A B : CodePsh U El (elements Γ)) : CodePsh U El (elements Γ).
Lemma psh_sum_ty_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) (A B : CodePsh U El (elements Γ))
  : sub σ (psh_sum_ty A B) = psh_sum_ty (sub σ A) (sub σ B).
Definition kan_sum {Γ : Psh} {A B : CodePsh U El (elements Γ)}
  (KA : KanStr A) (KB : KanStr B) : KanStr (psh_sum_ty A B).
Theorem kan_sum_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {A B : CodePsh U El (elements Γ)}
  (KA : KanStr A) (KB : KanStr B)
  : transport KanStr (psh_sum_ty_subst σ A B) (kan_subst σ _ (kan_sum KA KB))
    = kan_sum (kan_subst σ A KA) (kan_subst σ B KB).
```

L13, natural numbers fibrant (F2, the part statable now), in `Context
(natc : U) (El_natc : El natc <~> nat)`:

```coq
Definition nat_kan (Γ : Psh) : KanStr (codepsh_const U El (elements Γ) natc)
  := const_kan U El natc.
```

L14–L16, Σ and Π on the cwf of fibrant types (F4):

```coq
Theorem kan_sigma_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {A : CodePsh U El (elements Γ)}
  {B : CodePsh U El (elements (psh_ext U El cart_cube Γ A))} (K1 : KanStr A) (K2 : KanStr B)
  : transport KanStr (psh_sig_ty_subst_wk U El cart_cube sigc El_sigc σ A B)
      (kan_subst σ _ (kan_sigma sigc El_sigc K1 K2))
    = kan_sigma sigc El_sigc (kan_subst σ A K1) (kan_subst (psh_wk U El cart_cube σ A) B K2).
Definition fib_sig_str : SigmaStr (fib_cwf U El).
Definition fib_pi_str : PiStr (fib_cwf U El).
```

`kan_pi_subst` is the analogue of `kan_sigma_subst` for
`KanPiApp.psh_pi_cpsh` along `psh_pi_ty_subst_wk`. Its statement was not
written out and is not typechecked.

L17 (blocked on Models (d7), not typechecked): an `N`-structure on
`fib_cwf`, the natural numbers type with zero, successor and recursion
into any fibrant motive, stable under substitution.

**Already in Quince.**

- `TypeTheory/PresheafTypes.v`: `codepsh_const` (the constant presheaf
  of a code).
- `TypeTheory/KanStructure.v`: `KanStr` (`kan_comp`, `kan_comp_tube`,
  `kan_comp_cap`, `kan_comp_uniform`), `cap_sieve`, `tube_restrict`,
  `cap_restrict`, `path_kanstr`, `ishset_kanstr`.
- `TypeTheory/CubeCofibration.v`: `cube_wk`, `cube_lift`, `dim_inst`,
  `cube_lift_comp`. `TypeTheory/KanPiApp.v`: `kan_comp_elv`, `elv_pfam`,
  `elv_inj`.
- `TypeTheory/KanSubst.v`: `kan_subst`. `KanSigma.v`: `kan_sigma`.
  `KanPi.v`: `kan_pi`. `PresheafSigma.v`: `psh_sig_ty_subst_wk`.
  `PresheafPiSubst.v`: `psh_pi_ty_subst_wk`. `PresheafSigmaPair.v`:
  `psh_sig_str`. `PresheafPiStr.v`: `psh_pi_str`. `KanCwF.v`: `fib_cwf`.
  `CwFSigma.v`: `SigmaStr`. `CwFPi.v`: `PiStr`.
- Missing: everything above. No coproduct type or natural-number
  structure on any cwf exists (`git grep` for `NatStr`, `SumStr` and
  `BoolStr` finds nothing). There are no `kan_sigma_subst` or
  `kan_pi_subst`, so `fib_cwf` has no Σ- or Π-structure yet.

**Obstacles.**

- No classical step. R4 needs only uniformity and the diagonal cap law of
  Angiuli et al.'s Definition 1, which `KanStr` has. R5 decides the
  summand by matching on a sum, not by ax1 and unique choice.
- `x m f` at an arbitrary object `m` of `cart_cube`: maps out of `m`
  are `hom (cube (rkl_ob m)) _` only by eta for the Kleisli object; see
  `UaPath`'s header note and (f1)'s hint ("by eta for `RKlOb`").
- Pitfalls (tactics-cubes.md): "Implicit arguments of `elv`, `pfam` and
  agreements" for R4's `kan_comp_elv` (give `x`, `x'` by name).
  "Universes": declare `w`-like data as binders, not section `Context`.
- Row text: "on a set with decidable equality" is Orton and Pitts's
  hypothesis. Quince's presheaf model does not need it (F2's departure).
  This is reported, not reworded.

**Split.**

- (d3x1) L1–L8: constant types fibrant, uniquely, and stable. Locators:
  Bezem, Coquand, Huber, section 6, p. 114; Orton and Pitts, Thm. 5.13,
  p. 13.
- (d3x2) L9–L12: coproducts. Locators: Orton and Pitts, Thm. 5.14 and
  (5.24), pp. 13–14.
- (d3x3) L14 and `fib_sig_str` (L15). Locators: Cohen et al., Thm. 14,
  p. 19; Orton and Pitts, Thm. 5.11, p. 12 (cited by row (d1)).
- (d3x4) `kan_pi_subst` and `fib_pi_str` (L16). Locators: Orton and
  Pitts, Thm. 5.12, pp. 12–13 ("stable under re-indexing").
- (d3x5) L13 and L17: `N` in `fib_cwf`. Blocked on Models (d7).
  Locators: Orton and Pitts, Thm. 5.13, p. 13; Cohen et al., Thm. 14,
  p. 19.

**Faults in the source.** None. Orton and Pitts's decidable-equality
hypothesis is correct in their internal setting. It is only unneeded
here.

**Checked against.** Bezem, Coquand and Huber, TYPES 2013, p. 114 (page
text); Orton and Pitts, LMCS 14(4:23), pp. 12–13 (rendered pages), pp. 12,
14 (page text); Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, p.
19 (page text). Printed pages equal the PDF's except Bezem, Coquand and
Huber's (PDF + 106) and Angiuli et al.'s (PDF + 423). The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Kan fibrations of cubical sets (g)

Far target (short hint). Continues the new Kan section.

**Statements.**

- F1. Cohen et al., arXiv 1611.02108v1, section 8.1, p. 17, display (1):
  the functor `C → Top`, `I ↦ [0, 1]^I`, using the de Morgan algebra
  structure of `[0, 1]`. `S(X)(I)` is the set of continuous maps
  `[0, 1]^I → X`. Strict maps are defined on p. 17: `f ∈ Hom(J, I)` never
  takes the value `0` or `1`.
- F2. Appendix C, p. 33: the hypothesis, a family of idempotents `r_I :
  [0, 1]^I × [0, 1] → [0, 1]^I × [0, 1]`. Property 1: `r_I(u, z) = (u, z)`
  iff `∂_I u = 1` or `z = 0`. Property 2: for strict `f ∈ Hom(I, J)`,
  `r_J (f × id) r_I = r_J (f × id)`.
- F3. Appendix C, p. 34: for `ψ ∈ F(I)`, an idempotent `r_ψ`
  characterised by four properties (`r_ψ = id` if `ψ = 1`; `r_ψ = r_ψ
  r_I` if `ψ ≠ 1`; `r_ψ(u, z) = (u, z)` if `z = 0`; `r_ψ((ib) × id) =
  ((ib) × id) r_{ψ(ib)}`). Theorem 27, p. 34: `r_ψ (f × id) = (f × id)
  r_{ψf}` for `f ∈ Hom(I, J)`, `ψ ∈ F(J)`.
- F4. Corollary 28, p. 34: the singular cubical set of a space has a
  composition structure, in the sense of Definition 13, p. 19.

**Missing prerequisites.**

- Composition structures over the de Morgan cubes. Quince's `KanStr` (row
  (c1)) is over `cart_cube` only, with Angiuli et al.'s diagonal `r → r'`
  composition. Corollary 28 is about Cohen et al.'s Definition 13 (`0 →
  1` along a fresh name, with the face lattice `F`) on the de Morgan
  cubes. No row provides that. The row's "over ... (c1)" therefore
  points at the wrong structure.
- The face lattice `F` on the de Morgan cubes, with `∂_I` and
  substitution `ψ ↦ ψf` (p. 17). `TypeTheory/CubeSieve` has decidable
  sieves on the Cartesian cubes only.
- `[0, 1]^I` as a de Morgan algebra (`max`, `min`, `1 − x`) acting
  functorially on `DeMorganCube.demorgan_cube`. Continuous maps of
  products of the interval (`Topology/ContinuousMap`,
  `Topology/ProductTopology` exist; the product of `I` copies of the
  interval as a space would need checking).
- A construction of `r_ψ`. The paper says the four properties determine
  it and proves Theorem 27 only by "induction on the number of elements
  of `I`". Existence and that induction must be written from scratch.

**Split** (each blocked until the first two exist).

- (gx1) the de Morgan face lattice and Definition 13 over
  `demorgan_cube` (p. 17, p. 19).
- (gx2) the functor `I ↦ [0, 1]^I` on `demorgan_cube` and `S(X)` as a
  presheaf (p. 17; reuses (b5)'s `unit_ival` and `isdistributivelattice_R`).
- (gx3) `r_ψ` from the hypothesis family `r_I`, its four properties
  (pp. 33–34).
- (gx4) Theorem 27 and Corollary 28 (p. 34).

**Faults in the source.** None found. Theorem 27's proof is a one-line
sketch, which is a gap for a session, not an error.

**Checked against.** Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1,
pp. 17, 19, 33 (page text), p. 34 (rendered pages). Printed pages equal the
PDF's except Bezem, Coquand and Huber's (PDF + 106) and Angiuli et al.'s
(PDF + 423). The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Glue types and a univalent universe

**Statements.**

- Hofmann and Streicher, "Lifting Grothendieck universes", unpublished
  note (spring 1997), read in the note's PDF, p. 2:
  `U(I) := U^{(C↓I)^op}`, the small presheaves on the slice, with
  restriction by precomposition along `C↓f`. `El(I, A) := A(id_I)`.
  Small families over `F` correspond to maps `F -> U`, naturally in
  `F`.
- Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1.
  Definition 15 (p. 20): semantic glueing `Glue(φ, T, A, w)`. Its
  elements at `ρ` are those of `T` where `φρ = 1`, else pairs
  `glue(φρ, t, a)` with `w t = a` on `φ`. Equations (3), p. 20:
  `Glue(1, T, A, w) = T`, and Glue is stable under substitution.
  Definition 16 (p. 20): an equivalence structure. Theorem 17
  (p. 21): Glue has a composition structure. Definition 18 (p. 21):
  `U(I) = FTy₀(y I)`, with decoding and codes inverse. Corollary 11
  (p. 16): univalence, in the syntax.
- Orton and Pitts (2018): Theorem 6.8 (p. 19), composition for
  glueing, not aligned with `A` on `Γ|Φ`; Theorem 6.13 (p. 22),
  adapting a composition structure along `∀(i : I). Φ`, the aligning
  step; Definition 6.11 and Theorem 6.12 (p. 21) and Corollary 6.14
  (p. 22), strict glueing; Theorems 7.2 and 7.3 (p. 23), converting
  paths to equivalences and back; Theorem 7.4 (p. 25), univalence for
  the universe of fibrations. Theorem 8.4 (p. 28): ax9 holds for the Hofmann–Streicher
  universe when `Cof ⊆ Ω_dec`.
- Licata, Orton, Pitts and Spitters, "Internal universes in models of
  homotopy type theory", FSCD 2018 (LIPIcs 108, paper 22), read in
  arXiv 1801.07664v4, which carries the LIPIcs typesetting. Theorem 3.1 (p. 22:7): no universe weakly
  classifies CCHM fibrations in the internal sense. Theorem 5.2
  (pp. 22:11–12): with a tiny interval and crisp type theory, one
  does. Section 6 (p. 22:13) lists what remains: the universe fibrant,
  and univalent.

**Route.** Build the universe on presheaves directly, as Hofmann and
Streicher do (Licata et al.'s Theorem 3.1 rules out an internal
universe). The first sub-node, (a1), recorded how the groupoid of small
sets is avoided: codes in a set `U0`, in `TypeTheory/PresheafUniverse`'s
header.

1. The lifted universe, for codes. Quince's presheaf model is relative
   to a universe of codes `(U, El)`, which already resolves the second
   backlog note for types. Lift a smaller universe `(U₀, El₀)`: the
   presheaf `c ↦ CodePsh U₀ El₀ (elements (y c))`, restricted along
   `elements_on_nattrans (yoneda_mor f)`, is a presheaf of sets with
   no univalence needed. The classification `hs_classify` is
   Hofmann and Streicher's correspondence. As a type of the model
   over `(U, El)`, it needs codes `uu c` in `U` for these sets and a
   decoding of small codes: hypotheses, as for families. This is this
   hint's suggestion for the first sub-node, not a text's.
2. Restricted contexts `Γ, φ` (elements where the cofibration holds at
   the identity) and semantic glueing. `φ` is `Bool`-valued, so the
   fibre is chosen by `if`: `T`'s code where `φ` holds, otherwise a
   code for the set of glued pairs. Strictness (3) then holds by
   computation where `φ` holds.
3. Composition for Glue (Cohen et al., Theorem 17) from Kan structures
   on `A` and `T` and an equivalence structure on `w`. The proof
   composes in `A`, then fixes the result over `φ` with the
   equivalence structure's contractible fibres.
4. The fibrant universe: `c ↦ {A : CodePsh U₀ El₀ (elements (y c)) &
   KanStr A}` (Definition 18), with codes `fib_code`. Its own Kan
   structure is composition by Glue along the line of types, as in
   Cohen et al.'s section 7.1.
5. Univalence. From an equivalence of small fibrant types, glueing
   along `φ = (i = 0) ∨ (i = 1)` gives a line in the fibrant universe
   with the two codes as ends (Orton and Pitts, Theorem 7.3). Then show
   that the two conversions are inverse, the content of Theorem 7.4.
   The full axiom needs path types (`TypeTheory/KanPath`) and
   the contractibility argument of Cohen et al., Corollary 10.

**Lemmas in build order.**

```coq
(* over K : PreCategory and small codes U0, El0; Psh := Functor (opposite K) hset_precategory *)
Definition hs_ob (c : K) : HSet := Build_HSet (CodePsh U0 El0 (elements (yoneda_obj K c))).
Definition hs_mor {c d : K} (f : hom d c) (A : hs_ob c) : hs_ob d
  := codepsh_pre U0 El0 (elements_on_nattrans (yoneda_mor K f)) A.
Lemma hs_mor_id (c : K) : (fun A : hs_ob c => hs_mor (cat_id c) A) = idmap.
Lemma hs_mor_comp (a b c : opposite K) (f : hom a b) (g : hom b c)
  : (fun A : hs_ob a => hs_mor (@cat_comp (opposite K) _ _ a b c f g) A)
    = (fun A => hs_mor g (hs_mor f A)).
Definition hs_presheaf : Psh
  := Build_Functor (opposite K) hset_precategory hs_ob (fun a b f => hs_mor f) hs_mor_id
       hs_mor_comp.
Theorem hs_classify (Γ : Psh) : CodePsh U0 El0 (elements Γ) <~> NatTrans Γ hs_presheaf.
(* proposed hypotheses: U El; uu : K -> U; e_uu : forall c, El (uu c) <~> hs_ob c;
   l0 : U0 -> U; e_l0 : forall a, El (l0 a) = El0 a *)
Definition hs_univ : UnivStr (psh_cwf U El K).

(* over the Cartesian cubes, U El; Psh := Functor (opposite cart_cube) hset_precategory *)
Definition ds_top {c : cart_cube} (φ : DSieve c) : Type := ds_holds φ (cat_id c).
Definition psh_restrict (Γ : Psh) (φ : NatTrans Γ cof_psh) : Psh.
Definition psh_restrict_incl (Γ : Psh) (φ : NatTrans Γ cof_psh) : NatTrans (psh_restrict Γ φ) Γ.
(* proposed shape *)
Record GlueData (Γ : Psh) := {
  gl_cof : NatTrans Γ cof_psh ;
  gl_partial : CodePsh U El (elements (psh_restrict Γ gl_cof)) ;
  gl_total : CodePsh U El (elements Γ) ;
  gl_map : forall (c : cart_cube) (x : psh_restrict Γ gl_cof c),
    El (cpsh_ob gl_partial (c; x)) -> El (cpsh_ob gl_total (c; psh_restrict_incl Γ gl_cof c x)) }.
Definition glue_fibre {Γ : Psh} (D : GlueData Γ) (c : cart_cube) (ρ : Γ c) : HSet.
(* hypothesis glue_code : forall Γ D c ρ, {u : U & El u <~> glue_fibre D c ρ} *)
Definition glue_ty {Γ : Psh} (D : GlueData Γ) : CodePsh U El (elements Γ).
Lemma glue_ty_restrict {Γ : Psh} (D : GlueData Γ)
  : psh_ty_mor U El cart_cube (psh_restrict_incl Γ (gl_cof Γ D)) (glue_ty D) = gl_partial Γ D.
Definition GlueEquivStr {Γ : Psh} (D : GlueData Γ) : Type.
Definition kan_glue {Γ : Psh} (D : GlueData Γ)
  : KanStr U El Γ (gl_total Γ D) -> KanStr U El (psh_restrict Γ (gl_cof Γ D)) (gl_partial Γ D)
    -> GlueEquivStr D -> KanStr U El Γ (glue_ty D).

(* the fibrant universe, over small codes U0 El0 *)
Definition fib_univ_ob (c : cart_cube) : HSet
  := Build_HSet {A : CodePsh U0 El0 (elements (yoneda_obj cart_cube c))
                 & KanStr U0 El0 (yoneda_obj cart_cube c) A}.
Definition fib_univ_presheaf : Psh.
Definition fib_code {Γ : Psh} (A : CodePsh U0 El0 (elements Γ)) (α : KanStr U0 El0 Γ A)
  : NatTrans Γ fib_univ_presheaf.
Definition cube_interval : Psh := yoneda_obj cart_cube (cube 1).
Definition psh_end (Γ : Psh) (e : Bool) : NatTrans Γ (prod_presheaf cart_cube Γ cube_interval).
Definition FibEquiv {Γ : Psh} (A B : CodePsh U0 El0 (elements Γ)) : Type.
Theorem ua_line {Γ : Psh} (A B : CodePsh U0 El0 (elements Γ)) (α : KanStr U0 El0 Γ A)
  (β : KanStr U0 El0 Γ B) (w : FibEquiv A B)
  : {L : NatTrans (prod_presheaf cart_cube Γ cube_interval) fib_univ_presheaf
     & (nattrans_comp (psh_end Γ false) L = fib_code A α)
       * (nattrans_comp (psh_end Γ true) L = fib_code B β)}.
```

**Already in Quince.**

- `PresheafTypes.codepsh_pre` and `path_codepsh`,
  `Elements.elements_on_nattrans`, `Yoneda.yoneda_mor` and
  `yoneda_lemma` (for `hs_classify` at representables) build the lifted
  universe.
- `Presheaf.prod_presheaf` and `presheaf_pair` give `Γ × I` and the
  endpoint inclusions.
- `CwFUniverse.UnivStr` is the target of `hs_univ`, and
  `CwFUniverseHierarchy` the shape for a hierarchy of lifted universes.
- The kernel's `Contr`, `IsEquiv` and `hfiber` give the equivalence
  structure's contractible fibres. Use them, not a new notion of
  equivalence.

**Obstacles.**

- Licata et al.'s Theorem 3.1 rules out an internal universe, so build
  on presheaves directly. The groupoid of small sets is avoided by
  working with codes. The cost is that every type former needs codes
  in `U`; (a1) records that decision.
- `hs_mor` composes `codepsh_pre` along `elements_on_nattrans`, whose
  functor laws hold only up to `path_codepsh`. `hs_mor_id` and
  `hs_mor_comp` are therefore real lemmas. `PresheafTypes.psh_ty`
  proves the same two laws for the presheaf of types; reuse that
  proof's pattern. The pitfalls entry of 2026-10-21 on transport
  lemmas whose path comes from `path_codepsh` (`PresheafTerms`)
  applies: match the goal for the path rather than `refine`.
- Strict Glue needs `φ` decidable at each stage. The `Bool`-valued
  sieves of `TypeTheory/CubeSieve` give that by `if`. Orton and
  Pitts's ax9 (Theorem 8.4) is the same fact for `Ω_dec`.
- Cohen et al.'s universe assumes a Grothendieck universe of small
  sets in set theory. Here it is `(U₀, El₀)` inside `(U, El)`, with
  `uu` and `e_uu` hypotheses. `KanStr U₀ El₀` must form a set
  (`ishset_kanstr`) for `fib_univ_ob` to be an `HSet`.
- Univalence in the full sense needs path types and equivalences
  inside the model. `ua_line` is the part statable before them.

**Split.** (a) the Hofmann–Streicher lifting for codes:
`hs_presheaf`, `hs_classify`, `hs_univ`, and the recorded decision,
split on 2026-10-29 into (a1), `hs_presheaf` and `hs_classify`, and
(a2), `hs_univ`; (b) restricted contexts and semantic glueing with
strictness (one batch); (c) the equivalence structure and composition
for Glue (two batches); (d) the fibrant universe and its Kan structure
(one or two batches); (e) `ua_line` and transport along it (one
batch); (f) the univalence axiom, after path types (one batch).

**(a1) landed** on 2026-10-29 as `TypeTheory/PresheafUniverse` and
`PresheafUniverseClassify`, with the statements above for `hs_ob`,
`hs_mor`, `hs_mor_id`, `hs_mor_comp`, `hs_presheaf` and
`hs_classify`. The functor laws did not reuse `psh_ty`'s pattern:
codes form a set, so `cpsh_mor_elem` and `cpsh_mor_elem_eq` move an
action along any path of codes, and `path_codepsh_pointwise` takes
the codes' agreement pointwise. The generic family is `hs_el`, acting
along `hs_slice_mor u : (c; id) → (d; id ∘ u)`; `hs_unchar` is `hs_el`
along `τ`, and `hs_char_subst` is the naturality in `Γ`, which (a2)
should use for `univ_ty_subst` and `univ_el_subst`.

**(a2) landed** on 2026-10-29 as `TypeTheory/PresheafUniverseStr`,
with the proposed hypotheses as equivalences: `e_uu c : El (uu c) <~>
hs_ob c` and `e_l0 a : El (l0 a) <~> El0 a`. The universe type is
`hs_codes`, the lifted presheaf carried to `uu`, along
`elements_forget`; its terms are the maps into `hs_presheaf`
(`hs_tm_equiv`), and `univ_el` is `codepsh_lift (hs_unchar τ)`.
`hs_unchar_subst` follows from `hs_char_subst` and `hs_classify`'s two
inverse laws, with no new path of codes.

**(b) split** on 2026-10-29 into (b1), restricted contexts and partial
elements, and (b2), semantic Glue. **(b1) landed** the same day as
`TypeTheory/PresheafCofType`. Its route differs from the proposed
`psh_restrict` above: `Γ, φ` is the comprehension of a type `[φ]`
(`psh_cof_ty`, codes `cofc b` for `b = true`), so `T` over `Γ, φ` is a
type of the model and Glue's partial elements `[φ] → T` are
`PresheafPi`'s Π-type (`psh_partial_ty`), with substitution from
`psh_pi_ty_subst`. For (b2), first prove that where `cof_at φ (c; ρ)` holds
the fibre of `[φ] → T` at `ρ` is equivalent to `T` at `(ρ; x)`, by
evaluation at the identity: the strictness `if` needs it. Then `gl_map`
goes from `T` to `A` along `psh_restrict_incl`, natural in elements.

**(b2) split** on 2026-10-29 into (b2a), the fibre at each element, and
(b2b), its action and Glue as a type. **(b2a) landed** the same day as
`TypeTheory/PresheafPartialMap` and `PresheafGlueFibre`. `partial_total`
is the evaluation at the identity (`KanPiApp.psh_pi_app`), inverse to
`partial_ext_tm`, which restricts. `w` is a `CpshMap` from `T` to
`A[incl]`, not a term of a function type; `partial_map_at` applies it to
a partial element and `partial_of_el` restricts an element of `A`. The
fibre is `glue_code_at w a b e`, a `match` on `b` with `e : cof_at φ a =
b`, applied to `idpath`; the glued pairs are coded by `sigc` and `idc`.
For (b2b), first prove `partial_map_at` and `partial_of_el` natural
along `cpsh_mor (PartTy φ _)`, as `psh_pi_app_nat` is; then define the
action `glue_mor_at` on `glue_code_at w a b1 e1 -> glue_code_at w b' b2 e2`
by cases, ruling out `true -> false` with `cof_at_mor`.

**(b2b) split** on 2026-10-29 into (b2b1), the action and `glue_ty`, and
(b2b2), `Glue(1) = T` as types and substitution. **(b2b1) landed** the
same day as `TypeTheory/PresheafPartialMapNat` and `PresheafGlueAction`,
by that route: `pi_map_restr` is the naturality for any `CpshMap` over
`Γ.X`, and `glue_mor_at w f b1 e1 b2 e2` is defined by `destruct b1, b2`.
Glued pairs are handled through `gp_in`, `gp_t`, `gp_y`, `gp_q`,
`gp_eta` and `path_gp_in`. For (b2b2), `Glue(1, T, A, w) = T` should be
`path_codepsh` with `idpath` on codes, against `T` restricted along
`ρ ↦ (ρ, (El_cofc true)^-1 idpath)`, the inverse of `isequiv_restrict_top`;
the actions agree by `path_elem_mor`. For substitution, restrict `T`
along `psh_restrict_mor σ φ`, which computes, not `cwf_weaken`; the codes
then agree by computation where `φσ` holds, and elsewhere need the codes
of `[φσ] → T[σ]` and `[φ] → T` at `σ a` to agree, as in
`psh_partial_ty_subst`.

**(b2b2) split** on 2026-10-29 into (b2b2a), `Glue(1) = T`, and
(b2b2b), substitution. **(b2b2a) landed** the same day as
`TypeTheory/PresheafGlueTop`, by the route above: `restrict_top_sec`,
its two inverse laws, `glue_ty_top` by `path_codepsh` with `idpath`, and
`glue_ty_top_incl` from it by `ty_subst_comp` and `ty_subst_id`. For
(b2b2b), with `Ts := T[psh_restrict_mor s φ]`, `As := A[s]`: the codes
of `cof_at (nattrans_comp s φ) a` and `cof_at φ (s a)` agree by
computation, so the code path at `a` can be built for every `b` and
`e : cof_at φ (s a) = b` at once; at `true` it is `idpath`. At `false`
it is a path of glued pairs' codes. A first lemma: the Π type law
`([φ] → B)[s] = [φσ] → B[psh_restrict_mor s φ]` for any `B` over
`Γ, φ`, from `psh_pi_ty_subst_wk`, `psh_pi_ty_transport` with
`psh_cof_ty_subst`, and `transport_ext_ty_subst`; the transported
`psh_wk` has the components of `psh_restrict_mor`, since the loop it
moves along on codes lies in a set. Its instances `B = T` and
`B = A[incl]` give the two Π-code paths; the second also needs
`A[incl][psh_restrict_mor] = As[incl]` from `psh_restrict_mor_incl`. A
generic Σ-code lemma over `sigc uP (λ t, sigc uA (λ y, idc uQ (m t) (o
y)))`, with free `uP'`, `uQ'` so the paths can be destructed, then
needs `partial_map_at` and `partial_of_el` to commute with the Π-code
transports; the actions agree by cases as in `glue_mor_at_comp`,
comparing elements through `elv`.

**(b2b2b) landed** on 2026-10-29 by that route, in three files.
`TypeTheory/PresheafPartialSubst` has the Π law
(`psh_partial_ty_subst_restr`) and `partial_value_subst`. The latter
says an element moved along the law's codes has the same values (`elv`)
at every point. It holds because `U` is a set, so the code path may be
swapped for `ap pshpic` of the Π data path `partial_data_subst`, whose
values `pitm_transport_value` gives.
`PresheafPartialMapSubst` has `wσ` (`partial_map_subst`),
`partial_map_at_subst` and `partial_of_el_subst`. `PresheafGlueSubst`
has the Σ-code lemmas on `gp_code` (`gp_code_path`, `transport_gpc_in`,
which hold for any path between the codes), `glue_code_subst_at`,
`glue_mor_subst_at` and `glue_ty_subst`.

**(c) split** on 2026-10-29 into (c1) the equivalence structure, (c2)
weak glueing, (c3) the incoherent composition and (c4) aligning, after
Angiuli et al., "Syntax and models of Cartesian cubical type theory",
MSCS 31(4) (2021), section 2.11, pp. 448–449 (rendered): `wglue`, then
`icom` from a filler of `unglue` in `A` and the equivalence structure at
the face `z = s'` on `β ∨ (s = s')`, then `adjust_com` with `∀z.α`
(`CubeCofibration.ds_forall`) and `T`'s composition. Quince's
`KanStr` is their Definition 1 (diagonal, `r` to `r'`), so their route
fits it better than Cohen et al.'s 0-to-1 proof of Theorem 17.

**(c1) landed** on 2026-10-29 as `TypeTheory/GlueEquivStr` and
`GlueEquivSubst`. `EquivStr w` is Cohen et al.'s Definition 16 as an
extension operation, not contractible fibres, for any `CpshMap X Y`
over a cubical set, at natural generalised elements of `[n]`. A path is
a `Tube` over `wk x` with ends by `TubeEnd`; `IsFibrePath b a ω` says it
runs from `pfam_map w a` to `b`. Uniformity is relational (inputs with
the values of others at `f ∘ h` give outputs with those values, through
`elv` for paths), so (c3) can apply the structure at each map of a sieve
and get a natural family from it. For Glue, `w` is over `Restr Γ φ`: a
generalised element of `Γ` lifts there only on the sieve where `φ`
holds along it, so (c2) and (c3) need that sieve and the lift first.

**(c2) split** on 2026-10-29 into (c2a), the pieces weak glueing needs,
and (c2b), weak glueing. **(c2a) landed** the same day as
`TypeTheory/GlueUnglueNat` (`unglue_mor_at`, `unglue_map`, `cof_sieve`,
`glue_fam_val`) and `GlueFamPartial` (`glue_mor_at_true`,
`glue_fam_tm`, `glue_fam_partial`, `glue_fam_partial_eval`,
`glue_fam_partial_mor`). For (c2b), state the fibre data as Glue
families, not `T` families over `Restr Γ φ`: on `cof_sieve φ xn` a
Glue family is `T`'s (`glue_fam_val`), and `w` of it is `unglue`
(`pfam_map (unglue_map w)`), so `t : PFam (glue_ty w) x (cof_sieve φ
xn)` and a tube `ω` over `wk x` on that sieve from `unglue t` to `b`.
The output at `f` is `t` where `φ` holds at `x f`, else `gp_in` of
`glue_fam_partial f`, the composite `com^{1→0}` in `A` (tube
`pfam_join` of `ω` and `unglue g`), and the equation from
`kan_comp_tube` at `z = 0`; its naturality goes by cases on `φ` at
both points, with `glue_fam_partial_mor` where it fails at both.

**(c2b) split** on 2026-10-29 into (c2b1), the composite in `A`, and
(c2b2), the Glue element. **(c2b1) landed** the same day as
`TypeTheory/KanCapRead` (`cap_read`, a cap of `x ∘ wk` read over `x` at
`⟨f, s/z⟩`, `cap_read_agree`, `cap_read_uniform`, `pfam_join_elv`) and
`GlueWeakBase` (`wg_tube`, `wg_cap`, `wg_comp`, `wg_base`, `wg_base_g`,
`wg_base_t`, `wg_base_uniform`). Its inputs are `xn`, `b`, `ψ`, `g`
with `gb : PAgree (pfam_map (unglue_map w) g) b`, `t` on `cof_sieve φ
xn`, `ω` with `IsFibrePath (unglue_map w) b t ω`, and `gω`, `ω` constant
at `unglue g` on `ψ`; (c2b2) adds `PAgree g t`. For (c2b2), take at `f`
`glue_in w (m; x m f) (glue_fam_partial f) (wg_base f) q`: no case split,
since `glue_in` at `φ = 1` is `partial_eval` of the partial element,
which `glue_fam_partial_eval` makes `t`'s value. `q` is an equation of
Π-terms (`path_pshtm` under `El_pshpic`): at `(L, g, y)` the left is `w`
of `t` at `g f`, which `wg_base_t` makes `wg_base (g f)`, and the right
`partial_of_el`'s `cpsh_mor A (g; idpath) (wg_base f)`, which is
`wg_base (g f)` by naturality. Naturality wants a lemma `glue_mor_at` of
`glue_in_at`, by cases: `φ` at both ends by `psh_pi_app_nat`
(`KanPiApp`), only at the end by `gp_t_in`, at neither by `path_gp_in`.
Agreement with `g` where `φ` fails: `gp_eta`, then `path_gp_in` with the
partial elements equal pointwise (`g`'s restriction along `g0` is `g` at
`g0 f`, which is `t` there by `PAgree g t`) and `gp_y` from `gb` and
`wg_base_g`. Uniformity from `wg_base_uniform` and `glue_fam_partial`'s
values. Declare the problem's variables in one `Context` command
(pitfalls, "Universes").

**(c2b2) landed** the same day as `TypeTheory/GlueInMor` (`glue_in_mor`,
`path_glue_in`, `glue_in_at_true`, `unglue_at_true`, `glue_ext`) and
`GlueWeak` (`wg_eq`, `weak_glue`, `weak_glue_t`, `weak_glue_g`, `weak_glue_uniform`).
For (c3): `weak_glue w K xn b ψ g gb t ω e gω` takes `ψ` for the source's
`β ∨ s = s'` and `t`, `ω` from `EquivStr` (`eqv_el`, `eqv_path`) applied
at the face `z = s'` to `b'`; `weak_glue_g` needs `PAgree g t`, and
`weak_glue_uniform` takes value relations for `b`, `g`, `t` and `ω`, so the
composite's uniformity reduces to `eqv_el_uniform`, `eqv_path_uniform`
and `kan_fill_uniform` for `b'`. `glue_ext` compares Glue elements by
`unglue` and their restrictions where `φ` holds, which (c4)'s agreement
with `T`'s composition may also use.

**(c3) split** on 2026-10-29 into (c3a), the equivalence structure
applied over the sieve where `φ` holds, (c3b), the composite `icom` with
its tube and cap laws, and (c3c), its uniformity and the `KanStr` on
Glue. **(c3a) landed** the same day as `TypeTheory/GlueEquivCongr`
(`eqv_el_elv`, `eqv_el_shift` and their path forms: outputs depend only
on input values, and uniformity at any element equal to `x h`),
`GlueEquivLift` (`cof_lift`, `pfam_lift`, `pfam_glue_lift`,
`elv_cpsh_mor_incl`), `GlueEquivSieve` (`ge_el`, `ge_path` at each map
of `cof_sieve φ xn`, `ge_el_shift`, `ge_path_shift`), `GlueEquivFam`
(`ge_t`, `ge_tube`, `line_at_name`) and `GlueEquivLaws` (`ge_t_g`,
`ge_tube_g`, `ge_fibre_path`, `ge_t_uniform`, `ge_tube_uniform`). The
structure is `EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube
(incl Γ φ) A))`. `ge_t w E xn b ψ g gb`, `ge_tube ...`,
`ge_fibre_path`, `ge_tube_g` and `ge_t_g` are `weak_glue`'s `t`, `ω`,
`e`, `gω` and `gt`. For (c3b), a problem `x xn r r' β u v a` in Glue:
unglue `u`, `v` (`pfam_map (ungl w)`), compose in `A` from `r` to `r'`
(`kan_comp K`), and read the composite over `x' := x ∘ dim_inst n r'`
(restrict along `dim_inst n r'`, as `cap_read` does for `x ∘ wk`); take
`ψ := ds_or β (ds_eq r r')` and `g` the join (`pfam_join`) of `u` and
`v` read over `x'`, `gb` from `kan_comp_tube` and `kan_comp_cap`; then
`weak_glue w K xn' b' ψ g gb (ge_t ...) (ge_tube ...) ...`, read back on
the face `z = r'` along `KanCoe.cap_face_factor`, the factorisation of a
map of the face through `dim_inst`. Its tube and cap laws are `weak_glue_g` on the
two parts of `ψ`. (c3c) then combines `weak_glue_uniform`,
`ge_t_uniform`, `ge_tube_uniform` and `kan_comp_uniform`.

**(c3b) landed** the same day as `TypeTheory/GlueIcomProblem`
(`eq_face_holds`, `end_tube_holds`, `ic_comp`, `ic_b`, `ic_u`, `ic_v`,
`ic_g`, `ic_gb`) and `GlueIcom` (`ic_wg`, `ic_wg_g`, `icom_val`,
`icom_mor`, `icom`, `icom_tube`, `icom_cap`), by the route above; `b'`
is the composite itself read at the end, as `KanStr` composes from `r`
to `r'` directly. For (c3c): build `KanStr (glue_ty w)` with
`kan_comp := icom w K E`, `kan_comp_tube := icom_tube`, `kan_comp_cap
:= icom_cap`; uniformity is `icom`'s values at the restricted problem
(`tube_restrict h u`, `cap_restrict h v`, line `genel_restrict
(cube_lift h) x`) equal to its values at the lifted maps. Reduce it by
`elv` to `ic_wg` at the end: `weak_glue_uniform` with `hb` from
`kan_comp_uniform` (through `kan_comp_elv`, as `wg_base_uniform` does),
`hg` from `pfam_join_elv`, `ht` from `ge_t_uniform` and `hω` from
`ge_tube_uniform`. The two ends differ: the restricted end is `x ∘
lift h ∘ ⟨r'h/z⟩`, the restriction of `x ∘ ⟨r'/z⟩` along `h` by
`dim_inst_lift_subst`, so the restricted inputs live at a line only
pointwise equal to `genel_restrict h xe`; `weak_glue_uniform` and
`ge_t_uniform` want exactly `genel_restrict h xe`, so first prove
congruence forms at pointwise equal lines (as `GlueEquivCongr` does for
`EquivStr`), or move the problem along the path of lines. `ic_wg` takes
31 s to elaborate; mention it, not its unfolding, in statements.

**(c3c) landed** the same day as `TypeTheory/GlueWeakAt`
(`weak_glue_ge_uniform`: `weak_glue_uniform` with `ge_t_uniform` and
`ge_tube_uniform` at any natural line `x'` with `x m (f h) = x' m f` and
any cofibration equal to `ds_pull ψ h`, by funext and path induction on
`x'`) and `GlueKan` (`end_lift_path`, `ic_psi_pull`, `ic_b_uniform`,
`ic_g_uniform`, `icom_uniform`, `glue_kan : KanStr (glue_ty w)`). The
general lemma made congruence forms of `weak_glue` and `ge_t`
unnecessary. Pass `weak_glue_ge_uniform` its inputs as `_` and let the
value lemmas (`ic_b_uniform`, `ic_g_uniform`) fix them: naming the
`ic_*` inputs explicitly took 23 s to elaborate, the holes 0.02 s.
For (c4), source p. 449: `com_Glue := icom_G [β ↦ z.t, ∀z.α ↦
z'.com_T^{z→z'} (β ↦ z.t)(b)] (b)`, `adjust_com` of section 2.7 applied
to `glue_kan` and `T`'s structure under `∀z.α`. `CubeCofibration` has
`ds_forall`, `ds_pull_forall` and `ds_holds_forall`; where the line's
`∀z.φ` holds the line factors through `Restr Γ φ` (as `cof_lift` does
at a point, `GlueEquivLift`) and a Glue family there is `T`'s
(`glue_fam_val`). The tube of the aligned problem is the join
(`pfam_join`) of `t` and `T`'s composite on `∀z.φ`; their agreement on
`β ∧ ∀z.φ` is `kan_comp_tube` of `T`'s structure.

**(c4) split** on 2026-10-29 into (c4a), `adjust_com` for any type, and
(c4b), its application to Glue. **(c4a) landed** the same day as
`TypeTheory/KanAdjustFill` and `KanAdjust`, after the source's section
2.7, p. 443 (rendered). The partial structure is `KP : KanStr` on `A`
restricted to `Γ, φ`; at `F` in `∀z.φ` along `x` (`ds_forall
(cof_sieve φ xn)`) the line `x ∘ lift F` lifts by `cof_lift` and
`adj_comp` composes the lifted problem from `r F` to any name. The
filler `pfill` reads, at `g`, the composite at `g ∘ wk` to `g`'s last
name at `line_at_name g` (`line_at_name_lift`: `line_at_name g ∘ lift
(g ∘ wk) = g`), so no filling structure is needed. `kan_adjust φ K KP`
composes in `K` with the tube `pfam_join t pfill`; `kan_adjust_subst :
kan_subst (incl Γ φ) A (kan_adjust φ K KP) = KP`. Every comparison of
composites at different lines goes through `kan_comp_elv`; give it the
two lines (`x :=`, `x' :=`) and the code family (`C :=`) explicitly when
the goal's values are typed in `A` rather than in `A` restricted, or
unification fails. For (c4b): a path `psh_ty_mor (incl Γ φ) (glue_ty w)
= T` by `PresheafUniverse.path_codepsh_pointwise`, the codes by
`glue_code_at_true` and the actions by `glue_mor_at_true` (as
`PresheafGlueTop.glue_ty_top_incl` does at `φ = 1`), then `kan_adjust φ
(glue_kan w K E) (transport KanStr p^ KT)`, and its restriction to `Γ, φ`
is `transport KanStr p^ KT` by `kan_adjust_subst`.

**(c4b) landed** the same day as `TypeTheory/GlueRestrict`
(`glue_restrict_code`, `glue_restrict : psh_ty_mor (incl Γ φ) (glue_ty
w) = T`) and `GlueAligned` (`glue_kan_restr`, `glue_kan_aligned`,
`glue_kan_aligned_restrict`), by the route above. Declare `w` as a
binder of each declaration there: with `w` in a `Context` command,
the statement `cpsh_ob GR e = cpsh_ob T e` alone did not elaborate in
120 s (pitfalls, "Universes"). (d), the universe of small fibrant types,
needs (a2) and (c4b); its source was not read in this batch.

**(d) split** on 2026-10-29 into (d1) the presheaf of small fibrant
types, (d2) the Kan structure of its generic family, (d3) codes of
small fibrant types, (d4) the equivalence from a line and (d5) the
universe's composition by Glue (Cohen et al., Def. 18, p. 21, and
section 7.1, pp. 15–16, both read). **(d1) landed** the same day as
`TypeTheory/FibUniverse`: `fib_ob c := {A : hs_ob c & KanStr A}`,
`fib_mor f X := (hs_mor f X.1; kan_subst (yoneda_mor f) X.1 X.2)`,
whose laws are `KanCwF.kan_psh_id` and `kan_psh_comp` at `(yoneda_mor
f; idpath)` (`fib_elem_mor`); `fib_fst`, `fib_el` (`hs_el` along
`fib_fst`), and `fib_univ_ty`, `fib_tm_equiv` over codes `uf`, `e_uf`.
For (d2): a natural line `x` of `fib_presheaf` at `[n + 1]` has
`X := x _ id`, and `x m f = fib_mor f X` by naturality; compose with
`X.2` along the identity line of `y [n + 1]` (`genel_point`), moving
the tube and cap along the paths `cpsh_ob (hs_mor f X.1) (m; id) =
cpsh_ob X.1 (m; f)` of codes; uniformity is `X.2`'s at `cube_lift h`,
with `x`'s naturality relating `X` for the restricted line.

**(d2) landed** the same day as `TypeTheory/FibDecodeComp` and
`FibDecode`, by that route: `fib_comp` moves the problem along
`fib_line_point : genel_push (pt X) (id_line _) = x` and composes in
`fib_point_kan X`, `X.2` moved along `fib_el_point : E[pt X] = X.1`.
`fib_comp_uniform` goes through values (`elv`): `kan_transport_elv`
strips the moved structure, `fib_point_comp_elv` replaces the
restricted point by `fib_mor (cube_lift h) X` (a path `Q` from `xn`),
whose structure is `kan_subst` and so `X.2` on the line
`genel_restrict (cube_lift h) (id_line _)`, and `kan_comp_uniform` of
`fib_point_kan X` closes it. Give `elv_pfam_ty` and `elv_pfam_line`
their family explicitly when it sits under `pfam_pull`; with holes
unification picks the wrong line. For (d3), `⌜A⌝ρ` is `(A[pt ρ];
kan_subst (pt ρ) A K)`, and `El ⌜A⌝ = A` with Kan structures is a
comparison of values by the same lemmas.

**(d3) split** on 2026-10-29 into (d3a), the codes and `El ⌜A⌝ = A`,
and (d3b), `⌜El T⌝ = T`. **(d3a) landed** the same day as
`TypeTheory/FibCode`: `fib_code_at c ρ := (hs_char_at A c ρ; kan_subst
ŷρ A K)`, natural by `hs_char_natural` and `kan_psh_comp` at
`code_elem_mor c ρ := (ŷρ; 1)`; `fib_code_el` as `fib_el_point` was
proved; `fib_code_el_kan` by `path_kanstr` and values: strip the moved
structure (`kan_transport_elv_fwd`, then `elv_pfam_line`,
`kan_transport_elv`), and `X.2` is `kan_subst ŷ(x id) A K`, so
`kan_comp_elv K` with `x m f = fmor Γ f (x id)` from `x`'s naturality
closes it. Grab the transported family with `match goal with |- elv
((transport _ ?P ?w).1 m f h) = _` and pass `P` and `w` explicitly: with
holes, `refine (elv_pfam_line _ _ m f h @ _)` failed to unify. **(d3b) landed**
the same day as `TypeTheory/FibCodeDecode`: `fib_decode_unchar : El T =
hs_unchar (fib_fst ∘ T)` as `fib_el_point` was proved, the types by
`hs_char_unchar_at`, and the Kan structures by the same value chain,
with `fib_point_comp_elv` along `Q : fib_mor (x id) (Tρ) = T(ρ · x id)`
(naturality of `T`) and its first tube taken as the second moved along
`ap pr1 Q`. (d4), the equivalence from a line of types, needs (c1)
only; (e) needs (d3b).

**(d4) split** on 2026-10-29 into (d4a) the coercion map, (d4b) the
extension, (d4c) the fibre path and (d4d) uniformity and the
`EquivStr` (Cohen et al., section 7.1, p. 15, read rendered). The
source proves `transpⁱ E` an equivalence by contractible fibres and
Lemma 7; `EquivStr` (c1) asks instead for the extension directly, and
every composite here has a total cap, so nothing is composed on a
sieve. Write `s = ρ γ`, `s' = ρ' γ`, `w = coe^{s→s'}`, and take `b` in
`E(s')`, `a` on `ψ` in `E(s)` and `ω` on `ψ` from `w a` (`j = 0`) to `b`
(`j = 1`). (1) `ω̃(j) := fill^{1→j}_{E(s')} b [ψ ↦ ω]`, total, `ω̃(1) =
b`, `ω` on `ψ`. (2) `Q(i, j) := fill^{s'→i}_E ω̃(j) [ψ ∧ j = 0 ↦
coe^{s→i} a]` over the two-dimensional line, the cap agreeing since
`ω(0) = w a`. (3) `a' := Q(s, 0)`, which is `coe^{s→s} a = a` on `ψ`.
(4) `ω'(j) := comp^{s→s'}_E Q(s, j) [ψ ↦ Q(·, j), j = 0 ↦ coe^{s→·} a',
j = 1 ↦ Q(·, 1)]`, the three tubes joined by `KanJoin`; on `ψ ∧ j = 0`
they agree because `a' = a` there and coercion is uniform. Then `ω'(0)
= w a'`, `ω'(1) = Q(s', 1) = b` and `ω' = Q(s', ·) = ω` on `ψ`. `Q(·, 1)`
needs no `j = 1` face in its tube: the `j = 0` tube is empty there.
**(d4a) landed** the same day as `TypeTheory/LineEnds` (`CtxLine`,
`DimEnd`, `cl_end_at`, `cl_end`, `cl_ty`, `cl_kan`) and `CoeMap`
(`kan_coe_fill_elv`, `coe_at`, `coe_at_natural`, `coe_map`). The line
is a map `ℓ : Γ(n) → Δ(n + 1)` with natural ends, not a type over `Γ ×
I`, because (d5) needs the line `f ↦ cube_lift f` from `y[n], φ` to
`y[n + 1], φ wk`. Naturality of `coe_map` is a chain of values:
`kan_coe_fill_elv` moves to the restricted line, then
`kan_coe_fill_uniform`, `elv_pfam` along `dim_inst_restrict`, and the
filler's own naturality. Bind each presheaf of these files as an
argument: declared by `Context`, every statement mentioning two of them
took about 5 s (pitfalls, "Universes").

**(d4b) split** the same day into (d4b1), the line of a generalised
element and partial coercion, and (d4b2), steps (1)–(3) above, since
the tube of `Q` on `ψ ∧ j = 0` is the coercion of the partial `a`,
which no single composite gives (its cap would be partial). **(d4b1)
landed** as `TypeTheory/LineGenEl` (`dim_lastof`, `dim_inst_lastof`,
`cl_genel`, `isnaturalel_cl_genel`, `cl_genel_restrict`,
`cl_genel_point`) and `CoePartial` (`elv_kan_coe_same`,
`elv_kan_coe_point`, `pcoe_at_natural`, `pcoe`, `pcoe_end`,
`pcoe_restrict`), with `CoeMap.kan_coe_point_natural`, the naturality
of coercion at a point for any ends. For (d4b2): the composites of `ω̃`
are in `cl_kan E ρ'` over `wk x`; `Q` is over the line `cl_genel ℓ (wk
x)` at `[n + 2]` (base `[n + 1]` with `j`, last name `i`), with tube
`pcoe` of `pfam_restrict (cube_wk n) a` on `ψ wk`, cut to `j = 0` by
`pfam_mono`, and its cap `ω̃` moved to the face `i = ρ'` along
`dim_lastof`: on that face the points of `cl_genel` differ from those
of `E(ρ')` over `wk x` only in the last coordinate, so values move by
`transport` along a path of dimension terms, compared through `elv`.

**(d4b2) landed** the same day as `TypeTheory/LineGenElEnd`
(`end_sect`, `end_sect_natural`, `end_point`, `pfam_end_sect`,
`cl_genel_end`), `CoeSquare` (`pfam_repoint_on`, `de_genel`,
`de_genel_face`, `cl_genel_face`, `sq_cap`, `sq_tube`, `sq_agree`,
`coe_square`, `coe_square_tube`, `coe_square_cap`) and `CoeExtend`
(`path_fill`, `sq_sieve`, `coe_fill_start`, `coe_ext_square`,
`face0_point`, `coe_ext`, `coe_ext_agree`). The cap is not moved along
`dim_lastof` by hand: `pfam_repoint_on` moves any family along points
equal on its sieve, and on the face `z = ρ'(y id)` the points of `E(ρ')`
at `y (f wk)` equal those of `cl_genel ℓ y` (`cl_genel_face`). `Q(ρ, ·)`
is read by `cl_genel_end`, the values at `end_sect g = ⟨g, ρ (y g)⟩`,
after restricting `Q` to the face `j = 0` and moving it to the line of
`x` (`face0_point`). For (d4c): `ω'` composes in `K` over `cl_genel ℓ
(wk x)` from `de_genel ρ (wk x)` to `de_genel ρ' (wk x)`, with cap `Q`
cut to that face by `pfam_mono`, and tube the join (`KanJoin`) of `Q`
on `ψ wk`, `pcoe` of `tube_const a'` on `j = 0` and `Q` on `j = 1`;
the pieces agree on `ψ ∧ j = 0` by `coe_ext_agree` and on `ψ ∧ j = 1`
trivially. `ω'` is then the composite read on the face `i = ρ'`:
generalise `cl_genel_end` to a family on any sieve holding every
`end_sect g`, since the composite is defined only on that face.

**(d4c) landed** the same day as `TypeTheory/CoeFibreTube`
(`fib_sieve`, `cap_sieve_disjoint`, `fib_tube_psi`, `fib_tube_0`,
`fib_tube_1`, `fib_tube_ends`, `fib_tube`, `fib_cap`, `fib_tube_cap`)
and `CoeFibrePath` (`coe_fib_comp`, `coe_fib_path`, `coe_fib_path_tube`,
`coe_square_face`, `coe_fib_path_start`, `coe_fib_path_end`,
`coe_fib_path_agree`, `coe_fib_path_fibre`), by that route, with
`cl_genel_end_on` (a family on any sieve holding the maps
`end_sect`), `end_sect_holds`, `end_sect_face` and `de_genel_at` in
`LineGenElEnd`, and `face0_map` in `CoeExtend`. `pfam_join` and
`pagree_join` need their sieves `S`, `S'` and `A := E` given: a `Tube`
does not unify with the `PFam` on the pulled-back sieve. For (d4d), the
`EquivStr` for `coe_map`: `eqv_el := coe_ext`, `eqv_path :=
coe_fib_path`, `eqv_el_agree := coe_ext_agree`, `eqv_path_agree :=
coe_fib_path_agree`, `eqv_path_fibre := coe_fib_path_fibre`; what is
left is the two uniformity fields. They compare values (`elv`) of the
restricted problem with the composed maps: `kan_fill_uniform` and
`kan_comp_uniform` for the restricted fillers and composite, after
showing that each restricted tube and cap (the `ω̃` of `path_fill`,
`sq_tube` through `pcoe_restrict`, `sq_cap`, `fib_tube`) has the values
of the problem built from `b'`, `a'`, `ω'`, which the hypotheses give
only pointwise, so through `kan_comp_elv`, and a `kan_fill` analogue of
it, rather than equalities of families.

**(d4d) split** on 2026-10-29 into (d4d1), the uniformity of `coe_ext`,
and (d4d2), that of `coe_fib_path` and the `EquivStr`. **(d4d1) landed**
the same day as `TypeTheory/KanFillValue` (`kan_fill_elv`,
`kan_fill_restrict_elv`: with `kan_fill_uniform`, a problem whose line,
tube and cap have the values of another at the maps composed with `h ↑`
has the values of its filler there; the end and the sieve are given as
equations, `r' = dim_subst r h` and `φ' = ds_pull φ h`) and
`CoeExtendUniform` (`comp_lift_wk`, `sq_sieve_pull`,
`path_fill_uniform`, `pcoe_elv`, `coe_ext_square_uniform`,
`coe_ext_uniform`). `pcoe_restrict` did not apply: its restricted family
lives over `genel_restrict h y`, not over `wk (x h)`, so `pcoe_elv`
compares coercions at maps whose points, values and last coordinates
agree. The square's line is compared through `cl_genel_restrict`, its end
through `de_genel_at`. **(d4d2) landed** the same day as `kan_comp_restrict_elv` in
`KanFillValue` (from `kan_comp_elv` and `kan_comp_uniform`, with both
ends given as equations), `CoeFibreUniform` (`cap_lift_holds`,
`cap_wk_holds`, `ends_sieve_pull`, `fib_sieve_pull`, `fib_tube_uniform`,
`coe_fib_comp_uniform`, `end_sect_wk_restrict`, `coe_fib_path_uniform`)
and `CoeEquivStr` (`coe_equivstr : EquivStr (coe_map ℓ K ρ ρ')`).
The tube's values come from `pfam_join_elv` twice, with the pieces named
explicitly: given as `_`, the sieve of a membership proof is not yet known
when the proof is elaborated. `CoeExtendUniform` now names the shared
equations (`comp_wk_wk_restrict`, `wk_pull_restrict`,
`cl_genel_wk_restrict`, `de_genel_wk_restrict`). For (d5), the
equivalence `equivⁱ E(i/1−i)` of the Glue composite, from `E(i1)` to
`E(i0)`, is a coercion from the end `r'` to the end `r`; `coe_equivstr`
takes any two ends, so no reversed line is needed.

**(d5) split** on 2026-10-29 into (d5a)–(d5f), following Angiuli et
al. (MSCS 2021), section 2.12, p. 450 (rendered): in the Cartesian
setting the composite from `r` to `r'` must be the cap where `r = r'`,
so the universe composes to `Glue [φ ↦ (E(r'), coe^{r'→r}), r = r' ↦
(B, id)] B`, and the two equivalence structures must agree on `φ ∧ r =
r'`. The source gets that by transporting the identity's structure
along the line; here both are built from the same fill and compared by
values. **(d5a) landed** the same day as `TypeTheory/IdEquivStr`:
`cpshmap_id`, `id_ext KZ xn b ω e1 := cap_read x (inr false)` of
`path_fill KZ xn b ω e1` (a total family, cut to the face by
`pfam_mono`), `id_ext_agree`, `id_path_fibre` (the face `j = 0` by
`face0_map`), `id_ext_uniform` (`cap_read_uniform` of
`path_fill_uniform`; give both caps explicitly, with holes the
expected type does not unify) and `id_equivstr`. The extension depends
only on `b`, `ω` and the end `snd e`, not on `a`, so (d5b) can compare
`coe_ext ℓ K ρ ρ' xn b a ω e` with `id_ext (cl_kan ℓ E ρ' K) xn b ω (snd
e)` directly. For (d5b), where `ρ` and `ρ'` agree along `x`: by
`coe_ext_value` the extension is `coe_ext_square` at `end_sect ρ x m g`
lifted along the face `j = 0`; that map lies on the square's cap face
`de_genel ρ' (wk x)`, so `kan_fill_cap` gives the value of `sq_cap`,
which is the fill `ω̃` at the matching map (`cl_genel_face`). The path
is `coe_fib_comp` read at `i = ρ'`, a composite whose ends coincide, so
`kan_comp_cap` gives its cap `Q(ρ, ·)`, the same face of the square.
That route worked. **(d5b) landed** the same day as
`TypeTheory/CoeSameEnds`: `de_agree_genel` (ends equal at the centre
of a natural `x` agree at every point), `coe_map_same_at` (by
`elv_kan_coe_same`), `coe_ext_same` (`end_sect ρ x m g` lifted along
`j = 0` is `end_sect ρ' (wk x) m (g ∘ d0)`, by `cube_lift_comp`, then
`coe_square_face` and `id_ext_value`) and `coe_fib_path_same` (the
membership `end_sect_holds ρ'` moved to the face `de_genel ρ (wk x)`,
then `kan_comp_cap` and `coe_square_face`), with Examples stating both
as fields of `coe_equivstr` and `id_equivstr`. The hypothesis is
pointwise, `de_at ρ (x g) = de_at ρ' (x g)` for every `g`. For (d5c):
terms of the universe type over `Γ` are maps `Γ → fib_presheaf`
(`FibUniverse.fib_tm_equiv`), and the elements of `Γ, φ` at `c` are
the points where `φ` holds (`PresheafCofType.psh_restrict_equiv`); a
partial element of the universe on a sieve `S` of `[n]` is such a map
from `y[n], S`, read at each `f` in `S`, and (d2)'s decoding gives the
type `E` with its Kan structure. **(d5c) landed** the same day as
`TypeTheory/UnivPartial`: `ds_cof S : NatTrans (y c) cof_psh` (`f ↦
ds_pull S f`), `cof_holds` and `cof_point` (a point of `y c, S` is a
map in `S`, through `ds_cof_at`, which costs an `id_left`), `upart xn t
: NatTrans (y c, S) F` from any `t : PFam (fib_univ_ty Γ) x S` over a
natural `x` (naturality is `t.2` at `xn`, then `eisretr`, as in
`fib_tm_nat`), `upart_ty` and `upart_kan` (`fib_decode_kan` along it),
`cube_line φ` (`z ↦ cof_point (cube_lift z.1) _`; naturality by
`apply path_sigma_hprop`, not `exact (path_sigma_hprop _ _ _)`, whose
first components do not unify), `de_term φ r` (`z ↦ dim_subst r z.1`;
give `Build_DimEnd` its `Γ` and the type of `z`), and `tube_end_ty`,
`tube_end_kan`, `E(r)` for a tube. For (d5d): the context is `y[n],
ds_cof φ` and the coercion `coe_map (cube_line φ) (upart_kan xn t)
(de_term φ r') (de_term φ r)`; the other face is `CubeCofibration.ds_eq
r r'`, and the cap `B` is a `PFam` on `cap_sieve n r`, so `upart` of the
cap is over `y[n + 1], cap_sieve n r`, to be pulled back to `y[n]`
along `g ↦ g ⊕ 1` followed by the end `⟨r g/z⟩`.

**(d5d) split** on 2026-10-29 into (d5d1) the type, (d5d2) the map
and (d5d3) the equivalence structure. **(d5d1) landed** the same day
as `TypeTheory/UnivCompType`, with the context `y[n], φ ∨ (r = r')`
(`ds_cof (ds_or φ (ds_eq r r'))`), not a pullback of the cap: the
tube and the cap are read at `r'` (`end_tube`, `end_cap`, by
`pfam_restrict (dim_inst n r')`) and joined (`ucomp_fam`), then
decoded (`ucomp_tm`, `ucomp_ty`, `ucomp_kan`); the base is
`cap_end_tm`, `f ↦ b (f ⟨r⟩)`, over `y[n]`, with `cap_end_ty`,
`cap_end_kan`. The comparisons are equalities of classifying maps,
checked pointwise by `pagree_join_l`/`_r`, `pfam_ap` (a partial
element of the universe at equal maps) and the map equalities
`inst_lift` (`(r f)/z ∘ (f ⊕ 1) = f ⟨r⟩`) and `inst_eq`:
`ucomp_tm_tube`, `ucomp_tm_cap`, `tube_end_tm_cap`, and as types
`ucomp_ty_tube : (restr_mono in_l)* ucomp_ty = tube_end_ty r'`,
`ucomp_ty_cap` and `tube_end_ty_cap : tube_end_ty r = (incl φ)*
cap_end_ty`. For (d5d2): `EquivStr` depends on the two types and the
map only, so `coe_map (cube_line φ) (upart_kan xn t) (de_term φ r')
(de_term φ r)` and `coe_equivstr` can be carried along these paths by
`transport`; on `r = r'` the map is the transport along `ucomp_ty_cap`.
What is left is a join of maps (and, for (d5d3), of equivalence
structures) over `Γ, φ ∨ ψ` from maps on `Γ, φ` and `Γ, ψ` (via
`restr_mono`) agreeing where both hold; the agreement is (d5b)'s
`coe_map_same_at`, read through the transports. In `cart_cube`'s
opposite, `intros m k g` gives `g : hom m k` there; `change (hom (A
:= cart_cube) k m) in g` before using `assoc` on it.
**(d5d2) landed** the same day as `TypeTheory/CpshMapJoin`
(`restr_l`, `restr_r`, `MapsAgree`, `join_at`, `elv_join_l`/`_r`,
`join_natural`, `cpshmap_join`, with `tr_map`, `cpshmap_transport` and
`elv_cpshmap_transport`) and `TypeTheory/UnivCompMap` (`ucomp_map_l`,
coercion carried by `cpshmap_transport` along `ucomp_ty_tube` and
`tube_end_ty_cap @ cap_sub_l^`; `ucomp_map_r`, `cpshmap_id` along
`ucomp_ty_cap`; `ucomp_maps_agree` by `coe_map_same_at` at `(m;
cof_point φ f p)` with `(fst (ds_holds_eq r r' f) p')^`; `ucomp_map :
PshPartialMap (ds_cof (ds_or φ ψ)) ucomp_ty cap_end_ty`;
`ucomp_map_tube`, `ucomp_map_cap`). Values are compared by `elv`, so
every transport between points over the same map, or along a path of
types, drops out (`elv_transport`, `elv_transport_ty`). For (d5d3):
`EquivStr` depends only on `X`, `Y`, `w`, so `coe_equivstr` and
`id_equivstr` (with `kan_subst (incl ψ) cap_end_kan` for `KZ`) carry
along the same paths by `transport`, as `cpshmap_transport` does. What
is left is a join of equivalence structures over `y c, S ∨ S'`: at a
natural `x : GenEl (cube k)` take the first where `S` holds at `x id`
(then everywhere on `x`), else the second; the uniformity fields,
between a point where `S` fails and a restriction where it holds, need
the two structures' `eqv_el` and `eqv_path` values to agree where both
hold, which is (d5b)'s `coe_ext_same` and `coe_fib_path_same`. Declare
the types and maps of a join as binders of each declaration, not by
section `Context`: `join_at` under a `Context` of `T`, `Y`, `w1`, `w2`
took 56 s, as binders 4 s.
**(d5d3) split** on 2026-10-29 into (d5d3a), the join, and (d5d3b),
the two structures of the universe's composite. **(d5d3a) landed** the
same day as `TypeTheory/EquivStrSubst` (`sub_el`, `sub_path`: a
structure of `subw σ w` read over `x` along `P : genel_push σ x' = x`,
inputs by `KanSubst.pfam_pull` of their transports, outputs by
`pfam_push`; `elv_sub_el`, `fibre_pull`, and `eqv_el_uniform_elv`,
uniformity for inputs over any `x2` with `genel_restrict h x = x2`),
`EquivStrSides` (`genel_l xn p`, `f ↦ cof_point S (x f).1 _`, and
`genel_l_path`; `jl_el`, `jr_el`, `StrsAgree` as equalities of `jl_el`
and `jr_el` and of the paths, `join_el` by `orb_case` at `x id`,
`join_el_l`/`_r`) and `EquivStrJoin` (`equivstr_join E1 E2 ag :
EquivStr w` for `E1 : EquivStr (subw rl w)`, `E2 : EquivStr (subw rr
w)`). For (d5d3b): `E1` and `E2` must be structures of `subw rl
ucomp_map` and `subw rr ucomp_map`, not of `ucomp_map_l`, `_r`;
these maps are equal (`path_sigma_hprop`, values by `elv_join_l`,
`_r`), so carry `coe_equivstr` along `ucomp_ty_tube` and that path.
For `r = r'`, `id_equivstr` with `kan_subst rr ucomp_kan` may serve
better than the cap's Kan structure. The agreement is by values: at
`genel_l`, `coe_ext_same` gives `id_ext (tube_end_kan r')`, so what is
left is that `id_ext` of two Kan structures `kan_subst τ fib_el_kan`
(`FibDecode.fib_decode_kan`) have the same values where `genel_push τ`
of the two elements agree in `F` (`ucomp_tm_tube`, `ucomp_tm_cap`):
`kan_subst`'s composite is `fib_el_kan`'s at the pushed element
(`kan_subst_value`), so a lemma that `kan_comp` respects a path of
elements and inputs equal by values should carry it.
**(d5d3b) landed** the same day as `TypeTheory/KanFillSubst`
(`kan_fill_subst`, `path_fill_subst`, `id_ext_subst`: fillers of
`kan_subst σ A K` are `K`'s at the pushed element; `path_fill_line`,
`id_ext_line`: along a pointwise path of elements and inputs equal by
values), `EquivStrTransport` (`equivstr_transport` along paths of
types, `eqv_el_map_path` along a path of maps; `elv_pfam_ty` is in
`KanPiApp`),
`UnivCompStrs` (`ucomp_map_sub_l`, `_r`; `ucomp_str_l` from
`coe_equivstr`, `ucomp_str_r` from `id_equivstr` of the cap's Kan
structure on `r = r'`) and `UnivCompEquiv` (`ucomp_strs_agree`,
`ucomp_equivstr : EquivStr ucomp_map`). For (d5e): Glue over `φ ∨ (r =
r')` with `ucomp_map` and `ucomp_equivstr`, base the cap's type; its
aligned Kan structure is (c4b)'s.
**(d5e) landed** the same day as `TypeTheory/FibCodeSubst`
(`fib_decode T := (T* El; fib_decode_kan T)`, `fib_decode_comp` by
`ty_subst_comp` of `KanCwF.fib_cwf`, and `fib_code_subst : fib_code
(A[σ]) (kan_subst σ A K) = σ ; fib_code A K`, by injectivity of
decoding through `fib_code_decode` and `fib_el_code`) and
`TypeTheory/UnivCompGlue` (`ucomp_glue`, `ucomp_glue_kan` =
`glue_kan_aligned ucomp_map cap_end_kan ucomp_equivstr ucomp_kan`,
`ucomp_code := fib_code ucomp_glue ucomp_glue_kan : y[n] → F`,
`ucomp_code_restrict` (= `ucomp_tm` on `φ ∨ (r = r')`, from
`fib_code_subst`, `glue_restrict`, `glue_kan_aligned_restrict` and
`fib_code_decode`), `ucomp_code_tube`, `ucomp_code_cap`). Pass
`glue_kan_aligned` the Glue parameters by name (`(pshpic := pshpic)`
and so on); the code's comparisons are of natural transformations,
with `restr_l`/`restr_r` of `CpshMapJoin` and `path_nattrans` for the
composite inclusions.
**(d5f) split** on 2026-10-29 into (d5f1) the composite as a cap,
(d5f2) Glue's aligned Kan structure under substitution and (d5f3)
uniformity. **(d5f1) landed** the same day as `TypeTheory/UnivCompCap`
(`caps_eq_holds`, `code_pfam` (a map `y[n] → U` read along `cube_wk
n`, over any line and sieve), `ucomp_cap`, `ucomp_cap_tube`,
`ucomp_cap_cap`). A path of natural transformations is read at a
point with `ap10 (apD10 (ap (@nt_component _ _ _ _) P) m) z`; plain
`ap (fun s => nt_component s m)` fails to unify `opposite cart_cube`
with `cart_cube`. For (d5f2) and (d5f3): uniformity needs the
Glue type, `glue_kan_aligned` and `ucomp_equivstr` of the data
restricted along `h : [k] → [n]` to be those restricted, which no
lemma states yet; compare codes, where `fib_code_subst` turns a
restriction of `ucomp_code` into the code of the restricted type.
(d5f2) was split on 2026-10-29 into (d5f2a), `kan_adjust` along `σ`;
(d5f2b), `glue_kan` along `σ`; and (d5f2c), `glue_kan_aligned` along
`σ`. **(d5f2a) landed** as `TypeTheory/KanAdjustSubst`
(`kan_restr_subst`, `kan_adjust_subst_along`, and the helpers
`elv_kan_transport`; `KanPiApp.elv_transport` at
`fun B => cpsh_ob B d` carries a value along a path of types). Its proof compares the
composites with `kan_comp_elv`, case by case on the joined tube
(`pagree_join_l`/`_r` with every argument given, since `?S'` does not
unify with a pulled-back `ds_or`). For (d5f2b), compare `icom`'s
values as code-element pairs across `glue_ty_subst`: two Glue elements
agree when their `unglue` agree and they agree where `φ` holds
(`GlueInMor.glue_ext`, used in `GlueWeak`); `unglue` of `icom` is
`ic_b` (`K`'s composite) and its value where `φ` holds is `ge_t` (`E`'s
extension, `eqv_subst_value`). (d5f2c) then needs only `transport
KanStr e (kan_adjust ..)` along a path of types, by `destruct e`.
(d5f2b) was split the same day into (d5f2b1), Glue's data along `σ`,
and (d5f2b2), `glue_kan` along `σ`. **(d5f2b1) landed** as
`TypeTheory/GlueDataSubst` (`elv_eqv_el_line`,
`partial_map_subst_path`, `glue_eqv_subst`, `elv_glue_eqv_subst_el`,
`unglue_subst_at`, `unglue_glue_ty_subst`). For (d5f2b2), state the
theorem with `glue_eqv_subst σ w E` and `kan_subst σ A K`; along a
line `x` of `Δ` the lifted lines of `GlueEquivLift.cof_lift` for `φσ`,
pushed along `σ⁺`, equal those for `φ` along `σ ∘ x` by
`path_sigma_hprop`, which gives `elv_glue_eqv_subst_el`'s `Q`.
(d5f2b2) was split the same day into (d5f2b2a), Glue's extension and
weak glueing along `σ`, and (d5f2b2b), `glue_kan` along `σ`.
**(d5f2b2a) landed** as `TypeTheory/GlueWeakSubst` (`ge_t_subst`,
`ge_tube_subst`, `wg_base_subst`, `weak_glue_subst`,
`weak_glue_ge_subst`). For (d5f2b2b), `glue_kan`'s composite is
`icom`, whose value at `f1` is `ic_wg` at `f1 ∘ wk` (`icom_value`), so
after `path_kanstr`, `elv_inj` and `elv_kan_transport` the goal is
`weak_glue_ge_subst` at the end line `x ∘ ⟨r'/z⟩`, with `Q` by funext
and `hb`, `hg` the values of `ic_b` (`kan_comp_elv K`, as in
`GlueKan.ic_b_uniform`) and of the join `ic_g` (`pagree_join_l`/`_r`
case by case, as in `wg_base_subst`). State such lemmas with every
variable a binder, not under a section `Context` (pitfalls,
"Universes").
**(d5f2b2b) landed** as `TypeTheory/GlueKanSubst` (`glue_kan_subst`,
with `elv_ungl_subst`, `elv_unglue_subst` read through `unglue_map`:
applying `elv_unglue_subst` to a goal stated with `(ungl w).1` timed
out, the restated lemma did not). For (d5f2c), `glue_kan_aligned w K E`
is `kan_adjust` of `glue_kan w K E` and the structure on the restriction
to `φ` carried from `T`'s; along `σ` combine `kan_adjust_subst_along`
with `glue_kan_subst`, and carry `kan_adjust` along the path of types
`glue_ty_subst` by `destruct` on a generalised path. It also needs
`GlueAligned.glue_kan_restr w KT` along `σ`, compared with
`kan_restr_subst` of it: no lemma states that yet.

**(d5f2c) landed** as `TypeTheory/GlueAlignedSubst`
(`glue_kan_restr_subst`, `glue_kan_aligned_subst`), with
`KanAdjustSubst.kan_subst_transport` and `kan_adjust_transport`
(`destruct` on the path of types). No generalised path was needed:
`glue_kan_restr_subst` compares two transports of `KT[σ⁺]` between the
same types, and `path_ishprop` makes the paths equal, `Ty` being a set
(`PresheafTypes.ishset_codepsh`). For (d5f3), `glue_kan_aligned_subst`
gives the Kan structure on `ucomp_glue` restricted along `h` once its
`w`, `E` and `KT` restricted along `h` are shown to be those of the
restricted problem; that comparison is the part no lemma states yet.
(d5f3) was split on 2026-10-29 into (d5f3a), the classifying maps
along `h`; (d5f3b), `ucomp_map` along `h`; (d5f3c), `ucomp_equivstr`
along `h`; (d5f3d), `ucomp_code` along `h` and `ucomp_cap` uniform
(since split into (d5f3d1) and (d5f3d2));
and (d5f3e), the universe's Kan structure. **(d5f3a) landed** as
`TypeTheory/UnivCompTypeSubst` (`restr_along`, `ucomp_sieve_pull`,
`ucomp_restr`, `ucomp_tm_subst`, `cap_end_tm_subst`,
`ucomp_decode_subst`, `cap_end_decode_subst`). Its lemmas over
`fib_univ_ty` failed with a universe inconsistency under a section
`Context` for `U`, `El`, `uf`, `e_uf` and the problem; as binders they
elaborate. In `ucomp_tm_subst`, `pagree_join_l`/`_r` need their
`end_tube`, `end_cap` and the map `cat_comp z.1 h` given, since the
proof's type names `z.1` only. For (d5f3b): `glue_ty_subst σ w` is over
the cofibration `nattrans_comp σ (ds_cof S)`, at `f` the sieve `ds_pull
S (f h)`, while the restricted problem's is `ds_cof S'` with `S' = φh ∨
(rh = r'h)`, at `f` the sieve `ds_pull S' f`. They are equal
(`ds_pull_comp`, then `ucomp_sieve_pull`), not by conversion, so
`rmor (yoneda_mor h) (ds_cof S)` and `ucomp_restr` differ by a
transport along that path of cofibrations; compare the Glue data across
it as one Σ-type, by path induction on the cofibration.
**(d5f3b) landed** as `TypeTheory/UnivCompMapSubst`
(`kan_coe_decode_elv`, `ucomp_coe_subst`, `ucomp_map_subst_at`), by
values (`elv`), at points `cof_point S' f hf` against `cof_point S (f h)
hf'`, so no path of cofibrations was needed. Coercion in a decoded type
is a filler of `fib_el` (`kan_fill_subst`), so `kan_fill_elv` compares
two of them along lines with the same points. Unifying
`kan_fill_subst _ … _` against the unfolded coercion timed out (over 90
s); stating the general lemma `kan_coe_decode_elv` over any two maps
into the universe, with every argument given, elaborates at once. For
(d5f3c): `ucomp_equivstr` is `EquivStrJoin.equivstr_join` of
`ucomp_str_l` (coercion's structure) and `ucomp_str_r` (the identity's);
`UnivCompEquiv.ucomp_strs_agree` reads its `eqv_el` and `eqv_path`
values through `elv_sub_el`, `eqv_el_map_path`, `elv_eqv_el_transport`,
`coe_ext_same` and `coe_fib_path_same` down to `id_ext` and
`path_fill` of decoded types, so compare them along `h` by
`KanFillSubst.id_ext_subst`, `path_fill_subst` and the `_line` lemmas, as
that proof does, with `ucomp_coe_subst`'s path of lines.
**(d5f3c) split, and (d5f3c1) landed** as `TypeTheory/CoeExtDecode`
(`coe_ext_decode_elv`, with `decode_cl_genel`, `decode_cl_end`,
`sq_tube_decode_elv`, `sq_cap_decode_elv`, `path_fill_cl_decode_elv`).
`ucomp_str_l`'s fields are `coe_ext` and `coe_fib_path` of the line
`cube_line φ`, three and more nested fillers, so (d5f3c) became (c1)
`coe_ext`, (c2) `coe_fib_path` and (c3) the join along `h`. The
hypotheses are on the line's points under the two maps (`pc`, at
`cl_at` of the line's points) and on the ends (`pr`, `pr'`), so the
restricted problem's line meets them through `ucomp_coe_subst`'s path
`pfam_ap … (cube_lift_comp f h)`. Each subgoal of `kan_fill_elv` went
into its own lemma: in the main proof a failed step printed some 8k
tokens of context. Give `path_fill_line` its families explicitly, with
the naturality proofs `kan_fill_subst`/`path_fill_subst` produce
(`isnaturalel_restrict _ (isnaturalel_push σ xn)`, not
`isnaturalel_push σ (isnaturalel_restrict _ xn)`); left to unification
`pb` does not match. For (d5f3c2): `CoeFibrePath.coe_fib_path` is
`coe_fib_comp` read at the end `ρ'`; compare it as `coe_ext_value` was
compared here, then (d5f3c3) cases on `φh` and `rh = r'h` as
`ucomp_map_subst_at` does, through `join_el_l`/`join_el_r` and
`elv_glue_eqv_subst_el`.
**(d5f3c2) landed** as `TypeTheory/CoeFibPathDecode`
(`coe_fib_path_decode_elv`, with `fib_tube_decode_elv` and
`fib_tube_0_decode_elv`), under the hypotheses of
`coe_ext_decode_elv`. `CoeExtDecode` now exports the square
comparison `coe_ext_square_decode_elv`, which both use, and
`KanCapRead.pfam_join_elv_ty` compares joins over two code presheaves
(`pfam_join_elv` is its case of one). `coe_fib_comp` in a decoded type
is `kan_comp fib_el_kan` along the pushed line by conversion
(`kan_subst_value`), so `kan_comp_elv` takes it once its tubes, caps
and agreement proofs are given explicitly. Name `C` in `elv_pfam` and
`A1`/`A2` with the sieves in `pfam_join_elv_ty`: a `Cap` or `Tube`
does not unify with `PFam ?C`. For (d5f3c3), on `φh` the two fields of
`ucomp_str_l` are now compared by `coe_ext_decode_elv` and
`coe_fib_path_decode_elv`, with `pc`, `pr`, `pr'` from
`ucomp_coe_subst`'s line path.
**(d5f3c3) split, and (d5f3c3a) landed** as `TypeTheory/UpartCoeSubst`
(`upart_line_subst`, `coe_ext_upart_subst`, `coe_fib_path_upart_subst`)
and `TypeTheory/UnivStrLSubst` (`ucomp_str_l_subst_el`, `_path`). The
row became (c3a) `ucomp_str_l` along `h`, (c3b) `ucomp_str_r` along
`h`, (c3c) the join `ucomp_equivstr` with `glue_eqv_subst`. The lines
are related by `pz : (z' m g).1 = cat_comp (z m g).1 h`; the inputs'
types are left as `_`, fixed by the conclusion. `unfold ucomp_str_l`,
`rewrite (fst (eqv_el_map_path …))` on each side and
`elv_eqv_el_transport` reach `coe_ext` of the carried inputs; there
`coe_ext_decode_elv` with `_` for the inputs took 21 s, then timed
out, while the same lemma over variable inputs (`coe_ext_upart_subst`)
takes them at once. For (c3b), do the same for `ucomp_str_r`: it is
`id_equivstr` of `cap_end_kan` restricted to `r = r'` (`kan_subst`
along the inclusion), carried along `ucomp_ty_cap`, `cap_sub_r` and
`ucomp_map_sub_r` (`UnivCompStrs`); compare `id_ext` and its path by
`KanFillSubst.id_ext_subst`, `path_fill_subst` and the `_line` lemmas,
as `UnivCompEquiv.ucomp_strs_agree` does, with `cap_end_tm_subst`
(d5f3a) for the points. (c3c) then reads `ucomp_equivstr` through
`join_el_l`/`join_el_r` on each face and `elv_glue_eqv_subst_el`.
**(d5f3c3b) landed** as `TypeTheory/IdDecodePush`
(`path_fill_decode_push_elv`, `id_ext_decode_push_elv`) and
`TypeTheory/UnivStrRSubst` (`ucomp_str_r_subst_el`, `_path`, in the
statement shape of (c3a); `pa` is unused, since `id_ext` does not read
`aa`). The decoded types are `σ*(c*El)` with `σ` the inclusion
`psh_restrict_incl` and `c` the cap's code `cap_end_tm`, so
`path_fill_subst` twice on each side reaches `fib_el_kan`, where
`path_fill_line` needs only `c (σ z') = c' (σ' z)`
(`cap_end_incl_subst`, from `cap_end_tm_subst` and `pz`). Read a path
of natural transformations at a point with
`ap (fun T : NatTrans _ _ => T m w)`: without the annotation `ap`
expects a path of functions. Again the comparison is stated over
variable inputs first (`id_ext_cap_end_subst`,
`path_fill_cap_end_subst`), with `eqv_el` of `id_equivstr` in the
conclusion, so that `refine` against the carried inputs unifies at
once; the file builds in 3 s. (c3c) is next.
**(d5f3c3c) landed** as `TypeTheory/UnivEquivStrSubst`
(`ucomp_equivstr_subst_el`, `_path`: the two joined structures at `z`
and `z'` with `(z' m g).1 = (z m g).1 h`) and
`TypeTheory/UnivGlueEqvSubst` (`glue_ucomp_equivstr_subst_el`, `_path`:
`glue_eqv_subst (yoneda_mor h)` of the original's structure at `x0`
with `(x0 m g).1 = (z m g).1`, against the restricted problem's at
`z`). Case on `ds_holds_or` at `z`'s centre; on the left the point
under `h` holds `φ` by `transport (ds_holds φ) (pz _ _)^`, on the right
first `transport` along `(ds_pull_eq r r' h)^`. `join_el_l`/`_r` take
the agreement proof `ucomp_strs_agree` explicitly, `elv_sub_el`
reaches `eqv_el` at `genel_l`/`genel_r`, and the (c3a)/(c3b) theorems
take the carried inputs as `_`, their values read by `elv_pfam_line`
and `elv_tube_line`. `isfibrepath_push σ xn e` takes only those three
explicitly. Applying `ucomp_equivstr_subst_el` straight to the goal
`glue_eqv_subst` leaves (after `eqv_el_map_path` and
`elv_eqv_el_transport`) timed out at 190 s: the goal is `eqv_el
(eqv_subst σ E) x0 …`, which must unfold to `E` at the pushed line. The
same step stated over variable inputs (`eqv_subst_ucomp_equivstr_el`,
any `σ` with `σ x0 = z h`) takes the pushed inputs explicitly and is
instant; the glue theorems' `Qed` then takes about 9 s each, and the
file 40 s. For (d5f3d): `UnivCompGlue.ucomp_code` is `fib_code` of
`ucomp_glue` with its Kan structure `ucomp_glue_kan`, so along `h` it
needs `ucomp_map_subst_at` (d5f3b) for the Glue map and these theorems
for the structure, with (d5f2c) for the Kan structure.
**(d5f3d) split, and (d5f3d1) landed** as `TypeTheory/GlueAlignedPath`
(`restr_cast`, `path_equivstr`, `glue_aligned_path`). The original's
Glue data along `y h` (after `fib_code_subst`, `glue_ty_subst` and
`glue_kan_aligned_subst`) lie over `nattrans_comp (y h) (ds_cof S)`,
the restricted problem's over `ds_cof S'`; `glue_aligned_path` equates
the two fibrant Glue types from a path `pφ` of cofibrations,
`ty_subst FTy (restr_cast pφ)` of `(T, K_T)` against `(T', K_T')`,
`(A, K) = (A', K')`, the maps' values at points with the same point
of `Γ`, and the structures' values in the hypothesis shape of
`glue_ucomp_equivstr_subst_el`/`_path`. Its proof is path induction:
`destruct` a path of pairs only after `simpl` on its projections, or
abstracting the second component is ill-typed. For (d5f3d2): `pφ` is
`path_nattrans` of `ds_pull_comp` then `ap ds_cof (ucomp_sieve_pull …)`;
`(T, K_T)` comes from `ucomp_decode_subst` once `nattrans_comp
(restr_cast pφ) (rmor (y h) (ds_cof S))` is shown to be `ucomp_restr`
(pointwise by `restr_cast_point` and `path_sigma_hprop`); `(A, K)` from
`cap_end_decode_subst`; the maps from `ucomp_map_subst_at` at the points
`cof_point`; the structures from `glue_ucomp_equivstr_subst_el`/`_path`.
`ucomp_cap` along `h` then follows by `path_pfam`, `code_pfam`'s values
and `cube_lift_wk`.
**(d5f3d2) landed** as `TypeTheory/UnivCodeSubst` (`ucomp_cof_subst`,
`restr_cast_ucomp`, `ucomp_ty_cast_subst`, `ucomp_map_cast_subst`,
`ucomp_code_subst`, `ucomp_cap_subst`), as planned above; each piece
was stated as its own lemma in the hypothesis shape of
`glue_aligned_path`, and the file builds in about 2 s. `fib_code_subst`
takes `U0` and `El0` implicitly. Read a path of codes at a point with
`ap (fun T : NatTrans (y (cube k)) (fib_presheaf U0 El0) => T m g)`: with
`NatTrans _ _`, `T m` is a morphism of `hset_precategory` and is not
applied. For (d5f3e): `ucomp_cap_subst` is `kan_comp_uniform` for the
universe's composite, with `ucomp_cap_tube` and `ucomp_cap_cap` for the
agreements.
**Checked against.** Hofmann and Streicher (1997), p. 2 (text);
Cohen et al., arXiv 1611.02108v1, pp. 16, 20–21 (text) and the
rendered p. 21; Orton and Pitts (2018), pp. 19–28 (text); Licata et
al., arXiv 1801.07664v4, pp. 22:7, 22:11–22:13 (text) and the rendered
p. 22:11. Step 1's handling of the groupoid of small sets is this
hint's suggestion. The statements typechecked at `05b6a89`.

**(d5f3e) landed** as `TypeTheory/UnivKan` (`univ_kan`, `univ_fib_ty`):
`Build_KanStr` from `ucomp_cap`, `ucomp_cap_tube`, `ucomp_cap_cap` and
`ucomp_cap_subst`, each eta-expanded over `KanStr`'s binders (the
uniformity takes `h` last). `univ_fib_ty` pairs it with
`fib_univ_ty` as a type of `fib_cwf U El`. For (d5f3f): see below.
**Checked against.** Cohen et al., arXiv 1611.02108v1, p. 21 (text),
after Definition 18.

**(d5f3f) split** into (d5f3f1)-(d5f3f4) on 2026-10-29. Along `σ`,
`KanCwF.kan_transport_value` reads the transported, substituted
`univ_kan` at a problem over `Δ` as `ucomp_cap` of the pushed problem
over `Γ` at `genel_push σ x`, whose tube and cap are `pfam_push` of
the originals moved back along `fib_univ_ty_subst`. So the whole
comparison is between two problems over different contexts with the
same values, the h-comparisons (d5f3a)-(d5f3d2) without `h`. Step
(d5f3f4) applies `glue_aligned_path` with `pφ := idpath`, so
`restr_cast` is the identity on points.
**(d5f3f1) landed** as `TypeTheory/UnivCompTypeVal`. `ucomp_tm_val`
needs `unfold ucomp_fam, pfam_join, pfam_join_value` before
`destruct (orb_case _ _ _)`: both sides then branch on the same
proof. A local `assert` of the transport lemma failed on universe
instances; the top-level `pfam_transport_value`, with the path given
explicitly, unifies.
For (d5f3f2): follow `UnivCompMapSubst.ucomp_map_subst_at`, with
`upart_decode_val` for the coercion's type in place of the restricted
one; `ucomp_map_tube` and `ucomp_map_cap` give each side's values.
**(d5f3f2) landed** as `TypeTheory/UnivCompMapVal`. The point is
the same on both sides, so only the type's paths are needed: the
`e` of `ucomp_map_subst_at` is still `path_ishprop hf _` followed by
`ucomp_ty_tube`, since `ucomp_map_tube` takes its input at the
restricted point. `ucomp_map_val` needs no hypothesis on the caps.
**(d5f3f3) landed** as `TypeTheory/UnivStrLVal`, `UnivStrRVal` and
`UnivEquivStrVal`, each the `...Subst` file without `h`: the lines
`z`, `z'` lie over one context, with `pz : (z m g).1 = (z' m g).1`,
the orientation of `glue_aligned_path`'s `pz`. A sieve variable
named `S` shadows the successor in `cube (S j)`; the files use `ψ`.
For (d5f3f4): `ucomp_equivstr_val_el` and `_path` give `pel` and
`ppath`; `ucomp_map_val` gives `pw` once the two points of the
restricted context are identified (`z.1 = z'.1`, the rest is a
proposition), since it takes one point for both maps.
**Checked against.** Cohen et al., arXiv 1611.02108v1, p. 21 (text).
The (d5f3f2)-(d5f3f4) plan is this hint's suggestion.
**(d5f3f4) landed** as `TypeTheory/UnivKanSubst` (`ucomp_code_val`,
`univ_kan_subst`, `univ_fib_ty_subst`), as planned above. For `pw`,
both points are moved to `cof_point _ z.1 (cof_holds _ z)` by
`path_sigma_hprop` and `UnivCodeSubst.elv_fam_path`; `pT` is
`ty_subst_id` followed by `ucomp_decode_val`, since `restr_cast idpath`
is the identity. In `univ_kan_subst`, after `kan_transport_value` and
`transport_El_code` with `l := idpath`, both sides are `ucomp_code`
read along the weakening and `ap` of `ucomp_code_val` closes the goal
by conversion. Pass the path to `transport_El_code` explicitly: left
implicit, `B1` is inferred wrong. `univ_push_val` and
`cap_end_decode_val` take no `cofc`, `El_cofc`.

**(e) split** into (e1)-(e6) on 2026-10-29, following Orton and Pitts,
arXiv 1712.04864v4, Theorems 7.3 (p. 24) and 7.4 (p. 25), in place of
the `ua_line` statement above. That statement is (e5); the fibrant
type `P` over `Γ × I` comes first (e4), since `glue_kan_aligned` works
over any context. The joins `CpshMapJoin` and `EquivStrJoin` are over
representables `y c` only, so (e2) and (e3) go by cases on
`IntervalCof.int_side`, which a natural line keeps (`int_side_line`).
**(e1) landed** as `TypeTheory/IntervalCof`. In `ctx_end_restr`,
`snapply Build_NatTrans` with `(El_cofc b)^-1` inside leaves the
`IsEquiv` instance as a goal: close it with `1: exact _`.
For (e2): `C` at `(c; z)` is `A` at `(c; fst z.1.1)` when `int_side z`
is `false` and `B` there otherwise; the Kan structure at a line `x`
cases on `int_side (x _ (cat_id _))`, rewriting the tube and cap with
`int_side_line`. The ends are `ty_subst` along `ctx_end_restr`.
The (e1)-(e6) plan is this hint's suggestion.
**(e2) landed** as `TypeTheory/KanCase` (the type by cases on any side
`s : Δ → Bool` kept by restriction, `case_ty`, `kan_case`),
`KanCaseSubst` (along a map onto one side) and `IntervalSides`
(`sides_ty`, `sides_kan`, the ends `sides_ty_end`, `sides_kan_end`).
`case_ty`'s map moves along `side_hom`; tubes and caps go to a side
with `pfam_to_side` and back with `pfam_of_side`; `case_comp_value`
reads the composite with any proof that the line is on a side. Pass
`side` explicitly to `kan_case_subst` and `case_ty_subst`: left to
unification it becomes the constant function. In `destruct (path_ishprop
p q)` put the path to replace second (`path_ishprop idpath p13`).
**(e3) landed** as `TypeTheory/CaseMap` (`case_map`, the map out of
`case_ty` from one `CpshMap` per side), `CaseEquivStr`
(`case_equivstr`, built as `kan_case` is) and `IntervalSidesMap`
(`sides_map`, `sides_equivstr`). `IntervalSides` now pulls `A` and `B`
back through `Γ × I` and restricts them (`sub incl (sub pr1 X)`), so
the side `1` is `sides_map`'s target `B[pr1]` restricted, with no path
of substitutions. `sides_map` is stated as a `CpshMap`: `EquivStr`
does not see through `PshPartialMap` (`sides_map_partial` is the cast).
`eqv_el`, `eqv_path` and their laws take `n` implicitly.
For (e4): `P` is `glue_ty sides_map` over `Γ × I` with the Kan
structure `GlueAligned.glue_kan_aligned sides_map (kan_subst pr1 B β)
sides_equivstr sides_kan`; `glue_kan_aligned_restrict` gives `(C, γ)`
on `(Γ × I)|Φ`, and `IntervalCof.ctx_end_restr_incl` with
`IntervalSides.sides_ty_end` and `sides_kan_end` gives the ends.
**(e4) landed** as `TypeTheory/IntervalGlue` (`line_ty`, `line_kan`,
`line_ty_end`, `line_kan_end`). The ends are stated along
`IntervalCof.ctx_end`; the proof goes through morphisms of `elements
Ty` (`@hom (elements Ty) _ (_; X) (Δ; Y)`, `Hom` is the class): the
inclusion with `glue_restrict` and `ctx_end_restr` with
`sides_ty_end`, composed by `KanCwF.kan_psh_comp`, then moved to
`ctx_end` along `ctx_end_restr_incl` by `destruct` in a lemma over
any path of substitutions. `glue_kan_aligned`, `glue_restrict` and
`glue_kan_aligned_restrict` take `U`, `El`, ... implicitly: the file
fixes them with `@` notations. `ctx_int` and `ctx_end` take only `Γ`;
`end_kan` takes no `cofc`. `line_ty` at an end computes to `A` or `B`
(`line_ty_ob_end` is `idpath`).
For (e5): `L := FibCode.fib_code line_ty line_kan`, over small codes
`U0`, `El0`; each end is `FibCodeSubst.fib_code_subst (ctx_end Γ e)`
reversed, then `ap (fun X => fib_code X.1 X.2)` of `path_sigma` from
`line_ty_end e` and `line_kan_end e`.
**(e5) landed** as `TypeTheory/UaLine` (`ua_line`, `ua_line_end`,
`ua_line_ends`) over one universe `U`, `El` with the Glue type formers,
not a separate `U0`: `P`'s code needs `P` small. `line_ty_end` and
`line_kan_end` take the ten universe arguments explicitly, then `A B w`
(and `α β w E`); `path_sigma'` pairs them. The file takes about two minutes to build
(`ua_line` alone 93 s, measured 2026-10-30), since `A B w` are a
section `Context`; see the backlog.
**(e6) split** on 2026-10-30 into (e6a), `coerce`, and (e6b), the path
`w ~ coerce`. Orton and Pitts, Theorem 7.4 (p. 25), compute `coerce`
through the Glue composite; (e6b) avoids that computation: `H := unglue
∘ coe^{0→i}` is a natural map `A[pr1] → B[pr1]` over `Γ × I`, where
`coe^{0→i}` is `CoeMap.coe_map` along the line `(γ, i) ↦ (γ wk, z)`
from `Γ × I` to `Γ × I` (`int_line` after `pr1`), from the constant
end `0` to the end `i`. At `(γ, 0)` the coercion is the identity
(`coe_map_same`) and `unglue` on the side `0` is `w`; at `(γ, 1)` the
coercion is `coerce`'s (`elv_coerce`, same line, same ends) and
`unglue` on the side `1` is the identity. State its ends pointwise,
`H.1 (c; ctx_end Γ e c γ) a = ...`, where `sub pr1 A` at `ctx_end`
is `A` by conversion. The (e6a)-(e6b) plan is this hint's suggestion.
**(e6a) landed** as `TypeTheory/UaCoerce` (`int_line`, `int_line_end`,
`int_coe`, `coerce`, `elv_coerce`). Every declaration binds `Γ`, `A`,
`B`, `w` itself: with them a section `Context`, `Check (line_ty A B
w)` took 75 s, as a binder 0.03 s (pitfalls, "Universes"); the file
builds in about a second. `elv_cpshmap_transport` needs `X`, `X'` and
`D` named when its points are not yet determined.
**(e6b) landed** as `TypeTheory/UaCoercePath` (`int_end`, `int_line_pr1`,
`coe_from0`, `ua_htpy`, `ua_htpy_start`, `ua_htpy_end`), as planned
above. `unglue` of `sides_map_partial` at `ctx_end Γ e` is `w` or the
identity by `idpath`, and `de_at (int_end Γ) n (ctx_end Γ e _ γ)` is
`inr e` by `idpath`, so `ua_htpy_end` closes by `reflexivity` after the
two `elv_cpshmap_transport` steps. In `ua_htpy_start`, `ap elv` picks the
wrong `elv` for an element whose type is a `pose`d β-redex: write `ap
(@elv U El _)`, and pass `kan_coe_fill_end` its line and start `s`
exactly as the goal has them (`de_at (de_const _ false) n _`), not
`inr false`. For (f), `ua_htpy` is the path `w ∼ coerce` as a map over
`Γ × I`; a path in a path type of the model needs `TypeTheory/KanPath`.

**(f) split** on 2026-10-30 into (f1), Orton and Pitts's Theorem 7.4
as a term of the model's path type; (f2), Cohen et al.'s Theorem 9
(p. 16), an `EquivStr` on `unglue_map`; and (f3), Corollary 10
(p. 16), contractibility of `(X : U) × Equiv X A`, to be split before
work: it needs `Equiv` as a type of the model, not only the external
`EquivStr`, and their Lemma 5 (contractible from extensions).

**(f1) landed** as `TypeTheory/UaPath` (`map_tm`, `int_line_el`,
`htpy_line`, `htpy_path`, `ua_path`, `ua_path_line`). The path is
pointwise, over `Γ.A` from `map_tm w` to `map_tm coerce`; the paper's
path in the function type needs a function type and funext in the
model, which nothing yet asks for. `htpy_path` takes any natural map
over `Γ × I` with its two ends; its naturality is `path_path_fib`
after `ap (El_path_code ...)^-1`, `eisretr`, `htpy_line_mor` and
`psh_q`'s naturality. In that file `pr1` is a local notation, so write
`ap (fun P => P.1)`, not `ap pr1`. `ua_htpy_start` at `cube n` applies
to any `e : elements Γ` as `(rkl_ob e.1) e.2`, by eta for `RKlOb`.
For (f2): Theorem 9's `b̃` is weak glueing (`GlueWeak`) of `cof_lift`
(c3a) and a composite in `A`, the pieces (c3b)'s `icom` already
assembles; read `GlueIcom` before writing new composites.

**(f2) split** on 2026-10-30. Cohen et al.'s proof of Theorem 9
composes in `A` along `[φ ↦ β, ψ ↦ α]` with `α` the given path, not a
constant one, so `GlueEquivSieve`, `GlueEquivFam`, `GlueEquivLaws` and
`GlueWeakBase` (built for weak glueing, where the path on `ψ` is
constant at `unglue g`) are redone for a general `ω`: (f2a) the
structure's outputs, (f2b) the family and tube, (f2c) the composite,
`b̃` and `α̃`, (f2d) uniformity and the `EquivStr`.

**(f2a) landed** as `TypeTheory/UnglueEquivSieve`. `tube_lift ω f p`
is `pfam_lift` of `ω` (over `x ∘ wk`) along `f↑` with `cof_lift_wk`,
moved by `pfam_repoint` along `lift_wk_path` (`f↑ ∘ wk = wk ∘ f`) and
re-sieved by `pfam_mono`; `elv_tube_lift` reads its values as `ω`'s, so
`ue_fibre` and `tube_lift_shift` are `elv` chains with `elv_pfam` (give
`ω` its `PFam` type, `ω : PFam A (wk x) (ds_pull ψ (cube_wk n))`, or
`elv_pfam` does not unify). The shifts are `GlueEquivSieve`'s with
`tube_lift_shift` as the last bullet. For (f2b), copy `GlueEquivFam`
and `GlueEquivLaws` with `ue_el`, `ue_path` for `ge_el`, `ge_path`;
`ge_tube_g` becomes "equal to `ω` on `ψ`", from `ue_path_ω` and
`elv_tube_lift`.

**(f2b) landed** as `TypeTheory/UnglueEquivFam` (`ue_t`, `ue_tube`)
and `TypeTheory/UnglueEquivLaws` (`ue_t_g`, `ue_tube_ω`,
`ue_fibre_path`, `ue_inputs_elv`, `ue_t_uniform`, `ue_tube_uniform`),
`GlueEquivFam`'s and `GlueEquivLaws`'s proofs with `ue_el`, `ue_path`
and `tube_lift` in place of `ge_el`, `ge_path` and `ge_path0`;
`line_at_name` and `elv_glue_fibre_inv` are reused from `GlueEquivFam`.
`ue_tube_ω` is `PAgree ω ue_tube`: `ue_path_ω`'s `eqv_path_agree`,
`elv_tube_lift`, then `elv_pfam ω` along
`KanAdjustFill.line_at_name_lift` (`line_at_name f1 ∘ (f1 ∘ wk)↑ = f1`).
Uniformity takes `hω`, `ω'` against `ω` at `f1 ∘ h↑` in `elv`
form, since `wk (x h)` at `f1` is not `wk x` at `f1 ∘ h↑` by
conversion; the tube bullet of `ue_inputs_elv` is two `elv_tube_lift`,
`hω`, and `elv_pfam ω` along `(f ∘ h)↑ = f↑ ∘ h↑` (`cube_lift_comp`).
For (f2c), the composite in `A` takes `ue_tube` on `φ` and `ω` on `ψ`,
which agree where both hold by `ue_tube_ω`; `GlueIcom` and `GlueWeak`
are the pattern for a constant `ω`, with `ge_tube_g` there in place of
`ue_tube_ω`.

**(f2c) landed** as `TypeTheory/UnglueEquivFill` (`uf_tube`,
`uf_fill`, `uf_path`, `uf_base`, `uf_path_base`, `uf_path_end`,
`uf_path_β`, `uf_path_ω`, `uf_base_t`, `uf_base_g`) and
`TypeTheory/UnglueEquivGlue` (`ug_eq`, `ug_glue`, `ug_unglue`,
`ug_glue_t`, `ug_glue_g`, `ug_fibre_path`). `ã` is not a separate
`kan_comp`: it is `cap_read` of `kan_fill`'s value at `z = 0`, so
`uf_path_base` (`α̃` at `z = 0` is `ã`) is `elv_transport` and
`elv_pfam` along `KanCoe.cap_face_factor`, with no comparison of the
composite and the fill. The cap is `GlueWeakBase.wg_cap b`, and
`uf_agree` is `pagree_join` of the two fibre paths' `snd`.
`UnglueEquivGlue` is `GlueWeak` with `uf_base` for `wg_base` and
`ue_t_g` for `gt`. For (f2d), the `EquivStr` record's fields are
`ug_glue`, `uf_path`, `ug_glue_g`, `uf_path_ω`, `ug_fibre_path` and two
uniformity laws: `uf_path`'s from `KanFillValue.kan_fill_restrict_elv`
(the line `wk (x h)` is not `(wk x)` along `cube_lift h` by
conversion), with the tube's values by `pfam_join_elv` and
`ue_tube_uniform`, as in `GlueWeakBase.wg_base_uniform`; `uf_base`'s
from that by `cap_read_uniform`; `ug_glue`'s as
`GlueWeak.weak_glue_uniform` with `ue_t_uniform`.

**(f2d) landed** as `TypeTheory/UnglueEquivUniform` (`uf_fill_uniform`,
`uf_path_uniform`, `uf_base_uniform`, `ug_glue_uniform`) and
`TypeTheory/UnglueEquiv` (`unglue_eqv : EquivStr (ungl w)` from `w`,
`K : KanStr A` and `E`), so (f2), Theorem 9, is present. Give
`kan_fill_restrict_elv` `x`, `x'`, `r`, `r'` by name (`(x := wk x)
(x' := wk (genel_restrict h x))`), or `x'` is taken from `px`'s type and
does not match; unfold `uf_fill` first. `unglue_eqv` takes `w`, `K`,
`E` as binders: under a section `Context` its statement alone took 78
seconds (pitfalls, "Universes"). (f3), Corollary 10, is next and is to
be split before work.

**(f3) split** on 2026-10-30 into (f3a) to (f3e). Cohen et al.'s proof
of Corollary 10 (p. 16) uses that `isEquiv X A f.1` is a proposition,
which needs `Equiv` as a type of the model; their footnote 11 (p. 32)
says the proof of Theorem 9 can extend `f.2` instead. Here Corollary 10
is that form, Lemma 5's operation with footnote 3 (p. 12): a partial
`(T, w, E)` on `φ` extends, by Glue, to a total `(G, unglue,
unglue_eqv)` equal to it on `φ` and stable under substitution. (f3a)
is `unglue` on `φ`, (f3b) and (f3c) `unglue_eqv` on `φ`, (f3d) along a
substitution, (f3e) the statement over the universe's codes, with
`UnivCompGlue.ucomp_code_restrict` as the pattern for the code on `φ`.

**(f3a) landed** as `TypeTheory/UnglueRestrict` (`unglue_restr`,
`unglue_restrict`). It needs no Kan structure: `path_sigma_hprop` and
two `path_forall`, `elv_cpshmap_transport` with the element moved back
along `glue_restrict_code`, then `GlueInMor.unglue_at_true` at
`El_cofc _ q` and `elv_cpshmap` along `eissect (El_cofc _) q`. For
(f3b): `eqv_subst (incl Γ φ)` of `unglue_eqv` reads `ug_glue` and
`uf_path` at `incl ∘ x`, where `φ` holds at every point, so the sieve of
`UnglueEquivSieve` is the whole cube; `ug_glue` there is
`glue_in_at_true` of `ue_t` (`ug_glue_t`), `uf_path` the fill's tube
`ue_tube` (`uf_path_β`), and these are `E`'s outputs at lifted inputs,
compared with `E` at `x` by `eqv_el_uniform` and `eqv_path_uniform`.

**(f3b) landed** as `TypeTheory/UnglueEquivExtends`
(`unglue_eqv_extends_el`, `unglue_eqv_extends_path`): at `x0` in `Γ,
φ`, for inputs `b`, `a` (Glue), `ω`, `e` of `eqv_subst (incl Γ φ)
(unglue_eqv w K E)` and `a'` (in `T`), `e'` of `E` with `elv a' = elv
a`, the outputs have equal `elv`. The point where `φ` holds is `El_cofc
_ (x0 m f).2`; then `ug_glue_t` (or `uf_path_β`), `elv_ue_t_val` (or
`elv_transport` of `ue_tube_val`), and `eqv_el_shift` (or
`eqv_path_shift` at `line_at_name f`, closed by `line_at_name_lift`).
Give `eqv_path_shift` its `x'` by name, the `cof_lift` along `f ∘ wk`,
or unification takes it from the line and fails. For (f3c): `E'` :=
`transport EquivStr (UnglueRestrict.unglue_restrict w)
(equivstr_transport (glue_restrict w) idpath (eqv_subst (incl Γ φ)
(unglue_eqv w K E)))`, and `E' = E` by `GlueAlignedPath.path_equivstr`,
reading the transports with `EquivStrTransport.elv_eqv_el_transport`
and `elv_eqv_path_transport`, then this file's lemmas with `pa` from
`elv_pfam_ty`.

**(f3c) landed** as `TypeTheory/UnglueEquivRestrict`
(`unglue_eqv_restrict`), in that plan with no new definition: after
`path_equivstr` and `elv_inj`, `eqv_el_map_path` (its `fst` or `snd`)
takes off the transport along `unglue_restrict`,
`elv_eqv_el_transport` (or `elv_eqv_path_transport`) the one along
`glue_restrict`, and `unglue_eqv_extends_el` (or `_path`) closes it
with `a' := a`, `e' := e` and `pa` from `elv_pfam` and `elv_pfam_ty`.
The file compiles in about a second. (f3d), `unglue_eqv` along a
substitution, is next and is to be split before work.

**(f3d) split** on 2026-10-30 into (f3d1) to (f3d4), the plan of
(f3a) to (f3c) with a general `σ : Δ → Γ` for `incl Γ φ`: (f3d1)
`unglue` along `σ`, (f3d2) `ue_t` and `ue_tube` along `σ`, (f3d3) the
fill and the glued element along `σ`, (f3d4) the equation of
equivalence structures. On `Γ, φ` the sieve where `φ` holds was the
whole cube, so (f3b) reduced `unglue_eqv` to `E`; along a general `σ`
it is not, and every layer of Theorem 9's construction is compared by
values instead, as `UnglueEquivUniform` compares it along a cube map.

**(f3d1) landed** as `TypeTheory/UnglueSubst` (`unglue_subst_map`,
`unglue_subst`): `path_sigma_hprop`, two `path_forall`, then the value
`unglue_subst_map_value` (`elv_cpshmap_transport`) and
`GlueValueSubst.elv_unglue_subst`, with the path given to
`KanPiApp.elv_transport (fun B => cpsh_ob B a)` by name
(`(glue_ty_subst σ w)^`);
left as `_` it does not unify. The file compiles in about a second.
For (f3d2): `GlueWeakSubst.ge_t_subst` and `ge_tube_subst` are the
pattern, with `UnglueEquivFam.elv_ue_t_val` and `ue_tube_val` for
`ge_t_val`; `ue_el` reads `E` at `tube_lift`, so the inputs `pb`,
`pa`, `pω` of `elv_glue_eqv_subst_el` come from those of `ue_fibre`.
For (f3d3): `KanFillSubst.kan_fill_subst` for the fill, and
`weak_glue_subst`'s use of `GlueInMor.glue_ext` for `ug_glue` across
`glue_ty_subst`. For (f3d4): `UnglueEquivRestrict` with
`unglue_subst` for `unglue_restrict`.

**(f3d2) landed** as `TypeTheory/UnglueEquivFamSubst` (`tube_lift_subst`,
`ue_t_subst`, `ue_tube_subst`), in `GlueWeakSubst.ge_t_subst`'s
proof with `tube_lift_subst` (two `elv_tube_lift` around `hω`) for the
tube input. The hypotheses are a section `Context`: `destruct Q`
inside a proof then removes `x'`, so a section lemma that depends on
`x'` (here `tube_lift_subst`) has to be `pose proof`'d before the
`destruct`. The file needs a local `IsHProp (El (cofc b))` instance, as
`GlueWeakSubst` has, and compiles in about two seconds. For (f3d3):
the inputs of `uf_fill` are `uf_tube` (a join of `ue_tube` and `ω`) and
the cap `b`; compare them with `ue_tube_subst` and `hω` as
`UnglueEquivUniform.uf_fill_uniform` does with `ue_tube_uniform`, and
the fills by `KanFillSubst.kan_fill_subst`.

**(f3d3) landed** as `TypeTheory/UnglueEquivFillSubst` (`uf_fill_subst`,
`uf_path_subst`, `uf_base_subst`, `ug_glue_subst`), in the same section
`Context` as (f3d2) with `K` added. The fill: `pose proof` of
`ue_tube_subst`, `destruct Q`, then `KanFillSubst.kan_fill_subst`
followed by `KanFillValue.kan_fill_elv` with the line path `fun _ _ =>
idpath`; the sieve goal is `path_dsieve` and `reflexivity`, the cap goal
`hb`, and the tube goal `KanCapRead.pfam_join_elv_ty` (two code
presheaves), its parts given with type ascriptions as in
`UnglueEquivUniform.uf_fill_uniform`. The base: `elv_transport` on both
sides, then `uf_fill_subst`; no `destruct Q` is needed. The glued
element: `weak_glue_subst`'s proof with `ug_glue_t` for
`weak_glue_t`, and `GlueValueSubst.elv_pfam_mor` and
`elv_cpsh_mor_transport` take no explicit `U El` outside that file. The
file compiles in about two seconds. For (f3d4):
`UnglueEquivRestrict.unglue_eqv_restrict`'s plan, with
`UnglueSubst.unglue_subst` for `unglue_restrict`, and this file's
`ug_glue_subst` and `uf_path_subst` for (f3b)'s `unglue_eqv_extends_el`
and `_path`.

**(f3d4) landed** as `TypeTheory/UnglueEquivSubst` (`unglue_eqv_subst`),
in `UnglueEquivRestrict.unglue_eqv_restrict`'s proof with no new
definition: `path_equivstr`, `eqv_el_map_path` along
`UnglueSubst.unglue_subst`, `elv_eqv_el_transport` (or
`elv_eqv_path_transport`) along `glue_ty_subst`, then `cbn [eqv_el
eqv_subst unglue_eqv pfam_pull pr1]` and `UnglueEquivFillSubst`'s
`ug_glue_subst` (or `uf_path_subst`) with `Q := idpath`. The three
input goals, after `cbn [pfam_push pr1]`, are `ap elv (ap (b.1 m0 f0)
(path_ishprop p p'))` for the cap and the tube and `elv_pfam` with
`elv_pfam_ty` along `(glue_ty_subst σ w)^`, given by name, for the
partial element. `GlueKanSubst.glue_kan_subst` was not needed. The file
compiles in about two seconds. (f3e), Corollary 10, is next: (f3c)
gives the structure on `φ`, this file its stability along `σ`, and
`UnivCompGlue.ucomp_code_restrict` the pattern for the code on `φ`.

**(f3e) landed** as `TypeTheory/GlueEquivExtension` (`EqvPart`,
`glue_part`, `glue_part_restrict`, `glue_part_subst`, `glue_fib_code`,
`glue_fib_code_restrict`, `glue_fib_code_subst`) with no new proof work:
an element of `(X : U) × Equiv X A` is read by its parts, a Σ of a Kan
type, a map to `A` and an `EquivStr`, and `path_eqv_part` (four
`destruct`s) turns the four landed paths into one path of triples. Give
`path_eqv_part` its parts with `simple refine (path_eqv_part _ _ _ _ _
_)` and one `exact` each: passed inline, `glue_restrict w` is
elaborated before the triples are known and fails to unify. The codes
follow from the triples by `ap` and `FibCodeSubst.fib_code_subst`. The
file compiles in about a second. Section 17 has no absent node left
that this hint plans; Corollary 11 (univalence) would need `Equiv` and
`Path U` as types of the model.

## Glue types and a univalent universe (b2c)

Continues `## Glue types and a univalent universe`, after "(f3e) landed".

**Statements.**

- F1. Cohen et al., arXiv 1611.02108v1, section 6.1, Figure 4, p. 13:
  `Γ ⊢ b : Glue [φ ↦ (T, f)] A` gives `Γ ⊢ b = glue [φ ↦ b] (unglue b) :
  Glue [φ ↦ (T, f)] A`. The rule is part of the syntax; in the model it
  is the remark after Definition 15, p. 20 (paraphrased): every element
  of `Glue(φ, T, A, w)ρ` is a glued element `glue(φρ, t, a)` for
  suitable `t` and `a`.
- F1 in Quince's form, at each element `a` of `Γ`: `u = glue_in w a
  (glue_partial w a u) (unglue w a u) q`, where `glue_partial` is `u`
  restricted to the points where `φ` holds and read in `T`.
- F2. The rule just below Figure 4 (p. 13): `Γ, φ ⊢ b : T`. Here this is
  `glue_partial` of a glued element being its partial part
  (`glue_partial_glue_in`).

**Route.**

1. R1. `glue_partial w a u`: build the Π-term over `psh_pi_data (CofTy φ) T
   a` whose value at `(L; (g; y))` is `cpsh_mor (glue_ty w) (g; idpath)
   u`, carried along `glue_code_at_true` at `El_cofc _ y`, then along
   `eissect (El_cofc _) y`. Naturality comes from
   `GlueFamPartial.glue_mor_at_true`. This is `glue_fam_tm` for the
   family of `u`'s restrictions. Either copy its proof, or apply
   `glue_fam_partial` to `genel_point` of `a.2` and transport along
   `fmor Γ (cat_id _) ρ = ρ`. Copying avoids that transport.
2. R2. `glue_partial_eq`: compare values at each `(L; (g; y))`.
   `unglue_at_true` turns `w` at the `T`-value into `unglue` of the
   restricted element, and `GlueUnglueNat.unglue_mor_at` into the
   restriction of `unglue w a u`.
3. R3. `glue_eta` by `GlueInMor.glue_ext`. The `unglue` sides agree by
   `unglue_glue`. At `g` with `φ` holding at the end, `glue_in_mor` and
   `glue_in_at_true` reduce the right side to `partial_eval` of the
   restricted partial element, which is `u`'s restriction by R1's
   values.
4. R4. `glue_partial_glue_in`: `path_pshtm` on values, then
   `glue_in_mor` and `glue_in_at_true`, as in R3.

**Lemmas in build order** (the code hypotheses
`cofc`… `El_idc` are a section `Context`, and the rest are binders: `{Γ :
Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ} (w :
PshPartialMap φ T A)`, abbreviated `{B}` below).

```coq
Definition glue_partial {B} (a : elements Γ) (u : El (cpsh_ob (glue_ty w) a))
  : El (cpsh_ob (PartTy φ T) a).
Lemma glue_partial_eq {B} (a : elements Γ) (u : El (cpsh_ob (glue_ty w) a))
  : partial_map_at w a (glue_partial w a u) = partial_of_el φ a (unglue w a u).
Theorem glue_eta {B} (a : elements Γ) (u : El (cpsh_ob (glue_ty w) a))
  : u = glue_in w a (glue_partial w a u) (unglue w a u) (glue_partial_eq w a u).
Lemma glue_partial_glue_in {B} (a : elements Γ) (v : El (cpsh_ob (PartTy φ T) a))
  (y : El (cpsh_ob A a)) (q : partial_map_at w a v = partial_of_el φ a y)
  : glue_partial w a (glue_in w a v y q) = v.
```

(L1 `glue_partial`, L2 `glue_partial_eq`, L3 `glue_eta`, L4
`glue_partial_glue_in`.) An optional L5: `glue_in` is an equivalence from
the glued triples `{v & {y & partial_map_at w a v = partial_of_el φ a
y}}`, from L3 and L4 with `unglue_glue`. Its statement typechecked in an
earlier attempt that also put `w` in the section `Context`; that build
was stopped after more than four minutes, and L5 was left out of the
final file, so it counts as not typechecked.

**Already in Quince.**

- `TypeTheory/PresheafGlueFibre.v`: `glue_code_at`, `glue_code_at_true`,
  `glue_in`, `unglue`, `unglue_glue`. `TypeTheory/GlueInMor.v`:
  `glue_in_mor`, `glue_in_at_true`, `unglue_at_true`, `path_glue_in`,
  `glue_ext`. `TypeTheory/GlueFamPartial.v`: `glue_mor_at_true`,
  `glue_fam_tm`, `glue_fam_partial` (the same construction for a family
  along a line). `TypeTheory/GlueUnglueNat.v`: `unglue_mor_at`.
  `TypeTheory/PresheafPartialMap.v`: `partial_eval`, `partial_map_at`,
  `partial_of_el`. `TypeTheory/PresheafGlueAction.v`: `gp_eta` (η for
  glued pairs where `φ` fails).
- `TypeTheory/GlueRestrict.v` (`glue_restrict`) already gives F2 as a
  path of types over `Γ, φ`. L4 is the pointwise companion.
- Missing: `glue_partial` and L2–L4.

**Obstacles.**

- None classical. `φ` is decided at each element by `cof_at`, as in
  `glue_code_at`.
- Pitfalls, "Universes": with `w` (and `Γ φ T A`) in a section `Context`
  a scratch file compiled for over four minutes and was stopped. As
  binders it compiled in about twelve seconds. Keep only the code
  hypotheses in the `Context`, as `GlueEquivExtension` does.
- Pitfalls, tactics-cubes.md, "Codes and `El`": never unfold the Π-code
  `(El_pshpic _ _)^-1` of an inline term. Define the Π-term
  (`glue_partial_tm`) alone, as `glue_fam_tm` is.

**Split.** One sub-node, (b2cx1), L1–L4, two files at most. Locators:
Figure 4, p. 13; Definition 15, p. 20.

**Faults in the source.** None.

**Checked against.** Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1,
p. 13 (rendered pages), p. 20 (page text). Printed pages equal the PDF's
except Bezem, Coquand and Huber's (PDF + 106) and Angiuli et al.'s (PDF +
423). The Quince declarations named were found by `git grep` at `a2c0a23c`;
the statements typecheck at `f34319d0`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

## Glue types and a univalent universe (d6)

Continues `## Glue types and a univalent universe`.

**Statements.**

- F1. Cohen et al., arXiv 1611.02108v1, section 8.3, p. 21: with two
  Grothendieck universes, tiny and small, where every tiny set is small
  and the set of tiny sets is small, define `FTy₀`, `FTy₁` and `Uᵢ(I) =
  FTyᵢ(y I)`. Then `U₀ ⊆ U₁`, hence `Ter(X; U₀) ⊆ Ter(X; U₁)`, and
  `⌜U₀⌝ ∈ Ter(X; U₁)` interprets `U`. Coding and decoding are the same
  operations for both universes.
- Departure: Quince has codes, not Grothendieck universes. The tiny
  universe is `(U0, El0)`, the small one `(U1, El1)`, with `l01 : U0 → U1`
  and `e01 : El1 (l01 a) <~> El0 a`, in the shape of `hs_univ`'s `l0`,
  `e_l0` (row (a2)). "The set of tiny sets is small" is the code `uf c :
  U1` with `e_uf : El1 (uf c) <~> fib_ob U0 El0 c`, as `UnivKan` takes
  it. "`⊆`" becomes a natural map, injective when `l01` is.
- F1a. `fib_cumul : fib_presheaf U0 El0 → fib_presheaf U1 El1`, natural,
  sending `(A, K)` to `(codepsh_lift A, kan_lift K)`.
- F1b. Decoding commutes with it: `El₁ ∘ fib_cumul = codepsh_lift El₀`.
- F2. The code of `U₀` in `U₁`: `fib_code` at level 1 of the universe type
  `fib_univ_ty U0 El0 U1 El1 uf e_uf Γ` with `univ_kan`. Its decoding is
  that type (`fib_code_el`).

**Route.**

1. R1. `kan_lift`: a Kan structure on `A` gives one on `codepsh_lift A`.
   Map tubes and caps back along `e01` pointwise (naturality is
   `codepsh_lift`'s action), compose in `K`, and map forward with
   `(e01 _)^-1`. The laws follow from `K`'s through `eissect` and
   `eisretr`.
2. R2. `kan_lift_subst`: along `σ`, by `path_kanstr` and values, with
   `codepsh_lift_sub` (which is `codepsh_lift_pre` at
   `elements_on_nattrans σ` and typechecks by that definition).
3. R3. `fib_cumul` at `c` sends `(A; K)` to `(codepsh_lift A; kan_lift
   K)`. Naturality is `codepsh_lift_pre` along `hs_mor`'s
   `elements_on_nattrans (yoneda_mor f)` together with R2.
4. R4. Injectivity: `codepsh_lift` is injective when `l01` is (codes by
   `inj`, actions through `e01`). Then `kan_lift` is injective
   (`path_kanstr`, values through `e01`).
5. R5. `fib_cumul_el`: `path_codepsh` with `idpath` on codes. The actions
   agree since both read `X.1` at the identity.
6. R6. F2 is a definition by instantiation (`univ_code`, `univ_code_el`
   below). Both typecheck with their bodies, not admitted.

**Lemmas in build order** (each declaration takes
`U0 El0 U1 El1 l01 e01` as binders; abbreviated `{H01}` below; `Psh` is
the presheaf notation).

```coq
Definition kan_lift `{Funext} {H01}
  {Θ : Psh} {A : CodePsh U0 El0 (elements Θ)} (K : KanStr A)
  : KanStr (codepsh_lift U0 El0 U1 El1 l01 e01 A).
Definition codepsh_lift_sub `{Funext} {H01}
  {Γ Δ : Psh} (σ : NatTrans Δ Γ) (A : CodePsh U0 El0 (elements Γ))
  : codepsh_lift U0 El0 U1 El1 l01 e01 (psh_ty_mor U0 El0 cart_cube σ A)
    = psh_ty_mor U1 El1 cart_cube σ (codepsh_lift U0 El0 U1 El1 l01 e01 A)
  := codepsh_lift_pre U0 El0 U1 El1 l01 e01 _ A.
Lemma kan_lift_subst `{Funext} {H01}
  {Γ Δ : Psh} (σ : NatTrans Δ Γ) {A : CodePsh U0 El0 (elements Γ)} (K : KanStr A)
  : transport KanStr (codepsh_lift_sub U0 El0 U1 El1 l01 e01 σ A)
      (kan_lift U0 El0 U1 El1 l01 e01 (kan_subst σ A K))
    = kan_subst σ _ (kan_lift U0 El0 U1 El1 l01 e01 K).
Definition fib_cumul `{Funext} {H01}
  : NatTrans (fib_presheaf U0 El0) (fib_presheaf U1 El1).
Theorem isinj_fib_cumul `{Funext} {H01}
  (inj : forall a b : U0, l01 a = l01 b -> a = b) (c : cart_cube)
  (X Y : fib_ob U0 El0 c)
  (p : fib_cumul U0 El0 U1 El1 l01 e01 c X = fib_cumul U0 El0 U1 El1 l01 e01 c Y)
  : X = Y.
Lemma fib_cumul_el `{Funext} {H01}
  : psh_ty_mor U1 El1 cart_cube (fib_cumul U0 El0 U1 El1 l01 e01) (fib_el U1 El1)
    = codepsh_lift U0 El0 U1 El1 l01 e01 (fib_el U0 El0).
```

(L1 `kan_lift`, L2 `codepsh_lift_sub`, L3 `kan_lift_subst`, L4
`fib_cumul`, L5 `isinj_fib_cumul`, L6 `fib_cumul_el`.) In the scratch
file `{H01}` is written out as `(U0 : HSet) (El0 : U0 -> HSet) (U1 :
HSet) (El1 : U1 -> HSet) (l01 : U0 -> U1) (e01 : forall a : U0, El1 (l01
a) <~> El0 a)`.

L7–L8, the code of `U₀` (bodies typechecked; the hypotheses `cofc`…
`El_idc` at level 0 are `UnivKan.univ_kan`'s, abbreviated `{codes0}`):

```coq
Definition univ_code `{Funext} (U0 : HSet) (El0 : U0 -> HSet) {codes0}
  (U1 : HSet) (El1 : U1 -> HSet) (uf : cart_cube -> U1)
  (e_uf : forall c : cart_cube, El1 (uf c) <~> fib_ob U0 El0 c) (Γ : Psh)
  : NatTrans Γ (fib_presheaf U1 El1)
  := fib_code U1 El1 (fib_univ_ty U0 El0 U1 El1 uf e_uf Γ)
       (univ_kan U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc U1 El1 uf e_uf Γ).
Definition univ_code_el `{Funext} (U0 : HSet) (El0 : U0 -> HSet) {codes0}
  (U1 : HSet) (El1 : U1 -> HSet) (uf : cart_cube -> U1)
  (e_uf : forall c : cart_cube, El1 (uf c) <~> fib_ob U0 El0 c) (Γ : Psh)
  : psh_ty_mor U1 El1 cart_cube
      (univ_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc U1 El1 uf e_uf Γ)
      (fib_el U1 El1)
    = fib_univ_ty U0 El0 U1 El1 uf e_uf Γ
  := fib_code_el U1 El1 _ _.
```

**Already in Quince.**

- `TypeTheory/PresheafUniverseStr.v`: `codepsh_lift`, `codepsh_lift_pre`.
- `TypeTheory/FibUniverse.v`: `fib_ob`, `fib_mor`, `fib_presheaf`,
  `fib_el`, `fib_univ_ty`. `TypeTheory/FibCode.v`: `fib_code`,
  `fib_code_el`. `TypeTheory/UnivKan.v`: `univ_kan`, `univ_fib_ty`.
  `TypeTheory/KanSubst.v`: `kan_subst`. `TypeTheory/KanStructure.v`:
  `path_kanstr`.
- Missing: L1 and L3–L6. L2, L7 and L8 are definitions over present
  declarations.

**Obstacles.**

- No classical step and no univalence. The cost of codes is the extra
  hypotheses `l01`, `e01`, `uf`, `e_uf`, the analogues of (a2)'s `l0`,
  `e_l0` and `UnivKan`'s `uf`, `e_uf`.
- `univ_kan` needs the level-0 Glue codes (`cofc`, `pshpic`, `sigc`,
  `idc` in `U0`). The universe at level 1 needs the same in `U1`, and
  they should agree with level 0 along `l01` if later rows compare Glue
  types across levels. F1 and F2 do not need that agreement.
- Pitfalls, "Universes": `UnivKan` puts its hypotheses as binders of each
  declaration. Do the same.

**Split.** (d6x1) L1–L3, `kan_lift` and its substitution law; (d6x2)
L4–L8. Locators: Cohen et al., section 8.3, p. 21, and Definition 18,
p. 21.

**Faults in the source.** None.

**Checked against.** Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1,
p. 21 (rendered pages). Printed pages equal the PDF's except Bezem, Coquand
and Huber's (PDF + 106) and Angiuli et al.'s (PDF + 423). The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Glue types and a univalent universe (f3f)

Continues `## Glue types and a univalent universe`, after "(f3e)
landed".

**Statements.**

- F1. Cohen et al., arXiv 1611.02108v1, Corollary 10, p. 16: for any type
  `A : U`, the type `C = (X : U) × Equiv X A` is contractible. Its proof
  (p. 16) uses Lemma 5 (p. 12): if every partial element `Γ, φ ⊢ u : A`
  has an extension `contr [φ ↦ u] : A[φ ↦ u]`, then `A` has an element
  of `isContr A`. The centre is `contr []`, and the path to `y` is the
  extension of `[(i = 0) ↦ x, (i = 1) ↦ y]`.
- Quince's form (external, statable now). `EqvPart A`, the elements of
  `C` read by their parts (row (f3e)), has a centre `(A, K, id,
  id_equivstr)`. Every `P : EqvPart A` has a line over `Γ × I`, an
  `EqvPart` of `A` pulled back, from `P` at the end `0` to the centre at
  `1`. A path in the model is a line over `Γ × I` with fixed ends (Orton
  and Pitts, Definition 7.1, p. 23, uses the same reading for types).
  Departures: the centre is `(A, id)`, not Lemma 5's `contr []`, which
  avoids gluing along the empty cofibration. The line runs from `P` to
  the centre, the orientation of (e4)'s `line_ty`.
- F2 (blocked, not typechecked): `C` as a type of the model and a term of
  `isContr C`. This needs `Equiv` inside the model, which is row (c1b)
  (absent), and Σ, Π and path types of fibrant types assembled into
  `isContr`.

**Route.**

1. R1. The centre is `eqv_center A K` (definition below).
2. R2. The line `eqv_line K P` is (f3e)'s `glue_part` over `ctx_int Γ`
   for the cofibration `int_cof Γ`, with partial data from (e2)–(e3):
   `sides_ty P.1.1 A`, `sides_kan`, `sides_map_partial`,
   `sides_equivstr`. This is (e4)'s `line_ty` with its side `0` the
   type `P.1.1`, its side `1` (and total type) `A` and its map `P.2.1`,
   now carrying the map and equivalence structure as well.
3. R3. Ends: `ctx_end Γ e` factors as `ctx_end_restr` then `incl`
   (`ctx_end_restr_incl`). `glue_part_restrict` turns the line on
   `(Γ × I)|Φ` into the sides data. Then the sides at the end `e` are the
   side `e`: `sides_ty_end` and `IntervalGlue.line_kan_end`'s argument for
   the type and Kan structure. For the map and equivalence structure, use
   `case_map`'s and `case_equivstr`'s values at an end (`case_map_to_side`
   and `CaseEquivStr.case_eqv_value`), read through `elv` as in (f3c).
   Assemble with `path_eqv_part`, giving its parts with `simple refine`
   (see (f3e) landed).
4. R4. `sub_end_pr1` is `path_codepsh` with `idpath`, the pattern of
   `IntervalSides.sub_end_proj`.
5. R5 (uniformity, for (f3fx2)): along `σ : Δ → Γ` and `σ × I :=
   presheaf_pair (nattrans_comp (presheaf_pr1 ..) σ) (presheaf_pr2 ..)`, the
   line of `eqv_part_subst σ P` is the line of `P` restricted. This uses
   `glue_part_subst` and substitution laws for `sides_*` along `σ × I`
   (`KanCaseSubst` covers the Kan part; the map and equivalence parts are
   new).

**Lemmas in build order** (code hypotheses in a
section `Context`; `I := cube_interval`, `sub := psh_ty_mor U El
cart_cube`, `pr1 Γ := presheaf_pr1 cart_cube Γ I`).

```coq
Definition eqv_center {Γ : Psh} (A : CodePsh U El (elements Γ)) (K : KanStr A)
  : EqvPart U El A
  := ((A; K); (cpshmap_id A; id_equivstr K)).

Definition eqv_line {Γ : Psh} {A : CodePsh U El (elements Γ)} (K : KanStr A)
  (P : EqvPart U El A) : EqvPart U El (sub (pr1 Γ) A)
  := glue_part U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
       (sides_map_partial U El cofc El_cofc P.1.1 A P.2.1)
       (kan_subst (pr1 Γ) A K)
       (sides_equivstr U El cofc El_cofc P.1.1 A K P.2.1 P.2.2)
       (sides_kan U El cofc El_cofc P.1.1 A P.1.2 K).

Lemma sub_end_pr1 {Γ : Psh} (e : Bool) (X : CodePsh U El (elements Γ))
  : sub (ctx_end Γ e) (sub (pr1 Γ) X) = X.

Theorem eqv_line_end0 {Γ : Psh} {A : CodePsh U El (elements Γ)} (K : KanStr A)
  (P : EqvPart U El A)
  : transport (EqvPart U El) (sub_end_pr1 false A)
      (eqv_part_subst U El (ctx_end Γ false) (eqv_line K P))
    = P.

Theorem eqv_line_end1 {Γ : Psh} {A : CodePsh U El (elements Γ)} (K : KanStr A)
  (P : EqvPart U El A)
  : transport (EqvPart U El) (sub_end_pr1 true A)
      (eqv_part_subst U El (ctx_end Γ true) (eqv_line K P))
    = eqv_center A K.
```

(L1 `eqv_center`, L2 `eqv_line`, both bodies typechecked; L3
`sub_end_pr1`; L4 `eqv_line_end0`; L5 `eqv_line_end1`.) L6
`eqv_line_subst` (R5) is not typechecked: its statement needs `σ × I` and
the transports of `sub_end`-type paths along it, which were not written
out.

**Already in Quince.**

- `TypeTheory/GlueEquivExtension.v`: `EqvPart`, `eqv_part_subst`,
  `path_eqv_part`, `glue_part`, `glue_part_restrict`, `glue_part_subst`,
  `glue_fib_code_restrict`.
- `TypeTheory/IntervalCof.v`: `ctx_int`, `int_cof`, `ctx_end`,
  `ctx_end_restr`, `ctx_end_restr_incl`. `IntervalSides.v`: `sides_ty`,
  `sides_kan`, `sub_end_proj`, `sides_ty_end`, `sides_kan_end`.
  `IntervalSidesMap.v`: `sides_map`, `sides_map_partial`,
  `sides_equivstr`. `IntervalGlue.v`: `line_ty`, `line_kan`,
  `line_ty_end`, `line_kan_end`. `CaseMap.v`: `case_map`,
  `case_map_to_side`. `CaseEquivStr.v`: `case_equivstr`,
  `case_eqv_value`.
- `TypeTheory/IdEquivStr.v`: `cpshmap_id`, `id_equivstr`.
  `Categories/Presheaf.v`: `presheaf_pr1`, `presheaf_pair`.
- Missing: L1–L6. Also the end lemmas for `sides_map` and
  `sides_equivstr` (only `sides_ty_end` and `sides_kan_end` exist).

**Obstacles.**

- The source's `isContr C` is internal. Quince's `EquivStr` is
  Definition 16's external structure, and its link to an internal
  `isEquiv` is (c1b), absent. State the external form and record F2 as
  blocked. Cohen et al.'s footnote 11 (p. 32) is why no proposition
  argument is needed: (f3e) already extends `f.2` itself.
- No classical step.
- Pitfalls: "Universes" (binders, as `GlueEquivExtension` has them).
  Pitfalls, tactics-cubes.md, "Implicit arguments of `elv`, `pfam` and
  agreements", for the end lemmas of the map and the structure.

**Split.**

- (f3fx1) L1–L5 and the two missing end lemmas for `sides_map`,
  `sides_equivstr`. Locators: Cor. 10, p. 16; Lemma 5, p. 12; Orton and
  Pitts, Def. 7.1, p. 23, and proof of Thm. 7.3, p. 24.
- (f3fx2) L6, uniformity along `σ`. Locator: Lemma 5, p. 12 (the extension
  operation is uniform).
- (f3fx3) F2, `isContr C` internal. Blocked on (c1b) and on an internal
  `Equiv` type.

**Faults in the source.** See (f4): Corollary 11 uses a different
orientation of `Equiv` from Corollary 10's.

**Checked against.** Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1,
p. 16 (rendered pages), p. 12 (page text); Orton and Pitts, LMCS 14(4:23),
p. 23 (page text). Printed pages equal the PDF's except Bezem, Coquand and
Huber's (PDF + 106) and Angiuli et al.'s (PDF + 423). The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Glue types and a univalent universe (f4)

Continues `## Glue types and a univalent universe`. Blocked; statements,
block and split, with little route.

**Statements.**

- F1. Cohen et al., arXiv 1611.02108v1, Corollary 11, p. 16: for any term
  `t : (A B : U) → Path U A B → Equiv A B`, the map `t A B : Path U A B
  → Equiv A B` is an equivalence. Proof: `(X : U) × Path U A X` and `(X :
  U) × Equiv A X` are contractible, then Theorem 4.7.7 of the HoTT book
  (cited as [26]; not stored).
- F2. Appendix B, pp. 32–33, "Univalence from glueing": Lemma 25 (p. 32),
  (1) `eqToPath f` by Glue along `(i = 0) ∨ (i = 1)`, (2) transport
  along it is `f.1`, (3) the round trip on paths. Corollary 26 (p. 32):
  `pathToEq A B` is an equivalence. Proofs 1 and 2 are on p. 33. The row
  cites p. 32 only.

**Missing prerequisites.**

- `Path U A B` and `Equiv A B` as types of the model over the fibrant
  universe, and `Equiv` linked to `EquivStr`: row (c1b), absent.
- (f3f)'s F2, `isContr ((X : U) × Equiv X A)` internal, and the
  contractibility of based path spaces in the model (from `kan_path` and
  filling; not a row).
- The fundamental theorem (HoTT book 4.7.7) inside the model, or the
  equivalence-of-totals argument carried out on the model's terms.
- For F2: Lemma 25 (2) needs function extensionality in the model ((f1b)).
  Lemma 25 (3) uses a connection, `P(i ∨ k)` (p. 32), which the Cartesian
  cubes lack. Proof 2 (p. 33) uses only points (1) and (2), so it is the
  route that fits Quince.

**Statements, not typechecked** (they need the missing types): F1 as
`∀ A B t, IsEquiv_model (t A B)`; F2 as Lemma 25 (1)–(2) over
`fib_univ_ty`. Present pieces: (1) is `UaLine.ua_line` for an
`EquivStr`; (2) pointwise is `UaPath.ua_path`.

**Split.**

- (f4x1) internal `Equiv` and `Path U` types over the fibrant universe,
  after (c1b).
- (f4x2) F1 by contractibility of both total spaces (after (f3fx3)).
- (f4x3) F2 by Proof 2 (Lemma 25 (1), (2); Corollary 26), after (f1b).

**Faults in the source.**

- Corollary 11's proof (p. 16, rendered) uses that `(X : U) × Equiv A X`
  is contractible. Corollary 10, on the same page, proves it for `(X : U)
  × Equiv X A`. The step needs either Corollary 10 for `Equiv A X` (the
  same proof with `A` on the left) or the equivalence `Equiv X A ≃ Equiv
  A X` by inversion. Checked by reading both statements on the rendered
  p. 16. This is a gap, not a false claim.

**Checked against.** Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1,
p. 16 (rendered pages), pp. 32–33 (page text). Printed pages equal the PDF's
except Bezem, Coquand and Huber's (PDF + 106) and Angiuli et al.'s (PDF +
423). The Quince declarations named were found by `git grep` at `a2c0a23c`;
the statements typecheck at `f34319d0`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

## Glue types and a univalent universe (f5)

Continues `## Glue types and a univalent universe`.

**Statements.**

- F1. Angiuli et al., MSCS 31(4) (2021), section 2.12, p. 450: by an
  internal argument of Licata, the full univalence axiom `(A ≃ B) ≃
  Path_U(A, B)` follows from `ua(f)` and a term `uaβ(f) : Path_{A→B}
  (com^{z:0→1}_{ua(f) z} [] (−), f)`, stating that transport along
  `ua(f)` applies `f` (formulas read on the rendered page). Licata's note
  is not among the stored works. F1 is stated from this page, not from
  Licata.
- F1 in Quince's abstract form (a statement about any family `E : V →
  Type` in Coq-HoTT, with `Funext`): if `ua : E a ≃ E b → a = b` and
  `transport E (ua e) = e` pointwise, then `equiv_transport E : a = b →
  E a ≃ E b` is an equivalence. Departure: this is the argument run in
  Rocq's own identity types, not in the model. It applies to the model
  once (f4x1)'s internal types exist.
- F2. Orton and Pitts, Remark 7.5, p. 25 (paraphrased): to deduce
  univalence of a Tarski universe `(V, El)` in the cwf of fibrations
  from Theorem 7.4, one needs a function turning a path equality between
  the decoded fibrations `El ∘ a`, `El ∘ b` (Definition 7.1, p. 23) into a
  path between the codes `a`, `b`. For Cohen et al.'s universe this
  follows from genericity. Quince's fibrant universe is generic
  (`fib_code`, `fib_code_el`, `fib_code_decode`). F2 here: a fibrant
  type `L` over `Γ × I` whose end `e` is the decoding of `a` gives a line
  `fib_code L KL` whose end `e` is `a`.

**Route.**

1. R1 (F1). Use `ua` to show that `equiv_transport E` has a section,
   since `uab` with `path_equiv` (Funext) gives `equiv_transport E (ua
   e) = e`. So `Σ b. (E a ≃ E b)` is a retract of `Σ b. (a = b)`, which
   is contractible. A retract of a contractible type is contractible.
   A fibrewise map between families with contractible total spaces is a
   fibrewise equivalence (Coq-HoTT's `isequiv_from_functor_sigma` and
   `contr_basedpaths`; from memory, check the names with `Search`).
2. R2 (F2). `fib_code_subst` along `ctx_end Γ e` gives
   `nattrans_comp (ctx_end Γ e) (fib_code L KL) = fib_code (sub (ctx_end
   Γ e) L) (kan_subst _ L KL)`. Rewrite with the hypothesis `p` (a path
   in `FTy Γ`, so `ap` of the uncurried `fib_code`), then
   `fib_code_decode`.
3. R3 (use). Applied to (e4)'s `line_ty` and `line_kan_end`, F2
   re-derives `UaLine.ua_line_end`. Univalence of the model's universe
   then needs (f4x1) and an internal `uaβ`, whose pointwise form is
   `UaPath.ua_path` and whose function-type form is (f1b).

**Lemmas in build order.**

```coq
Theorem isequiv_equiv_transport_ua `{Funext} {V : Type} (E : V -> Type)
  (ua : forall a b : V, E a <~> E b -> a = b)
  (uab : forall (a b : V) (e : E a <~> E b) (x : E a), transport E (ua a b e) x = e x)
  (a b : V)
  : IsEquiv (fun p : a = b => equiv_transport E p).

(* in Context (U0 : HSet) (El0 : U0 -> HSet); F := fib_presheaf U0 El0, E := fib_el U0 El0 *)
Theorem fib_line_code_end {Γ : Psh} (L : CodePsh U0 El0 (elements (ctx_int Γ)))
  (KL : KanStr L) (e : Bool) (a : NatTrans Γ F)
  (p : ((sub (ctx_end Γ e) L; kan_subst (ctx_end Γ e) L KL)
        : {X : CodePsh U0 El0 (elements Γ) & KanStr X})
       = (sub a E; fib_decode_kan U0 El0 a))
  : nattrans_comp (ctx_end Γ e) (fib_code U0 El0 L KL) = a.
```

(L1 `isequiv_equiv_transport_ua`, L2 `fib_line_code_end`.) L3, the
model's univalence from L1, is blocked on (f4x1) and not typechecked.

**Already in Quince.**

- `TypeTheory/FibCode.v`: `fib_code`, `fib_code_el`.
  `TypeTheory/FibCodeSubst.v`: `fib_code_subst`, `fib_decode`.
  `TypeTheory/FibCodeDecode.v`: `fib_code_decode`.
  `TypeTheory/FibDecode.v`: `fib_decode_kan`.
- `TypeTheory/UaLine.v`: `ua_line` (Angiuli et al.'s `ua(f)` for an
  `EquivStr`). `TypeTheory/UaPath.v`: `ua_path` (`uaβ` pointwise).
  `TypeTheory/UaCoerce.v`: `coerce`.
- Missing: L1, L2, and the internal types of (f4x1).

**Obstacles.**

- F1 is pure type theory and needs `Funext` (for `path_equiv`) only.
  Univalence of Rocq's universe is not assumed.
- The model's `uaβ` in the function type needs (f1b) (Π and funext in the
  model, Orton and Pitts's Remark 5.16, p. 15).
- Orton and Pitts's genericity difficulty (Remark 7.5) is internal to
  their topos logic. Quince's universe is built externally, as row (a1)'s
  hint records after Licata et al.'s Theorem 3.1, so F2 is direct.

**Split.**

- (f5x1) L1, one file, any layer (no cubes). Locator: Angiuli et al.,
  section 2.12, p. 450.
- (f5x2) L2 and its use to re-derive `ua_line_end`. Locators: Orton and
  Pitts, Remark 7.5, p. 25; Def. 7.1, p. 23.
- (f5x3) the model's univalence from L1. Blocked on (f4x1) and (f1b).

**Faults in the source.** None found.

**Checked against.** Angiuli et al., MSCS 31(4), p. 450 (rendered pages);
Orton and Pitts, LMCS 14(4:23), pp. 15, 25 (page text). Printed pages equal
the PDF's except Bezem, Coquand and Huber's (PDF + 106) and Angiuli et al.'s
(PDF + 423). The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.
