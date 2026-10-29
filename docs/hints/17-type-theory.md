# Hints: 17. Rewriting and the metatheory of dependent type theory

Hints for the absent original nodes of section 17 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`. Declarations marked "proposed shape"
stand for definitions of absent nodes; a batch may change them, and
updates the later hints when it does.

The last three nodes form one chain: cubes, then Kan fibrations, then
Glue and the universe. Each needs Π- and Σ-types in the presheaf model
of row (e1), which no row builds yet (see the Kan fibrations hint).

## Models of dependent type theory (d5)

Landed 2026-10-28 as `TypeTheory/CwFUniverseCodes`,
`CwFUniverseSigma` (split off for length) and
`CwFFamiliesUniverseCodes`, with the names below, except that U-Π-I and
U-Π-E are `univ_lam` (with `isequiv_univ_lam`) and `univ_app`, U-Π-C
is `univ_beta`, and `univ_pi_el_subst` follows from the record's
fields. Added: `univ_el_subst_ext`, `path_univ_pi` and
`path_univ_sigma` (a closure is determined by its code former), the
Σ term formers `univ_sig_pair`, `univ_sig_fst`, `univ_sig_snd` with
`univ_sig_fst_pair` and `univ_sig_pair_eta` (`univ_pair` is taken by
`NaturalModelUniverse`), and `fam_univ_sigma`.

**Statements.** Hofmann, "Syntax and semantics of dependent types",
preprint of 54 pages (1997), read in the author's PDF:

- Section 2.1.6, p. 13, rule U-Π: from `Γ ⊢ S : U` and
  `Γ, s : El(S) ⊢ T : U` infer `Γ ⊢ Π̂(S, [s : El(S)]T) : U`, with
  term formers λ̂ and Âpp (rules U-Π-I, U-Π-E, U-Π-C) making
  `El(Π̂(S, T))` behave like a Π-type.
- The same page, rule U-Π-Ty, the "more economic" form:
  `El(Π̂(S, [s : El(S)]T)) = Πs : El(S). El(T)` as types; it replaces
  U-Π-I, U-Π-E and U-Π-C.
- The page states no rule U-Σ. It says closure under other type
  formers "can be stipulated" in the same way. So U-Σ is U-Π with Σ in
  place of Π, an analogue the row's citation should not attribute to
  Hofmann.
- Page 36, after Definition 3.20: in many models U-Π-Ty fails for the
  canonical Π. The decoding of the code is only in bijection with the
  Π-type, not equal to it.

**Route.**

1. Recode the stability of a code over `Γ.El a`. A substitution
   `s : Δ -> Γ` weakens to `cwf_weaken s (El a)` from `Δ.(El a)[s]`.
   `univ_el_subst` turns `(El a)[s]` into `El(a[s])`, so transporting
   the domain gives `univ_weaken s a : Δ.El(a[s]) -> Γ.El a`. A code
   `b` over `Γ.El a` substitutes to `univ_subst (univ_weaken s a) b`.
2. Define `UnivPi` over a Π-structure `P` with three fields: the code
   former, its stability, and U-Π-Ty as a path of types,
   `El(Π̂(a, b)) = pi_ty P (El a) (El b)`. Types form a set, so the
   path is a proposition and needs no coherence with the stability
   field. `UnivSigma` has the same shape over a `SigmaStr`.
3. U-Π-I, U-Π-E and U-Π-C follow from U-Π-Ty. Transport `pi_lam` and
   its equivalence `pi_lam_equiv` along `univ_pi_el`.
4. Families model. `CwFFamiliesPi` takes codes `pic` with
   `El_pic : El (pic u b) <~> ∀ x, El (b x)` as hypotheses. In the same
   way, take a code former `piu` on the universe `u` decoded by `l`,
   with `l (piu x f) = pic (l x) (l ∘ f)` as a path in `U`. Then
   `univ_pi` is pointwise `piu`, and U-Π-Ty holds by `path_forall`.
   Every substitution path in the families model is `idpath`, so
   stability holds by `reflexivity`. The Σ case uses `fam_sig_str`.

**Lemmas in build order.**

```coq
(* in a section over M : CwF C and V : UnivStr M; UTm Γ := Tm (Γ; univ_ty V Γ) *)
Definition univ_weaken {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ)
  : hom (cwf_ext M Δ (univ_el V (univ_subst V s a))) (cwf_ext M Γ (univ_el V a))
  := transport (fun B => hom (cwf_ext M Δ B) (cwf_ext M Γ (univ_el V a)))
       (univ_el_subst V s a) (cwf_weaken M s (univ_el V a)).
Lemma univ_weaken_p {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ)
  : cat_comp (univ_weaken s a) (cwf_p M Γ (univ_el V a))
    = cat_comp (cwf_p M Δ (univ_el V (univ_subst V s a))) s.
Definition univ_subst_ext {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ)
  (b : UTm (cwf_ext M Γ (univ_el V a))) : UTm (cwf_ext M Δ (univ_el V (univ_subst V s a)))
  := univ_subst V (univ_weaken s a) b.

(* proposed shape: U-Π with U-Π-Ty; UnivSigma is the same over S : SigmaStr M *)
Record UnivPi (P : PiStr M) := {
  univ_pi : forall (Γ : C) (a : UTm Γ), UTm (cwf_ext M Γ (univ_el V a)) -> UTm Γ ;
  univ_pi_subst : forall (Γ Δ : C) (s : hom Δ Γ) (a : UTm Γ) (b : UTm (cwf_ext M Γ (univ_el V a))),
    univ_subst V s (univ_pi Γ a b) = univ_pi Δ (univ_subst V s a) (univ_subst_ext s a b) ;
  univ_pi_el : forall (Γ : C) (a : UTm Γ) (b : UTm (cwf_ext M Γ (univ_el V a))),
    univ_el V (univ_pi Γ a b) = pi_ty P (univ_el V a) (univ_el V b) }.

Definition univ_pi_lam {P : PiStr M} (W : UnivPi P) {Γ : C} (a : UTm Γ)
  (b : UTm (cwf_ext M Γ (univ_el V a)))
  : Tm (cwf_ext M Γ (univ_el V a); univ_el V b) <~> Tm (Γ; univ_el V (univ_pi W a b)).
Lemma univ_pi_el_subst {P : PiStr M} (W : UnivPi P) {Γ Δ : C} (s : hom Δ Γ) (a : UTm Γ)
  (b : UTm (cwf_ext M Γ (univ_el V a)))
  : ty_subst Ty s (univ_el V (univ_pi W a b))
    = pi_ty P (univ_el V (univ_subst V s a)) (univ_el V (univ_subst_ext s a b)).

(* families model: U, El, pic, El_pic as in CwFFamiliesPi; u : U, l : El u -> U;
   piu : forall x : El u, (El (l x) -> El u) -> El u;
   l_piu : forall x f, l (piu x f) = pic (l x) (fun y => l (f y)) *)
Definition fam_univ_pi : UnivPi M (fam_univ U El u l) (fam_pi_str U El pic El_pic).
```

**Already in Quince.**

- `CwFPi.PiStr` (with `pi_lam_equiv`, `pi_ty_subst`) and
  `CwFSigma.SigmaStr` are the structures that U-Π-Ty and U-Σ-Ty decode
  into.
- `CwFUniverse.UnivStr`, `univ_subst`, `univ_el_subst`, and
  `CwFWeaken.cwf_weaken` with `cwf_p_weaken` (which gives
  `univ_weaken_p` after the transport).
- `CwFFamiliesPi.fam_pi_str`, `CwFFamiliesSigma.fam_sig_str` and
  `CwFFamiliesUniverse.fam_univ` are the families model's structures.
- The proposed names (`univ_weaken`, `univ_subst_ext`, `UnivPi`,
  `UnivSigma`, `univ_pi_lam`, `fam_univ_pi`) are free under `theories/`
  at `05b6a89` (checked by `grep`).

**Obstacles.**

- The row credits Hofmann with U-Σ, but his page states U-Π only (see
  Statements). The corrected row says so.
- Choose U-Π-Ty, not the λ̂/Âpp form: with `CwFPi` present, the path
  form is three fields, and step 3 recovers the term formers. Models
  where only the bijection holds (Hofmann's example after
  Definition 3.20) need the weaker form, and the hint does not
  propose it.
- `CwFFamiliesUniverse`'s concrete `code` type has no Π or Σ codes. A
  universe of codes closed under Π is inductive-recursive, which
  Rocq does not provide. Hence the codes enter the families model as
  hypotheses, as the row says.
- If `rewrite` fails on `transport` over `hom`, destruct the path
  `univ_el_subst V s a` in a generalised goal, as `cwf_pair_transport`
  in `CwFUniverse` does.

**Split.** One batch: `TypeTheory/CwFUniverseCodes` (steps 1–3) and
`TypeTheory/CwFFamiliesUniverseCodes` (step 4).

**Checked against.** Hofmann (1997), pp. 13 and 36, text and the
rendered p. 13; the statements typechecked at `05b6a89`.

## Models of dependent type theory (e3c)

**Statements.** Castellan, Clairambault and Dybjer, "Categories with
families: unityped, simply typed, dependently typed", arXiv
1904.00827v2, read in the PDF and the LaTeX source:

- Theorem 6 (p. 34): the cwf of derivable contexts, substitutions,
  types and terms, each up to derivable equality, is the free cwf on
  one base type. It is initial among cwfs with a chosen `o ∈ Ty(1)`,
  under strict morphisms that preserve `o`.
- Theorem 10 (p. 43): with rules for extensional identity types, a unit
  type, Σ and Π added, the term cwf is initial in the category of cwfs
  with those structures. It is also bi-initial in the 2-category with
  pseudo-morphisms. The paper does not display the added rules; it
  refers to the authors' earlier paper for them.
- Definitions 24–26 and 28 ask a strict morphism to preserve each
  structure on the nose.

The cited theorems cover (d1) to (d3) only. Neither treats universes,
so initiality with (d4) has no statement in the source.

**Route.** A far target in three parts.

1. Raw syntax and judgments. Define raw contexts, types, terms and
   substitutions as inductive types. Define the derivable judgments,
   equality judgments included, as one mutual inductive family, as the
   paper's Theorem 6 construction does (p. 34).
2. The term model. Contexts, types, terms and substitutions are
   derivations up to derivable equality, a set quotient as
   `SimpleLambdaQuot` uses. It is a `CwF` with the structures of
   (d1)–(d4).
3. Initiality. Interpret raw syntax partially into any model, by
   recursion on raw terms, defined only where the subterms' values fit.
   Prove soundness by induction on derivations: every derivable
   judgment has a defined value, and equal judgments have equal values.
   This is Hofmann's Theorem 3.35 (1997, p. 41). Uniqueness then
   follows as in (e3b), by induction on derivations, along paths of
   contexts.

**Lemmas in build order.**

```coq
(* proposed shape: the type formers of (d1) to (d4) on one cwf *)
Record TTStr `{Funext} {C : PreCategory} (M : CwF C) := {
  tt_unit : UnitStr M ; tt_id : IdStr M ; tt_sig : SigmaStr M ;
  tt_pi : PiStr M ; tt_univ : UnivHierarchy M }.

(* in a section over F : CwFMor M N *)
Definition cm_ty_ext {Γ : C} {A : cwf_ty M Γ} (B : cwf_ty M (cwf_ext M Γ A))
  : cwf_ty N (cwf_ext N (cm_fun F Γ) (cm_ty F A))
  := transport (fun X => cwf_ty N X) (cm_ext F Γ A) (cm_ty F B).
Definition cm_tm_ext {Γ : C} {A : cwf_ty M Γ} {B : cwf_ty M (cwf_ext M Γ A)}
  (b : cwf_tm M (cwf_ext M Γ A; B)) : cwf_tm N (cwf_ext N (cm_fun F Γ) (cm_ty F A); cm_ty_ext B)
  := transport (fun X => cwf_tm N X) (path_sigma' _ (cm_ext F Γ A) idpath) (cm_tm F b).
Record CwFMorPi (P : PiStr M) (P' : PiStr N) := {
  cm_pi_ty : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A)),
    cm_ty F (pi_ty P A B) = pi_ty P' (cm_ty F A) (cm_ty_ext B) ;
  cm_pi_lam : forall (Γ : C) (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
    (b : cwf_tm M (cwf_ext M Γ A; B)),
    transport (fun X => cwf_tm N (cm_fun F Γ; X)) (cm_pi_ty Γ A B) (cm_tm F (pi_lam P b))
    = pi_lam P' (cm_tm_ext b) }.
Record CwFMorUnitId (N1 : UnitStr M) (N1' : UnitStr N) (I : IdStr M) (I' : IdStr N) := {
  cm_unit_ty : forall Γ : C, cm_ty F (unit_ty N1 Γ) = unit_ty N1' (cm_fun F Γ) ;
  cm_id_ty : forall (Γ : C) (A : cwf_ty M Γ) (a a' : cwf_tm M (Γ; A)),
    cm_ty F (id_ty I A a a') = id_ty I' (cm_ty F A) (cm_tm F a) (cm_tm F a') }.

(* proposed shape *)
Record TTModel := { ttm_cat : PreCategory ; ttm_cwf : CwF ttm_cat ; ttm_str : TTStr ttm_cwf }.
Definition PreservesTT (S T : TTModel) (F : CwFMor (ttm_cwf S) (ttm_cwf T)) : Type
  := CwFMorPi F (tt_pi _ (ttm_str S)) (tt_pi _ (ttm_str T))
     * CwFMorUnitId F (tt_unit _ (ttm_str S)) (tt_unit _ (ttm_str T))
         (tt_id _ (ttm_str S)) (tt_id _ (ttm_str T)).
(* as in (e3b), uniqueness is on contexts here; substitutions and terms follow it *)
Definition IsInitialTT (S : TTModel) : Type
  := forall T : TTModel,
     {F : CwFMor (ttm_cwf S) (ttm_cwf T) & PreservesTT S T F
      * forall (G : CwFMor (ttm_cwf S) (ttm_cwf T)), PreservesTT S T G ->
        forall Γ : ttm_cat S, cm_fun G Γ = cm_fun F Γ}.
(* tt_syntax : TTModel is the term model of step 2, a variable in the scratch file *)
Theorem tt_syntax_initial : IsInitialTT tt_syntax.
```

**Already in Quince.**

- `CwFMorphism.CwFMor`, with `cm_ext` and `cm_ext_pq`, is the strict
  morphism. `CwFTransport.hom_transport` and `ext_path` move along
  paths of contexts, as `FreeSCwFInitial` does.
- `FreeSCwFInitial`, `LambdaCwFInitial` and `CwFRenamingInitial` give
  the shape of the uniqueness statements: substitutions and terms
  agree after transport along `free_cm_ctx_path`.
- `SimpleLambdaQuot` (HoTT's `Quotient` of terms by conversion) is the
  model for step 2.
- `CwFUnit`, `CwFIdentity`, `CwFSigma`, `CwFPi` and
  `CwFUniverseHierarchy` are the structures.

**Obstacles.**

- Scope: the row asks for (d1)–(d4), and the cited source proves
  initiality for (d1)–(d3) only (see Statements). With universes the
  statement is the authors' extension, or this map's. Write the
  universe case's rules from Hofmann's section 2.1.6 and say so in the
  file header.
- Rocq has no quotient inductive-inductive types, so the syntax
  cannot be given directly as the initial algebra. The partial
  interpretation of step 3 is the known way around it, and its
  soundness proof is the bulk of the work.
- Contexts of the term model are a set quotient. Morphisms to a model
  whose contexts are not a set are unique only along paths of
  contexts, as in (e3b).
- `IdStr` is extensional (`id_contr`), so the syntax needs equality
  reflection. The paper's Theorem 12 (p. 44) shows that equality is
  undecidable in the corresponding bifree locally cartesian closed
  category. That does not block initiality, but step 2 gets no
  decision procedure.

**Split.** Done 2026-10-28 in the map: (e3c1a) raw syntax and the
judgment pers of the cwf calculus with one base type, with boundary
lemmas; (e3c1b) the term model of Theorem 6; (e3c1c) the type formers
of (d1)–(d3) added to the calculus and the term model; (e3c2) partial
interpretation and soundness, likely several batches; (e3c3)
initiality; (e3c4) universes.

(e3c1a) landed 2026-10-28 as `TypeTheory/CwFCalculus` and
`CwFCalculusBoundary`. The raw syntax is the paper's (p. 32), with
explicit substitution, and not `Binding`'s well-scoped terms: the
paper's rules are written for it. `CtxEq`, `TyEq`, `SubEq` and `TmEq`
are one mutual inductive family in `Type0`, a constructor per rule of
pp. 32-34. Boundary lemmas: `ty_eq_ctx`, `sub_eq_ctx` (one mutual
fixpoint), `tm_eq_ty`; derived `me_conv`, `se_conv`; context
inversion `ctx_eq_head`, `ctx_ext_inv`, `ctx_one_ne_ext`. For (e3c1b):
the quotient of `{Γ & CtxWf Γ}` by `CtxEq` is a set of contexts, and
the preservation rules (`te_pres`, `se_pres`, `me_pres`) make types,
substitutions and terms depend only on the classes.

(e3c1b) was split 2026-10-28 into (e3c1b1), the category and the types,
and (e3c1b2), the terms and comprehension. (e3c1b1) landed 2026-10-28
as `TypeTheory/CwFTermClasses`, `CwFTermCategory` and `CwFTermTypes`. Each sort is
`PerQuot R` for a relation between raw syntax that asks for *some*
member of each class of contexts (`SubRel X Y`, `TyRel X`), truncated,
so it is a mere relation. `PIn x a` (a member of a class) is the whole
interface: `pin_unique` and the sort's `*_path` lemma prove two classes
equal from related members; `pin_rel` (members of one class are
related) is where `Univalence` enters. Operations that need no choice of
member are `pq_map2` (composition `tsub_comp`, `tty_sub`); the identity
and `⟨⟩` need a member of the class of contexts, so they are
`Hierarchy/UniqueChoice`'s `iota` on a membership property (`IsTSubId`). For (e3c1b2):
define terms in `(X; A)` with a relation asking for `Γ` in `X`, `B` in
`A` and `Γ ⊢ a = a' : B`, and define `tm_sub`, `q` and `⟨γ, a⟩` by
`iota` too: their target types depend on a class, so
`Quotient_ind` would leave transports along `qglue`. A transport of a
class along a path of types keeps its members, by path induction.

(e3c1b2) landed 2026-10-28 as `TypeTheory/CwFTermTerms` and
`CwFTermModel`: `ttm_sub`, `text`, `tp`, `tq` and `tpair` by `iota`,
each with a `pin_*` lemma giving its member from members of its
arguments; `term_cwf : CwF tctx_precategory` and `term_cwf_base`. The
freeness of Theorem 6 is not proved; the paper refers it to the
authors' earlier papers. For (e3c1c): a new rule is a constructor of
`CwFCalculus`'s judgments, which renames the hypotheses the proofs of
`CwFCalculusBoundary` use, and each new structure on `term_cwf` is
again a class chosen by `iota` from its rule's representatives.

(e3c1c) was split 2026-10-28 into (e3c1c1) unit and identity, (e3c1c2)
Π and (e3c1c3) Σ, each adding its rules to `CwFCalculus` with the
structure that uses them. (e3c1c1) landed 2026-10-28: rules `te_unit`,
`te_unit_sub`, `me_tt`, `me_unit_eta`, `te_eq`, `te_eq_sub`,
`me_refl`, `me_reflect`, `me_eq_uip`, appended to each block so the
earlier `destruct` branches of `CwFCalculusBoundary` keep their order;
each rule carries the premises its presuppositions need, as there is
no inversion of type judgments. `TypeTheory/CwFTermUnitId` gives
`term_unit_str` and `term_id_str`; `teq` and `trefl` are chosen by
`iota`, `tunit` and `ttt` are plain classes. For (e3c1c2): Π with
`rm_lam` and an inverse `rm_unlam` (Π as `CwFPi`'s isomorphism, so the
term model's inverse is the class of `rm_unlam c`, with no
`B[p⁺][⟨id, q⟩] = B` to derive), and a type substitution rule with the
raw weakening `⟨γ ∘ p_{A[γ]}, q_{A[γ]}⟩_A`. Its class is a member of
`cwf_weaken term_cwf s A` by `pin_tpair`, `pin_tsub_comp`, `pin_tp`,
`pin_ttm_transport` and `pin_tq`; check `CwFWeaken.cwf_weaken`'s order
of composition first.

(e3c1c2) landed 2026-10-28: raw `rt_pi`, `rm_lam`, `rm_unlam` and the
raw weakening `rs_weak γ A`; rules `te_pi`, `te_pi_sub`, `me_lam`,
`me_unlam`, `me_pi_beta`, `me_pi_eta`, `me_lam_sub`.
`TypeTheory/CwFTermPi` has `pin_tweaken` (the class of `rs_weak γ B`
is a member of `cwf_weaken term_cwf s A`), `tpi` and `tpi_sub`;
`CwFTermLam` has `tlam`, `tunlam` and `term_pi_str`, with
`pi_unlam term_cwf term_pi_str c` computing to `tunlam c`. For
(e3c1c3): Σ with `rm_pair a b`, `rm_fst c`, `rm_snd c`; `snd c` has
type `B[⟨id, fst c⟩]`, the raw instantiation
`rs_pair (rs_id Γ) a A`, whose class is a member of
`cwf_inst term_cwf t` by `pin_tpair`, `pin_tsub_id` and
`pin_ttm_transport`, as `pin_tweaken` is proved. `sig_pair_subst`
needs a rule for `pair(a, b)[γ]`.

(e3c1c3) landed 2026-10-28: raw `rt_sig`, `rm_pair`, `rm_fst`,
`rm_snd` and the raw instantiation `rs_inst Γ a A = ⟨id_Γ, a⟩_A`;
rules `te_sig`, `te_sig_sub`, `me_pair`, `me_fst`, `me_snd`,
`me_sig_fst_beta`, `me_sig_snd_beta`, `me_sig_eta`, `me_pair_sub`.
`CwFCalculusBoundary` now inverts context equality first, so the
presuppositions use `ctx_ext_wf_ty` and `me_fst` needs no premise
`Γ ⊢ A`. `TypeTheory/CwFTermSigma` has `pin_tinst`, `tsig`,
`tsig_sub` and `tsig_pair`; `CwFTermProj` has `tsig_fst`, `tsig_snd`
and `term_sigma_str`. `pin_tsig_pair` does not infer its pair from
the members: give `(x := ...)`.

(e3c2) was split 2026-10-28 into (e3c2a) annotations, (e3c2b) the
partial interpretation, (e3c2c) soundness for the cwf rules and
(e3c2d) soundness for the type formers. The plan for (e3c2b):

- Interpret into semantic telescopes, not objects: by recursion on
  `n : nat`, `STele 0 = Unit` and `STele (S n) = {t : STele n & Ty
  (obj t)}`, with `obj` the iterated `cwf_ext`; a context is
  `{n & STele n}`. Types are sets (`cwf_ty` lands in `hset_precategory`),
  so telescopes are a set even where the objects of `C` are not, and
  every equation the interpretation checks is a proposition.
- Partial values as `{P : HProp & P -> X}`. Types, substitutions and
  terms are interpreted by one mutual `Fixpoint` on raw syntax, each
  taking a telescope: a type gives `Ty (obj t)`; a substitution gives
  its target telescope `u` and `hom (obj t) (obj u)` (`p` from
  `(t; A)` targets `t`, `id` targets `t`, `⟨⟩` the empty telescope,
  `⟨γ, a⟩_A` targets `(u; A)`, with `A` interpreted at `u`, after
  checking that `a` has type `A[γ]`); a term
  gives its type and a term of it. The annotations of `id_Γ`, `⟨⟩_Γ`,
  `p_A` and `q_A` can be ignored, as the telescope supplies them;
  `λ_A`, `λ⁻¹_B`, `⟨a, b⟩_B` and the projections' `A`, `B` cannot,
  which is why (e3c2a) added them. Raw contexts are interpreted after,
  by recursion on `RCtx`, not mutually.
- Explicit substitution means soundness needs no substitution lemma:
  each conversion rule is one equation of the cwf or of a structure,
  and the preservation rules hold because the interpretation depends
  on the context only through its telescope. The weakening `rs_weak`
  and `rs_inst` must be shown to interpret as `CwFWeaken`'s
  `cwf_weaken` and `cwf_inst`, up to transport.
- Soundness is by a mutual `Fixpoint` over the four judgment families
  (they are in `Type0`); for `Γ ⊢ a = a' : A` it states that `Γ`
  and `A` are defined and that `a` and `a'` both infer `A` with equal
  values.

(e3c2a) landed 2026-10-28 (`f474645`). (e3c2b) landed 2026-10-28 as
`TypeTheory/CwFTelescope` (`Partial`, `pret`, `pbind`, `pguard`,
`PDef` with `pdef_pbind`, `pdef_pbind_inv`, `pdef_unique`; `Tele`,
`SCtx`, `sobj`, `sempty`, `sext`, `on_empty`, `on_ext`) and
`CwFInterp` (`pcheck`, `int_ty`, `int_sub`, `int_tm`, `int_ctx`, over
`M` with `N1`, `I`, `P`, `S` and a base type `ob`; `o` is a reserved
token). For (e3c2c): state soundness with `PDef`, and peel each
`pbind` with `pdef_pbind_inv`; the values reduce by `cbn` once the
telescope is `sext t A` or `sempty M`, as the Examples there show.
Where unification fails on a nested `pdef_pbind`, give the proof of
definedness as a tuple, as `pdef_int_sub_bang_id` does.

(e3c2c) landed 2026-10-28 as `TypeTheory/CwFSound` and `CwFSoundSub`.
A mutual `Fixpoint` over the judgments must cover every constructor,
so the batch proves one closure lemma per cwf rule, `sound_<rule>`
(`sound_ce_ext`, `sound_te_comp`, `sound_se_pair_eta`,
`sound_me_q_pair`, ...), from the soundness of the premises, and
(e3c2d) adds the type formers' and assembles the theorem: each
constructor of `CtxEq`, `TyEq`, `SubEq`, `TmEq` maps to its
`sound_<rule>` applied to the recursive calls. The statements are
`SCtxEq`, `STyEq`, `SSubEq`, `STmEq` (a telescope with `PDef` of
the context, then `TyAt`, `SubAt` or `TmAt` there); `ty_at`, `sub_at`
and `tm_at` move a statement to any telescope its context is defined
as, and do not compute (they transport along `pdef_unique`). The
value helpers `pdef_ctx_ext`, `pdef_ctx_ext_inv`, `pdef_ty_sub`,
`pdef_sub_comp`, `pdef_tm_sub`, `pdef_pcheck_along` and `pdef_sub_pair`
take the raw syntax explicitly; `sound_pair_parts` unpacks the
premises of `⟨γ, a⟩_A` with `z.1 = B[f]`.

(e3c2d) was split 2026-10-28 into (e3c2d1), unit, identity and Π, and
(e3c2d2), Σ and the theorem. (e3c2d1) landed 2026-10-28 as
`TypeTheory/CwFSoundUnitId` (`pdef_pcheck_inv`, `pdef_ty_eq`,
`pdef_ty_eq_inv`, `sound_te_unit` to `sound_me_eq_uip`) and
`CwFSoundPi` (`pdef_sub_weak`: the value of `rs_weak γ A` at
`sext t (B[f])` is `(sext u B; cwf_weaken M f B)` by definition of
both, the `pdef_sub_pair` path being `(ty_subst_comp ...)^`;
`pdef_ty_pi`, `pdef_ty_pi_inv`, `pdef_tm_lam`, `pdef_tm_unlam`,
`sound_te_pi` to `sound_me_lam_sub`). For (e3c2d2), in a file
`CwFSoundSigma` and the theorem in one after it: the value of
`rs_inst Γ a A` at `t`, for `a` the term `(B; x)`, is
`(sext t B; cwf_inst M x)` along `(ty_subst_id Ty B)^`, as
`CwFWeaken`'s `cwf_inst` is defined; `me_pair_sub` and `te_sig_sub`
take `pdef_sub_weak` with `CwFSigma`'s `sig_ty_subst` and
`sig_pair_subst` (over `sig_tm_pairs_subst`). Then
`Fixpoint sound_ctx ... with sound_ty ... with sound_sub ... with
sound_tm`, each constructor sent to its `sound_<rule>` on the
recursive calls.

(e3c2d2) landed 2026-10-28 as `TypeTheory/CwFSoundSigma`
(`pdef_sub_inst`, the value of `rs_inst Γ a A` at `t` being
`(sext t B; cwf_inst M x)` by definition; `pdef_ty_sig`,
`pdef_ty_sig_inv`, `pdef_tm_pair`, `pdef_tm_fst`, `pdef_tm_snd`,
`tm_subst_transport`, `sound_te_sig` to `sound_me_pair_sub`) and
`CwFSoundness` (`sound_ctx`, `sound_ty`, `sound_sub`, `sound_tm`, one
mutual `Fixpoint`, and `cwf_soundness`, the four as one statement). The
`Fixpoint` takes about 25 seconds to check. The β rules of Σ come from
`eissect` of `sig_pair_equiv`, η from `sig_pair_eta`; `me_pair_sub`
from `sig_ty_subst` and `sig_pair_subst`, with the type path of `b[γ]`
being `ap (ty_subst f) e @ cwf_inst_subst_ty M f x Y`.

Pitfalls met: give `pdef_unique` its values, `(x := Za)`, where a
hypothesis's value is a projection such as `(Za; x).1`, or the path
destructs into a term and later steps fail to unify; and give a
`TmAt` value written as a pair its type, `(... : TmOf M t)`, since
`_` there is not solved from the components.

**(e3c3) split 2026-10-28** into (e3c3a) the maps on classes, (e3c3b)
the strict morphism and its preservation of `o` and the structures,
and (e3c3c) uniqueness. (e3c3a) landed 2026-10-28 as
`TypeTheory/CwFTermInterp` (`int_tctx`, `int_tty`) and
`CwFTermInterpSub` (`int_tsub`, `int_ttm`), each by `iota` on "the value at some member", with
`pdef_int_tctx`, `pdef_int_tty`, `pdef_int_tsub`, `pdef_int_ttm` (the
value at every member) and `int_tsub_id`, `int_tty_unit`. The
contexts' values are telescopes, not objects of `C`: `SCtx M` is a set
(`ishset_sctx`) for any `C`, so no hypothesis on `C` is needed, and
the functor of (e3c3b) is `sobj ∘ int_tctx` on objects. The helpers
`tyat_tctx`, `subat_tctx`, `tmat_tctx` move a soundness witness to the
class's telescope; `transport_sig_hset` moves the second component of
a path of pairs over a set along any path of the first, and
`path_pair_hset` is it at `idpath`. For (e3c3b): composition from `rs_comp`'s
value, `cm_ext` from `cin_text` with the value of `rc_ext`, and each
structure from the value of its rule's term, as `int_tty_unit` does.

(e3c3b) split 2026-10-28 into (e3c3b1), the strict morphism, and
(e3c3b2), its preservation of `o` and the structures. (e3c3b1) landed
2026-10-28 as `TypeTheory/CwFTermInterpLaws` (`int_tsub_comp`,
`int_tty_sub`, `int_ttm_sub`, `int_tctx_ext`: each `pdef_unique` of
the composite's member against `pdef_pbind` of the parts' values, the
last `pdef_pret` given its value and type, as `SubOf M t` or
`TmOf M t`) and `CwFTermMor` (`term_int_functor`, `term_cwf_mor`;
`cm_empty` is `ap sobj int_tctx_one`, `cm_ext` is `ap sobj
int_tctx_ext`, and `cm_ext_pq` is `int_tpq`, from `pq_at`, which
inducts on `e : u = sext t x` with `revert u e; snapply paths_ind_r`).
(e3c3b2) split 2026-10-28 into (e3c3b2a), the base type, unit and
identity, and (e3c3b2b), Π and Σ. (e3c3b2a) landed 2026-10-28 as
`TypeTheory/CwFMorUnitId` (`PreservesBase`, along `cm_empty`;
`PreservesUnit`; `PreservesId`; `preserves_unit_tt` and
`preserves_id_refl`, the terms being forced) and `CwFTermMorUnitId`
(`term_cwf_mor_base` by `transport_compose` and `int_tty_base`;
`term_cwf_mor_unit` is `int_tty_unit`; `term_cwf_mor_id` by the value
of `rt_eq`, with `pdef_pcheck M _ _`, which takes `M` alone). (e3c3b2b) split 2026-10-28 into (e3c3b2b1), Π with λ, and
(e3c3b2b2), Σ with pairing. (e3c3b2b1) landed 2026-10-28 as
`TypeTheory/CwFMorPi` (`cm_ty_ext`, `F B` by `transport` along
`cm_ext F Γ A`; `cm_tm_ext`, `F b` by `transportD`; the record
`PreservesPi` with `pres_pi_ty`, `pres_pi_lam`; `preserves_pi_unlam` by
`equiv_inj` of `pi_lam_equiv`) and `CwFTermMorPi` (`transport_pdef_tm`,
`term_cwf_mor_pi_ty`, `term_cwf_mor_lam`, `term_cwf_mor_pi`). In those proofs `pdef_pbind _ (pdef_pret _)` does
not unify against the unfolded `int_ty`: `change` the goal to `pbind
(iT B0 (sext ..)) (fun B' => pret ..)` and give `pdef_pbind` its `k`
and `x`; and give `transport_sig_hset` its `P`. (e3c3b2b2) landed 2026-10-28 as
`TypeTheory/CwFMorSigma` (`cm_ext_hom`, `F u` along `cm_ext`;
`cm_total`; `cm_ext_mor` from `cm_ext_pq` and
`cwf_ext_map_transport`; `cm_ext_hom_p`, `cm_ext_tm`; `cm_inst`, `F
⟨id, a⟩ = ⟨id, F a⟩`, by `path_cwf_ext`; `cm_inst_ty`, `cm_pairs`,
the record `PreservesSigma`, `preserves_sig_fst`) and
`CwFTermMorSigma` (`term_cwf_mor_sig_ty`, `term_cwf_mor_pair`,
`term_cwf_mor_sigma`). In `term_cwf_mor_pair`, name the continuation
of `rt_sig`'s bind with `pose (k := ..)` and `change` the goal to it;
the term of `b` moves to its checked type by `path_sigma' _
(cm_inst_ty F a B) idpath`. 

(e3c3c) split 2026-10-28 into (e3c3c1), (e3c3c2) and (e3c3c3). The
proof compares any two structure-preserving morphisms `G1 G2` from the
term model, not `G` against the partial interpretation, so it never
opens `CwFInterp`. Uniqueness assumes `IsHSet (cat_ob C)`: the paper's
category of cwfs has "small cwfs" (p. 10). The point is the base case:
`PreservesBase` gives `G1 o` and `G2 o` along the specific paths
`cm_empty`, so they agree along any other path `G1 1 = G2 1` only when
that path is the same one. With the target's objects a set, each
agreement predicate quantifies over every path of contexts and is a
proposition. (e3c3c1) landed 2026-10-28 as `TypeTheory/CwFMorAgree`
(`AgreeTy`, `AgreeTot`, `AgreeSub`, `agree_empty`, `agree_ext`,
`agree_id`, `agree_comp`, `agree_bang`, `agree_ty_sub`,
`agree_tot_sub`, `agree_base`) and `CwFMorAgreeExt` (`cm_p_ext`,
`cm_q_ext`, `agree_p`, `agree_q`, `agree_ext_hom`; terms agree with
their types, as `total_tm_ob`). Each proof first fixes the path with
`destruct (path_ishprop (agree_ext eX hA) e)`, then moves it through
`ext_path_p`, `ext_path_q` or `path_cwf_ext`.

(e3c3c2) landed 2026-10-28 as `TypeTheory/CwFMorAgreeUnitId`
(`agree_tot_prop`, `agree_unit_ty`, `agree_tt`, `agree_id_ty`,
`agree_refl`), `CwFMorAgreePi` (`agree_pi_ty`, `agree_lam`,
`agree_unlam`) and `CwFMorAgreeSigma` (`agree_sig_ty`, `agree_pair`,
`agree_unpair`, which gives `fst` and `snd` together). These need
`agree_ext_fwd` and `agree_ext_back` in `CwFMorAgreeExt`. Each former
has a lemma about one cwf, proved by `destruct` of the path of
contexts, the type path and the path of `B`:
`transport_pi_ty`/`_lam`/`_unlam`, `transport_sig_ty`/`_pair`/`_unpair`,
`transport_id_ty`, `transport_tot_prop`. `λ⁻¹`, `fst` and `snd` come
from the injectivity of `λ` and of pairing, not from `pi_eta`. In
`transport_id_ty`, destruct the two term paths before changing the
type path `ha..1` to `A = A2`, or `destruct` cannot abstract `A2`.

(e3c3c3) split 2026-10-28 into (e3c3c3a), the predicates at members
and the operations of a cwf, (e3c3c3b), the unit, identity, Π and Σ,
and (e3c3c3c), the `Fixpoint` and initiality. (e3c3c3a) landed
2026-10-28 as `TypeTheory/CwFTermAgree` (`AgreeCtxAt Γ`, `AgreeTyAt Γ
A`, `AgreeSubAt Δ γ Γ`, `AgreeTmAt Γ a A`: every class containing the
raw member, in classes containing its contexts and type, agrees; all
propositions. The class builders `tty_cl`, `tsub_cl`, `ttm_cl` with
their `pin_*_cl`; `cin_ext_inv`, a class containing `Γ · A` is `text`
of classes; `agree_ty_at_tm`; the moves `cin_pres`,
`agree_ctx_at_eq`, `agree_ty_at_eq`, `agree_ty_at_ctx`,
`agree_sub_at_eq`, `agree_sub_at_ctx`, `agree_tm_at_eq`,
`agree_tm_at_conv`; `agree_ctx_at_one`, `agree_ctx_at_ext`) and
`CwFTermAgreeSub` (`agree_sub_at_comp`, `_id`, `_one`, `_p`, `_pair`;
`agree_ty_at_base`, `agree_ty_at_sub`; `agree_tm_at_sub`,
`agree_tm_at_q`). The lemmas are per operator, not per rule: each
takes the well-formedness of the parts it builds classes from and the
agreement of the parts, finds the given class as the term model's
operation on those classes by `destruct (pin_path _ (pin_… ) m)`, and
applies the lemma of `CwFMorAgree`. Nothing needs `Γ ⊢` where a class
containing `Γ · A` is given: `cin_ext_inv` inverts it under
`strip_truncations`, the goal being a proposition.

(e3c3c3b) landed 2026-10-28 as `TypeTheory/CwFTermAgreeUnitId`
(`agree_ty_at_unit`, `agree_tm_at_tt`, `agree_ty_at_id_ty`,
`agree_tm_at_refl`), `CwFTermAgreePi` (`agree_ty_at_pi`,
`agree_tm_at_lam`, `agree_tm_at_unlam`) and `CwFTermAgreeSigma`
(`agree_ty_at_sig`, `agree_tm_at_pair`, `agree_tm_at_fst`,
`agree_tm_at_snd`). A premise `Γ · A ⊢ B` gives the class of `A` by
`ctx_ext_wf_ty (ty_eq_ctx dB)`, so no lemma takes `Γ ⊢ A`. In
`agree_tm_at_pair`, give `agree_pair` its pair `(x := x)`.

(e3c3c3c) landed 2026-10-28 as `TypeTheory/CwFTermAgreeCtx`
(`AgreeCtxAll`, by recursion on the raw context: `1` gives `Unit`,
`Γ · A` the predicate at `Γ` and `AgreeTyAt Γ A`; `agree_ctx_all_at`,
`agree_ctx_all_eq` by `ctx_ext_inv` and `ctx_one_ne_ext`),
`CwFTermUnique` (the mutual `Fixpoint` `uniq_ctx`, `uniq_ty`,
`uniq_sub`, `uniq_tm`, whose motives pair `AgreeCtxAll` of each context
with the agreement at the left side; `term_cwf_mor_agree`, every class
by `pin_exists`, `tty_rep`, `tsub_rep`, `ttm_rep`) and `CwFTermInitial`
(`term_cwf_mor_unique`). The context motive must carry each type's
agreement: `me_unlam`'s premises give no `AgreeTyAt Γ A` otherwise.
Because `AgreeCtxAll (Γ · A)` is `AgreeCtxAll Γ * AgreeTyAt Γ A` by
computation, `let '((hΓ, hA), hB) := uniq_ty d1` reads both off a
premise `Γ · A ⊢ B`, and `ce_ext` is `uniq_ty` of its type premise. The
conversion rules whose right side is a premise's (`me_id`, `me_q_pair`,
`me_comp`, the β and η rules, `se_p_pair`, `te_unit_sub`) move that
agreement along `me_sym` of the rule itself.

(e3c3c4) landed 2026-10-28 as `TypeTheory/CwFMorPath` (`path_cwfmor`:
agreement at every object, type, substitution and term is a path of
`CwFMor`s, the functor by `path_functor` with its squares from
`AgreeSub` through `hom_transport_square`; then destructing both records
and the functor path, `cm_ty` and `cm_tm` by funext and the other fields
by `path_ishprop`; each `Preserves…` an `IsHProp` instance, the records
through `issig`) and `CwFTermContr` (`term_cwf_mor_path`,
`term_cwf_initial`: `Contr` of the strict morphisms with
`PreservesTermStr`, centred at `term_cwf_mor`). The `AgreeTy` and
`AgreeTot` hypotheses quantify over every object path, so the proof
needs only `idpath` after `destruct r`, not `ap_fobj_path_functor`.

(e3c4) split 2026-10-28 into (e3c4a) preservation of a universe and
agreement at it, (e3c4b) the same for the codes of (d4) and (d5),
(e3c4c) the rules in the calculus and the term model's universe,
(e3c4d) soundness for them and (e3c4e) initiality. (e3c4a) landed
2026-10-28 as `TypeTheory/CwFMorUniv` (`PreservesUniv`, a record of
`pres_univ_ty` and `pres_univ_el`, `El` of the code carried along
`pres_univ_ty`) and `CwFMorAgreeUniv` (`agree_univ_ty`,
`agree_univ_el`). For (e3c4b), `CwFUniverse.UnivUnit`,
`CwFUniverseCodes.UnivPi` and `CwFUniverseSigma.UnivSigma` are the
codes; a code's image is a term of `U`, so its preservation is a path
of terms after `pres_univ_ty`, as `pres_pi_lam` is after `pres_pi_ty`.
(e3c4b) landed 2026-10-28 as `TypeTheory/CwFMorUnivCodes` (`cm_code`,
a code moved along `pres_univ_ty`; `cm_code_ext`, a code over
`Γ.El a` moved further along `cm_ext` and `pres_univ_el`;
`PreservesUnivUnit`, `PreservesUnivPi`, `PreservesUnivSigma`, plain
`forall` definitions like `PreservesUnit`, so each `IsHProp` instance
is `exact _` and no `issig` is needed) and `CwFMorAgreeUnivCodes`
(`agree_code_fwd` and `agree_code_back` turn `AgreeTot` at a code into
paths of moved codes; `agree_univ_unit`, `agree_univ_pi`,
`agree_univ_sig`). Since objects form a set, the Π and Σ transport
lemmas take any path of the comprehensions, not one built from `e`.

For (e3c4c), decide first how the calculus grows. Adding constructors
to `CwFCalculus`'s four judgment families adds cases to every
`Fixpoint` over them (`CwFCalculusBoundary`, `CwFSoundness`,
`CwFTermUnique`) and makes soundness need a universe in every target,
so (e3c3c4) would no longer state initiality for (d1)–(d3). A second
calculus copies the first, a coherence defect. One way between them: a
`Bool` parameter of the calculus that each universe rule takes `true`
as a premise for, the existing theorems at `false`, their new cases
refuted by the premise. Weigh it against the size of the edits before
the plan is written.

(e3c4c) split 2026-10-28 into (e3c4c1) the calculus under a flag,
(e3c4c2) the term model at either flag and (e3c4c3) the universe on the
term model. (e3c4c1) landed 2026-10-28 with the `Bool` parameter: the
four families are `CtxEqU u` to `TmEqU u`, declared in a section over
`Context {u : Bool}` so every constructor takes `u` implicitly and the
existing constructor text is unchanged; `Arguments ... : clear
implicits` makes `u` explicit on the families, and `CtxEq` to `TmWf`
are notations at `false`. Raw syntax gained `rt_univ`, `rt_el`,
`rm_cunit`, `rm_cpi`, `rm_csig` (no annotations: a code's type is
always `U`); `int_ty` and `int_tm` send them to `pnone`. The rules
`te_univ`, `te_univ_sub`, `te_el`, `te_el_sub`, `te_el_cunit`,
`te_el_cpi`, `te_el_csig`, `me_cunit`, `me_cunit_sub`, `me_cpi`,
`me_cpi_sub`, `me_csig`, `me_csig_sub` each have the premise
`u = true`; `te_el` and the `te_el_c…` rules also take `Γ ⊢`, since
`ty_eq_ctx` is not mutual with the term judgment. `CwFCalculusBoundary`
holds at every flag (a section over `u`); `CwFSoundness` and
`CwFTermUnique` refute the new cases by `false_ne_true`. Three uses of
`@ce_sym` and `@ce_trans` as functions now pass `false`.
For (e3c4c2), the term-model files (`CwFTermClasses` to
`CwFTermProj`) state their judgments through the `false` notations;
generalizing them is a section over `u` with `CtxEqU u` in place of
`CtxEq`, and the `false` instances as abbreviations so
`CwFTermInitial` keeps its statement.

(e3c4c2) landed 2026-10-28: `CwFTermCategory` to `CwFTermProj` are
sections over `Context {u : Bool} `{Univalence}`, so a lemma's `u` is
implicit and fixed by its class of contexts. The constants no argument
fixes take `u` explicitly and keep their old names as notations at
`false`: `TCtxU`, `tctx_one_u`, `tctx_precategory_u`, `tty_base_u`,
`tty_functor_u`, `ttm_functor_u`, `term_cwf_u`, `term_cwf_base_u`,
`term_unit_str_u`, `term_id_str_u`, `term_pi_str_u`,
`term_sigma_str_u`. The files after `CwFTermProj` are unchanged and
stay at `false`. For (e3c4c3): a new file over `TCtxU true`, with `U`
the class of `rt_univ` (a plain class, as `tunit`), `El` chosen by
`iota` from `rt_el a` as `tpi` is, and the codes as classes of
`rm_cunit`, `rm_cpi`, `rm_csig`; each rule's premise `u = true` is
`idpath`.

(e3c4c3) landed 2026-10-28 as `TypeTheory/CwFTermUniv` (`tuniv`,
`tuniv_tm_sub` for `t[s]` moved along `tuniv_sub`, `tel`, `tel_sub`,
`term_univ_str`; `tcunit`, `tel_cunit`, `term_univ_unit`) and
`CwFTermUnivCodes` (`pin_tuniv_weaken`: `univ_weaken` has the member
`rs_weak γ (rt_el a)`; `tcpi`, `tcsig`, their `tel_` and `_sub` lemmas,
`term_univ_pi`, `term_univ_sigma`). Both files are at `true` only, in a
section over `Univalence` alone. Every proof is the pattern of
`CwFTermPi`: members by `pin_exists` or `tsub_rep`, well-formedness by
`tm_wf_at`, the context premise of `te_el` by `tm_eq_ctx`.

(e3c4d) split 2026-10-28 into (e3c4d1) the interpretation, (e3c4d2)
the soundness lemmas over it and (e3c4d3) the universe rules and the
soundness at `true`. (e3c4d1) landed 2026-10-28: `CwFUniverseStr`
bundles `UnivStr`, `UnivUnit`, `UnivPi` and `UnivSigma` as
`UnivCodesStr N1 P S` (`ucs_univ`, `ucs_unit`, `ucs_pi`, `ucs_sigma`);
`CwFInterp`'s section takes `V : Partial (UnivCodesStr N1 P S)` after
`ob`, and `int_ty_u` to `int_ctx_u` read `rt_univ`, `rt_el` and the
codes by `pbind V`, checking each code's type `U` with `pcheck`. The
old names are notations at `pnone`, `int_ty M N1 I P S ob`, so the
soundness files' `Local Notation iT := (int_ty M N1 I P S ob)` lines
are unchanged; only the Examples of `CwFInterp` gained `V`, so three
call sites pass `pnone`. `CwFTermUnivCodes` gives `term_univ_codes`.
For (e3c4d2), make `CwFSound` to `CwFSoundSigma` and `CwFValueSigma`
sections that also take `V`, with `iT := (int_ty_u M N1 I P S ob V)`;
a definedness proof at the universe cases is `pbind` on `V`'s value,
and the Examples in `CwFInterp` section 4 show the shape
(`((tt; tt); idpath)`, since `pdef_pbind (pdef_pret U) (pdef_pret _)`
unifies the wrong way).

(e3c4d2) landed 2026-10-28: the seven files `CwFSound` to
`CwFSoundness` take `V` after `ob` and read `int_*_u … V`, so every
statement and `sound_*` lemma has `V` as an explicit argument after
`ob`; no proof changed. `CwFTermInterp` and `CwFTermInterpSub` pass
`pnone`. `CwFValueUniv` takes `U` and `hV : PDef V U` and gives
`pdef_ty_univ`, `pdef_ty_el`, `pdef_ty_el_inv`, `pdef_tm_cunit`,
`pdef_tm_cpi`, `pdef_tm_csig`, the forward ones by `pdef_pbind hV`
and `pdef_pcheck_along M _ _ idpath`. In `pdef_ty_el_inv`, destruct
`pdef_unique hV hU` (not `hU hV`, which eliminates the section's
`U`) and `(pdef_pcheck_inv M (z := z) hx)^`. For (e3c4d3), a sound
universe rule at `V` with value `U` is these values put into
`STyEq`/`STmEq`, as `sty_eq_univ` does; the `_sub` rules need the
substitution laws of `CwFUniverse` (`univ_ty_subst`, `univ_el_subst`)
and of the codes.

(e3c4d3) landed 2026-10-28: `CwFSoundUniv` (`tm_at_univ`, a term of
type `U` as a code; `pdef_tm_sub_univ`, `a[γ]` as `univ_subst`; the
rules of `U`, `El` and `N̂₁`) and `CwFSoundCodes`
(`pdef_sub_weak_el`, `γ⁺` at `t · El(a[γ])` as `univ_weaken`, by
transporting `pdef_sub_weak` along `univ_el_subst`; the rules of `Π̂`
and `Σ̂`), each in a section over `U` and `hV : PDef V U`.
`CwFSoundness`'s fixpoint is now `sound_ctx_u` … `sound_tm_u` at a
flag `u`, given `w : u = true -> {U & PDef V U}`; `sound_ctx` …
`sound_tm` are notations at `false` and `univ_at_false V`, so
`CwFTermInterp` is unchanged. `cwf_soundness` is at `false` and any
`V`; `cwf_soundness_univ U` at `true` and `pret U`.

(e3c4e) split 2026-10-28 into (e3c4e1) the maps on classes and the
strict morphism at either flag, (e3c4e2) that morphism at `true`
preserving the universe and the codes, (e3c4e3) agreement at members
closed under them, and (e3c4e4) uniqueness and initiality at `true`.
(e3c4e1) landed 2026-10-28: `CwFTermInterp`, `CwFTermInterpSub`,
`CwFTermInterpLaws` and `CwFTermMor` are sections over `V`, `u` and
`wu : u = true -> {U & PDef V U}`, as `CwFSoundness` is; the names the
files after them use end in `_u` (`int_tctx_u` … `term_cwf_mor_u`,
arguments `M N1 I P S ob V u wu`; `transport_pdef_ty_u` takes `V`
alone), and the old names are notations at `pnone`, `false` and
`univ_at_false pnone`, so `CwFTermMorUnitId` to `CwFTermContr` are
unchanged. `term_cwf_mor_univ U` is the morphism at `pret U` and
`true`. A section variable `u` or `wu` makes a local binder or
`as` name `u`/`w` an error (`u is already used`); three were renamed.
For (e3c4e2), the values `pdef_ty_univ`, `pdef_ty_el` and the code
values of `CwFValueUniv` at `hV := pdef_pret U`, compared by
`pdef_unique` with `pdef_int_tty_u` at the members of `tuniv`, `tel`
and the codes of `CwFTermUniv` and `CwFTermUnivCodes`, give the fields
of `PreservesUniv` and of `CwFMorUnivCodes`' predicates, as
`CwFTermMorUnitId` does for the unit.

(e3c4e2) landed 2026-10-28: `CwFTermMorUniv` (`term_cwf_mor_univ_ty`;
`int_tcode t`, the image of a code moved along it, with
`pdef_int_tcode`; `term_cwf_mor_univ_el`; `term_cwf_mor_pres_univ`,
whose `cm_code` is `int_tcode` by `idpath`; `term_cwf_mor_univ_unit`)
and `CwFTermMorUnivCodes` (`int_tctx_el`, the telescope of `Γ.El t`
as `int_tctx_ext_u` then `term_cwf_mor_univ_el`; `ap_sobj_code_ext`,
its `ap sobj` is `cm_code_ext_path`, by `ap_pp` and `ap_compose`, so
no set of objects is needed; `pdef_code_ext`;
`term_cwf_mor_univ_pi`, `term_cwf_mor_univ_sigma`). Each field is
`path_pair_hset` of `pdef_unique` at a member against the values of
`CwFValueUniv` at `pdef_pret U`. For (e3c4e3), `CwFTermAgree` to
`CwFTermAgreeSigma` state agreement over `TCtx` at `false`; as for
(e3c4c2), make them sections over `u` with the old names at `false`,
then add the universe cases at `true` from `CwFMorAgreeUniv` and
`CwFMorAgreeUnivCodes`.

(e3c4e3) landed 2026-10-28: `CwFTermAgree` to `CwFTermAgreeCtx` are
sections over `Context {u : Bool}`, with `u` implicit and fixed by the
morphisms `G1 G2 : CwFMor (term_cwf_u u) M`, so every call site is
unchanged and no notation at `false` is needed; three `intros` names
`u` in `CwFTermAgreeSub` became `r`. `CwFTermAgreeUniv`, at `true`
with `hv1 hv2 : PreservesUniv Gi term_univ_str V`, has
`agree_ty_at_univ`, `agree_ty_at_el` (from `Γ ⊢ a : U` and the code's
agreement), `agree_tm_at_cunit`, `agree_tm_at_cpi` and
`agree_tm_at_csig`, each by `pin_path` against `pin_tuniv`, `pin_tel`,
`pin_tcpi` or `pin_tcsig` and the lemma of `CwFMorAgreeUniv` or
`CwFMorAgreeUnivCodes`.

(e3c4e4) split 2026-10-28 into (e3c4e4a) uniqueness up to agreement
at either flag and (e3c4e4b) the morphism of (e3c4e1) at `true`
preserving the base, unit, identity, Π and Σ, then initiality at
`true`. (e3c4e4a) landed 2026-10-28: `CwFTermAgreeUniv` has the record
`AgreeUnivAt G1 G2` at either flag (`agu_univ`, `agu_el`, `agu_cunit`,
`agu_cpi`, `agu_csig`), `agree_univ_at_false` refuting its premise and
`agree_univ_at` building it at `true`. `CwFTermUnique` is a section
over `u` with the last hypothesis `hU : u = true -> AgreeUnivAt G1 G2`,
so `term_cwf_mor_agree` takes it last; each universe rule passes its
premise `e` to `hU`, and `me_cpi_sub`, `me_csig_sub` move the
agreement at `rt_sub rt_univ γ` to `rt_univ` with `agree_tm_at_conv`
and `te_univ_sub`. `CwFTermUniqueUniv` states `term_cwf_mor_agree_univ`
for a universe with codes `Uc : UnivCodesStr U P S`. For (e3c4e4b):
`CwFTermMorUnitId`, `CwFTermMorPi` and `CwFTermMorSigma` are still at
`false` through the notations `int_tty M N1 I P S ob` and
`term_cwf_mor M N1 I P S ob`; generalize them as (e3c4e1) did
`CwFTermMor` (sections over `V`, `u`, `wu`, names ending in `_u`, old
names as notations), then pass `term_cwf_mor_univ` with
`term_cwf_mor_pres_univ` and the code lemmas of `CwFTermMorUniv` and
`CwFTermMorUnivCodes` to `term_cwf_mor_agree_univ`, as
`CwFTermInitial` does at `false`.
(e3c4e4b) landed 2026-10-28: `CwFTermMorUnitId`, `CwFTermMorPi` and
`CwFTermMorSigma` are sections over `V`, `u`, `wu` (`term_cwf_mor_base_u`
to `term_cwf_mor_sigma_u`, and `transport_pdef_tm_u` over `V`), with the
old names as notations at `false` and `pnone`. `CwFTermInitialUniv`
collects the preservation at `true` as `PreservesTermUnivStr` (the five
structures and `PreservesTermUniv`, a Σ over `PreservesUniv` of the three
code preservations), with `term_cwf_mor_univ_preserves`, then
`term_cwf_mor_unique_univ`, `term_cwf_mor_univ_path` and
`term_cwf_univ_initial`, the contractibility, as `CwFTermContr` does at
`false`. Each preservation is a proposition by the instances of
`CwFMorPath`, `CwFMorUniv` and `CwFMorUnivCodes`.

**Checked against.** Castellan, Clairambault and Dybjer, arXiv
1904.00827v2, pp. 34–44 (text) and the rendered p. 43; Hofmann (1997),
pp. 40–41 (text); the statements typechecked at `05b6a89`.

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
   dependent version, which is the Π of the Kan fibrations hint.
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

## Cube categories and cubical sets

**Statements.**

- Buchholtz and Morehouse, "Varieties of cubical sets", arXiv
  1701.08189v2 (RAMiCS 2017), read in the PDF and source. Definition 2
  (p. 6): `C_(a,b)(T)` is the syntactic category of a theory `T` in the
  language `L_(a,b)` (structural rules `a`, operations `b`), and the
  canonical `C_(a,b)` takes `T` to be the theory of the interval
  `[0, 1]`. Proposition 2 (p. 6): for every language strictly smaller
  than the maximal one, that theory equals the theory of `2 = {0, 1}`.
  Definition 3 (p. 8): `[n]` represents a context of `n` variables, and
  its Yoneda image is the `n`-cube. The de Morgan and Boolean cube
  categories `C_dM` and `C_BA` (p. 8) are additional to the canonical
  ones; Cohen et al. use `C_dM`. Section 2.5 surveys the categories in
  turn.
- Angiuli, Brunerie, Coquand, Harper, Hou and Licata, "Syntax and
  models of Cartesian cubical type theory", MSCS 31(4) (2021), read in
  the published PDF. Pages 427–428: the Cartesian cube category is
  "the free finite product category on an interval object" with
  `0, 1 : 1 -> I`. Weakening, exchange and contraction of interval
  variables are the action of degeneracies, symmetries and diagonals.
  Page 462: hom-sets into `I` have decidable equality.
- Bezem, Coquand and Huber, TYPES 2013 (LIPIcs 26), p. 109,
  footnote 2: the finite sets with maps `I -> J + 2`, the Kleisli
  category of the monad `I + 2`, are Grothendieck's "smallest test
  category" (the Cartesian cubes).

**Route.**

1. A dimension term in `n` names is `Fin n + Bool`, a name or an
   endpoint. These form a relative monad on `SyntaxMonad`'s
   `fin_functor`: unit `inl`, bind substitution. All three laws hold
   by case analysis (checked: the scratch definition below closes them
   in three lines).
2. The Cartesian cube category is the opposite of that relative
   monad's Kleisli category. So `hom [m] [n]` is
   `Fin n -> Fin m + Bool`, the `n`-tuples of terms in `m` names, as in
   Buchholtz and Morehouse's syntactic category. Its laws come from
   `RelativeKleisli`.
3. Faces `x_k := e`, degeneracies and diagonals are explicit tuples.
   Prove the face–degeneracy law, `[0]` terminal, and
   `[m] × [n] = [m + n]` through `FinArith.equiv_fin_add`.
4. Cubical sets are `presheaf_precategory cart_cube`; the interval is
   `yoneda_obj cart_cube (cube 1)`, its endpoints the two constant
   terms, distinct since `inl` and `inr` differ. `□ⁿ` is the
   representable on `[n]`.
5. Variants. Any theory given as a relative monad on `Fin` gives a
   cube category in the same way (`cube_cat_of`). Connections use the
   free bounded distributive lattices on `Fin n`; Cohen et al.'s cubes
   use the free de Morgan algebras. Each needs a normal form with
   decidable equality.

**Lemmas in build order.**

```coq
Definition dim_term (n : nat) : HSet := Build_HSet (Fin n + Bool).
Definition dim_bind {m n : nat} (f : Fin m -> Fin n + Bool) (r : Fin m + Bool) : Fin n + Bool
  := match r with inl i => f i | inr b => inr b end.
Definition cube_relmonad : RelMonad fin_functor.       (* proved in the scratch file *)
Example cube_relmonad_ob (n : nat) : cube_relmonad n = dim_term n := idpath.
Definition cart_cube : PreCategory := opposite (rel_kleisli cube_relmonad).
Definition cube (n : nat) : cart_cube := rkl (C := scope_precategory) n.
Example cart_cube_hom (m n : nat) : hom (cube m) (cube n) = (Fin n -> Fin m + Bool) := idpath.
Global Instance decidablepaths_cube_hom (m n : nat) : DecidablePaths (hom (cube m) (cube n)).
Definition cube_face (n : nat) (k : Fin (S n)) (e : Bool) : hom (cube n) (cube (S n)).
Definition cube_degen (n : nat) (k : Fin (S n)) : hom (cube (S n)) (cube n).
Definition cube_diag (n : nat) : hom (cube (S n)) (cube (S (S n))).
Lemma cube_face_degen (n : nat) (k : Fin (S n)) (e : Bool)
  : cat_comp (cube_face n k e) (cube_degen n k) = cat_id (cube n).
Lemma isterminal_cube_zero : IsTerminal (cube 0).
Definition cube_binproduct (m n : nat) : BinProduct (cube m) (cube n).
Example cube_binproduct_ob (m n : nat) : bp_ob (cube_binproduct m n) = cube (m + n)%nat.
Definition cubical_set : PreCategory := presheaf_precategory cart_cube.
Definition cube_interval : Functor (opposite cart_cube) hset_precategory
  := yoneda_obj cart_cube (cube 1).
Definition interval_end (e : Bool) : NatTrans (terminal_presheaf cart_cube) cube_interval.
Lemma interval_end_ne : interval_end false <> interval_end true.
Definition cube_cat_of (T : RelMonad fin_functor) : PreCategory := opposite (rel_kleisli T).
Example cart_cube_of : cart_cube = cube_cat_of cube_relmonad := idpath.
Definition dlat_relmonad : RelMonad fin_functor.        (* connections *)
Definition dm_relmonad : RelMonad fin_functor.          (* Cohen et al.'s cubes *)
```

**Already in Quince.**

- `SyntaxMonad.scope_precategory` and `fin_functor`,
  `RelativeMonad.RelMonad`, and `RelativeKleisli.rel_kleisli` and `rkl`
  give step 2 with no new category laws.
- `Category.opposite`, `Presheaf.presheaf_precategory`,
  `terminal_presheaf`, `Yoneda.yoneda_obj`, `yoneda_mor` and
  `yoneda_fully_faithful`.
- `FinArith.equiv_fin_add` for products, and the kernel's
  `decidablepaths_fin` and `decidablepaths_sum` for dimension terms.
- `Hierarchy/DistributiveLattice`, `BoundedLattice` and
  `BooleanAlgebra` hold the classes that step 5's free algebras would
  instantiate.

**Obstacles.**

- `interval` is taken (`Topology/OrderTopology`), hence
  `cube_interval`.
- Decidable equality of `Fin n -> Fin m + Bool` is not found by
  instance search at `05b6a89` (checked). Prove it by induction on `n`
  under `Funext`. Kan fibrations need it for cofibrations.
- `Fin (S n)` reduces to `Fin n + Unit`, which the tuples above match
  on; write faces by that match, not through `fin_last`-style names,
  so that composites compute.
- `cart_cube` is the opposite of a Kleisli category, so `cat_comp f g`
  in it is substitution of `f` into `g`. State laws with
  `cart_cube_hom` in view to keep the orientation straight.
- The universal property (free finite-product category on a bipointed
  object) is a statement about all such categories. Leave it to a
  later sub-node; nothing downstream uses it.
- Free de Morgan algebras need a normal form, for example antichains
  of consistent literal sets. That is a combinatorial batch of its
  own.

**Split.** (a) dimension terms, the Cartesian cube category, faces,
degeneracies, diagonals, finite products, the interval: one batch
(landed 2026-10-29 as `TypeTheory/CartesianCube` and `CubicalSet`;
faces and degeneracies go through `fin_punch` and `fin_skip`, which
reduce only once `n` is a successor, so a law at a variable `n`
destructs it first; the decision on hom-sets is
`decidablepaths_fin_fun`, by induction, since the kernel's `Finite`
is outside the closed core and `Combinatorics/FiniteDecidable`'s does
not compute);
(b) the connections and de Morgan cube categories, with normal forms:
split 2026-10-29 into (b1), (b2) and (b3). (b1) landed 2026-10-29 as
`TypeTheory/MonotoneBool` and `DedekindCube`: by Proposition 2 the
lattice terms without reversal are represented by monotone functions
`(Fin n -> Bool) -> Bool`, a normal form whose relative monad laws
compute and whose equality decides by splitting on the last variable;
the functor from `cart_cube` is `Categories/RelativeKleisliMor` on a
morphism of relative monads. For (b2), the free de Morgan algebra on
`n` names is the free bounded distributive lattice on `n + n` names
(the names and their reversals), so the monotone functions in `n + n`
variables with reversal `f ↦ ¬ f (¬ v ∘ swap)` are a candidate
normal form. (b2) landed 2026-10-29 as `TypeTheory/DeMorganBool` and
`DeMorganCube`, on that reading, which Cohen et al., arXiv
1611.02108v1, section 3, p. 3 states: the variables are split into
two valuations, `v` of the names and `w` of their reversals, so that
reversal is `(v, w) ↦ ¬ t(¬ w, ¬ v)` and the substitution laws hold up
to `negb (negb b) = b`.
(b3) landed 2026-10-29 as `TypeTheory/LatticeTerm`, by Shannon's
expansion on the last name rather than the disjunctive normal form, since
it is a structural recursion on `n` that computes; (c) the universal property: one batch, optional;
landed 2026-10-29 as `Categories/ObjectPower` and `TypeTheory/CubeUniversal`. The
reading of `[n]` is the power `I^n = (… (1 × I) …) × I`, so `[1]` reads as
`1 × I`, not `I`, and the endpoint law is stated after the last projection.
Uniqueness is up to isomorphism, for functors sending each cube's projections to
a power of `G [1]`; deriving that from preservation of binary products needs
`[n + 1]` and `[S n]`, which are equal only propositionally, and is left out.

**Checked against.** Buchholtz and Morehouse, arXiv 1701.08189v2,
pp. 5–10 (source and text) and the rendered p. 6; Angiuli et al., MSCS
31(4), pp. 427–428, 461–462 (text) and the rendered p. 461; Bezem,
Coquand and Huber (2014), p. 109 (text). The statements typechecked at
`05b6a89`, and `cube_relmonad`'s laws were proved there.

## Kan fibrations of cubical sets

**Statements.**

- Bezem, Coquand and Huber, "A model of type theory in cubical sets",
  TYPES 2013 (LIPIcs 26, 2014), read in the published PDF. Section 5
  (pp. 112–113): open boxes and the uniform Kan condition, fillers
  commuting with substitution. Theorem 4 (p. 118): Kan structures are
  stable under substitution. Theorems 5 and 6 (pp. 118, 120): Π and Σ
  preserve them.
- Cohen, Coquand, Huber and Mörtberg, "Cubical type theory", TYPES 2015
  (LIPIcs 69, 2018), read in arXiv 1611.02108v1. Section 4.1 (p. 7):
  the face lattice. Definition 13 (p. 19): a composition structure, for
  `ρ ∈ Γ(I, i)`, a face `φ`, a partial element `u` of extent `φ` and a
  cap `a₀`, natural in `I` and equal to `u` where `φ = 1`. Theorem 14
  (p. 19): fibrant types form a cwf with Π, Σ and natural numbers.
- Orton and Pitts, "Axioms for modelling cubical type theory in a
  topos", LMCS 14(4:23) (2018), read in arXiv 1712.04864v4, which
  carries the journal's typesetting. Axioms
  ax1–ax9 (p. 4); Definitions 5.7 and 5.8 (p. 10), CCHM fibrations and
  their cwf; Theorems 5.11 and 5.12 (p. 12) for Σ and Π, 5.15 (p. 14)
  for paths. Theorem 8.2 (p. 27): a representable interval satisfies
  ax1 when the cube category is cosifted. Definition 8.3 (p. 28):
  `Ω_dec`, the decidable sieves.
- Angiuli et al., MSCS 31(4) (2021). Definition 1 (p. 431): diagonal
  Kan composition from `r` to `r'`; the result restricts to the tube
  on `α` and to the cap where `r = r'`. Theorem 2 (p. 461): for a
  finite-product category with `0 ≠ 1 : 1 -> I` and `Cof ⊆ Ω_dec`
  closed under `=_I`, `∨` and `∀`, there is a universe of such
  fibrations closed under Π, Σ, path and glue types. Propositions 1
  and 2 (p. 462): `Ω_dec` itself is closed when hom-sets into `I` have
  decidable equality.

**Route.**

1. Cofibrations. Over the Cartesian cubes, take `Ω_dec`
   (Proposition 2), so no face lattice is needed. Make a decidable
   sieve `Bool`-valued, so that sieves form a set without univalence.
   Define pullback along `h`, then `=` on dimension terms (decidable by
   the cube hint), `∨`, `∧` and `∀` over the last name. Prove their
   stability under pullback.
2. Composition structure. State Angiuli's Definition 1 externally,
   over representables, in `PresheafCwF`'s model. A line is
   `ρ : y[n+1] -> Γ`. A tube is a family of elements of `A` over
   `ρ ∘ f` for each `f` whose weakening lies in `φ`, compatible with
   restriction. A cap or a composite is a section of `A` over
   `ρ ∘ y⟨id, r⟩`. Taking `ρ` as a natural transformation rather than
   an element of `Γ(n+1)` makes the fibre types agree by conversion:
   `yoneda_inv` and `nattrans_comp` compute. The record then needs
   transports only in the cap law and in uniformity.
3. Stability under substitution (`kan_subst`), so that fibrant types
   form a presheaf, then the cwf of fibrant types (Orton and Pitts,
   Definition 5.8).
4. Π and Σ preserve Kan structures (Orton and Pitts, Theorems 5.11,
   5.12; Bezem et al., Theorems 5, 6). These need the presheaf
   model's Π- and Σ-structures (Hofmann 1997, section 4.2, p. 46),
   absent today; build them first as their own sub-node, as
   `CwFFamiliesPi` did for families.
5. Path types (Orton and Pitts, Theorem 5.15): the path type of `A`
   between `a` and `b` is the type of lines `I -> A` with fixed ends.
6. The axioms. ax2 is `interval_end_ne`; ax5–ax8 are the cofibration
   operations of step 1 with their pullback laws. ax1 holds by Orton
   and Pitts's Theorem 8.2 if the Cartesian cube category is cosifted.
   It is: "any category with finite products trivially has this
   property" (p. 27, read in the rendered PDF). Angiuli et al. (p. 433)
   replace the connection axioms ax3 and ax4 with the axiom that the
   diagonal `r = r'` is a cofibration, which step 1 provides.

**Lemmas in build order.**

```coq
(* over the cube hint's cart_cube, cube, dim_term, dim_bind; Psh := Functor (opposite cart_cube) hset_precategory *)
Record DSieve (c : cart_cube) := {
  ds_mem : forall d : cart_cube, hom d c -> Bool ;
  ds_closed : forall (d e : cart_cube) (g : hom e d) (f : hom d c),
    ds_mem d f = true -> ds_mem e (cat_comp g f) = true }.
Definition ds_holds {c d : cart_cube} (φ : DSieve c) (f : hom d c) : Type := ds_mem φ f = true.
Definition ds_pull {c d : cart_cube} (φ : DSieve c) (h : hom d c) : DSieve d.
Global Instance ishset_dsieve (c : cart_cube) : IsHSet (DSieve c).
Lemma ds_pull_id (c : cart_cube) : (fun φ : DSieve c => ds_pull φ (cat_id c)) = idmap.
Lemma ds_pull_comp (a b c : cart_cube) (f : hom b a) (g : hom c b)
  : (fun φ : DSieve a => ds_pull φ (cat_comp g f)) = (fun φ => ds_pull (ds_pull φ f) g).
Definition cof_psh : Psh
  := Build_Functor (opposite cart_cube) hset_precategory (fun c => Build_HSet (DSieve c))
       (fun a b h φ => ds_pull φ h) ds_pull_id ds_pull_comp.
Definition dim_subst {m n : nat} (r : dim_term n) (f : hom (cube m) (cube n)) : dim_term m
  := dim_bind f r.
Definition ds_eq {n : nat} (r r' : dim_term n) : DSieve (cube n).
Definition ds_or {c : cart_cube} (φ ψ : DSieve c) : DSieve c.
Definition ds_and {c : cart_cube} (φ ψ : DSieve c) : DSieve c.
Definition ds_forall {n : nat} (φ : DSieve (cube (S n))) : DSieve (cube n).
Lemma ds_pull_eq {k n : nat} (r r' : dim_term n) (h : hom (cube k) (cube n))
  : ds_pull (ds_eq r r') h = ds_eq (dim_subst r h) (dim_subst r' h).

Definition dim_inst (n : nat) (r : dim_term n) : hom (cube n) (cube (S n))
  := fun x : Fin (S n) => match x with inl i => inl i | inr _ => r end.
Definition cube_wk (n : nat) : hom (cube (S n)) (cube n) := fun i : Fin n => inl (inl i).
Definition cube_lift {k n : nat} (h : hom (cube k) (cube n)) : hom (cube (S k)) (cube (S n))
  := fun x : Fin (S n) => match x with
       | inl i => match h i with inl j => inl (inl j) | inr b => inr b end
       | inr _ => inl (inr tt) end.
Lemma dim_inst_wk (n : nat) (r : dim_term n)
  : cat_comp (dim_inst n r) (cube_wk n) = cat_id (cube n).
Lemma dim_inst_agree {m n : nat} (r r' : dim_term n) (g : hom (cube m) (cube n))
  (e : dim_subst r g = dim_subst r' g)
  : cat_comp g (dim_inst n r) = cat_comp g (dim_inst n r').

(* proposed shape; in a section over U El, Γ : Psh, A : CodePsh U El (elements Γ) *)
Definition Tube {n : nat} (ρ : NatTrans (yoneda_obj cart_cube (cube (S n))) Γ)
  (φ : DSieve (cube n)) : Type
  := {t : forall (m : cart_cube) (f : hom m (cube (S n))),
            ds_holds φ (cat_comp f (cube_wk n)) -> El (cpsh_ob A (m; ρ m f))
      & forall (m k : cart_cube) (g : hom k m) (f : hom m (cube (S n)))
          (h : ds_holds φ (cat_comp f (cube_wk n)))
          (h' : ds_holds φ (cat_comp (cat_comp g f) (cube_wk n))),
        cpsh_mor A ((g; (ap10 (nt_natural ρ g) f)^) : hom (m; ρ m f) (k; ρ k (cat_comp g f)))
          (t m f h) = t k (cat_comp g f) h'}.
Definition Cap {n : nat} (ρ : NatTrans (yoneda_obj cart_cube (cube (S n))) Γ) (r : dim_term n)
  : Type
  := PshTm U El cart_cube (yoneda_obj cart_cube (cube n))
       (psh_ty_mor U El cart_cube (nattrans_comp (yoneda_mor cart_cube (dim_inst n r)) ρ) A).
Definition Compat {n : nat} {ρ : NatTrans (yoneda_obj cart_cube (cube (S n))) Γ}
  {φ : DSieve (cube n)} (t : Tube ρ φ) {r : dim_term n} (b : Cap ρ r) : Type
  := forall (m : cart_cube) (g : hom m (cube n))
       (h : ds_holds φ (cat_comp (cat_comp g (dim_inst n r)) (cube_wk n))),
     b.1 (m; g) = t.1 m (cat_comp g (dim_inst n r)) h.
(* restriction along h : hom (cube k) (cube n), ρh := nattrans_comp (yoneda_mor cart_cube (cube_lift h)) ρ *)
Definition tube_restrict {φ : DSieve (cube n)} (t : Tube ρ φ) : Tube ρh (ds_pull φ h).
Definition cap_restrict {r : dim_term n} (b : Cap ρ r) : Cap ρh (dim_subst r h).
Definition compat_restrict {φ : DSieve (cube n)} (t : Tube ρ φ) {r : dim_term n}
  (b : Cap ρ r) (c : Compat t b) : Compat (tube_restrict t) (cap_restrict b).
Record KanStr := {
  kan_comp : forall (n : nat) (ρ : NatTrans (yoneda_obj cart_cube (cube (S n))) Γ)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube ρ φ) (b : Cap ρ r),
    Compat t b -> Cap ρ r' ;
  kan_comp_tube : forall n ρ r r' φ (t : Tube ρ φ) (b : Cap ρ r) (c : Compat t b),
    Compat t (kan_comp n ρ r r' φ t b c) ;
  kan_comp_cap : forall n ρ (r r' : dim_term n) φ (t : Tube ρ φ) (b : Cap ρ r)
    (c : Compat t b) (m : cart_cube) (g : hom m (cube n)) (e : dim_subst r g = dim_subst r' g),
    (kan_comp n ρ r r' φ t b c).1 (m; g)
    = transport (fun f => El (cpsh_ob A (m; ρ m f))) (dim_inst_agree r r' g e) (b.1 (m; g)) ;
  kan_comp_uniform : forall (k n : nat) (h : hom (cube k) (cube n)) ρ (r r' : dim_term n) φ
    (t : Tube ρ φ) (b : Cap ρ r) (c : Compat t b),
    kan_comp k _ (dim_subst r h) (dim_subst r' h) (ds_pull φ h) (tube_restrict h ρ t)
      (cap_restrict h ρ b) (compat_restrict h ρ t b c)
    = cap_restrict h ρ (kan_comp n ρ r r' φ t b c) }.

(* M := psh_cwf U El cart_cube; PSh := presheaf_precategory cart_cube *)
Global Instance ishset_kanstr (Γ : PSh) (A : cwf_ty M Γ) : IsHSet (KanStr U El Γ A).
Definition kan_subst {Γ Δ : PSh} (σ : NatTrans Δ Γ) (A : cwf_ty M Γ)
  : KanStr U El Γ A -> KanStr U El Δ (ty_subst (cwf_ty M) σ A).
Definition fib_cwf : CwF PSh.
(* given P : PiStr M and S : SigmaStr M, the absent sub-node of step 4 *)
Definition kan_pi {Γ : PSh} (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
  : KanStr U El Γ A -> KanStr U El (cwf_ext M Γ A) B -> KanStr U El Γ (pi_ty P A B).
Definition kan_sigma {Γ : PSh} (A : cwf_ty M Γ) (B : cwf_ty M (cwf_ext M Γ A))
  : KanStr U El Γ A -> KanStr U El (cwf_ext M Γ A) B -> KanStr U El Γ (sig_ty S A B).
```

**Already in Quince.**

- `PresheafTypes` (`CodePsh`, `cpsh_ob`, `cpsh_mor`, `codepsh_pre`,
  `psh_ty_mor`, `path_codepsh`), `PresheafTerms` (`PshTm`, `pshtm_pre`)
  and `PresheafCwF` (`psh_cwf`, `psh_pair`) are the model the
  structures live in.
- `Yoneda.yoneda_inv`, `yoneda_mor` (whose components compute to
  `cat_comp`, `yoneda_mor_component`) and
  `NaturalTransformation.nattrans_comp` make the fibres agree by
  conversion.
- `Elements.elements_on_nattrans` and `path_elem_mor` give the element
  morphisms in `Tube`.
- `CwFPi.PiStr`, `CwFSigma.SigmaStr` and `CwFMorphism` state step 4
  once the presheaf model has them.

**Obstacles.**

- Missing prerequisite. Row (e1) has "no type formers yet", and no
  row builds Π, Σ or path types in the presheaf model. Steps 4–5 need
  them; the corrected row names them.
- Every new type former in the presheaf model of codes needs a code
  in `U` for its fibres. Π over a presheaf needs a code for a set of
  natural families of elements; Glue needs one for a sum of cases.
  Without an inductive-recursive universe these enter as hypotheses on
  `(U, El)`, like `pic` in `CwFFamiliesPi`. Decide this once, in the Π
  sub-node, and record it.
- The record above has natural numbers inside indices (`cube (S n)`)
  and Booleans for cofibrations. `ds_holds` proofs are paths in `Bool`,
  hence propositions; quantify over them, never match on them.
- `cat_comp` in `cart_cube` is substitution, so `cat_comp f g`
  applies `f` after `g` as functions on names. The scratch file
  checked `Tube`'s element morphism with `(ap10 (nt_natural ρ g) f)^`;
  the inverse is needed.
- The Kan structure as stated quantifies over representables only, as
  Cohen et al.'s Definition 13 does. Orton and Pitts quantify over all
  paths in the internal language; Quince has no internal language of
  the presheaf topos, so the external form is the one to build.
- The "fibrant types as a model" clause needs `KanStr` to form a set
  (`ishset_kanstr`). It does: every field is data in sets or a path
  between such data.

**Split.** (a) cofibrations: decidable sieves, their operations and
stability (one batch; landed 2026-10-29 as `TypeTheory/CubeSieve`, the
sieves, pullback, `cof_psh`, `ds_top`, `ds_bot`, `ds_or`, `ds_and`, and
`CubeCofibration`, `ds_eq`, `cube_wk`, `cube_lift`, `dim_inst` and
`ds_forall` with `ds_holds_forall`; `dim_subst r f` is `dim_bind f r`
with `f : hom d (cube n)` for any object `d`, which is `cube (rkl_ob d)`
by record eta, and `dim_inst_wk` and `dim_inst_lift_wk` are proved
there for step 2); (b) Π and Σ in the presheaf model of codes,
with the code hypotheses, split 2026-10-29 into (b1) Σ (landed
2026-10-29 as `TypeTheory/PresheafLift`, `psh_ext_el`, `psh_lift`,
`cpsh_mor_ext_transport`, the computing weakening `psh_wk` with
`psh_weaken_eq`, and `psh_inst_val` with `psh_inst_val_eq`;
`PresheafSigma`, `psh_sig_ty` and `psh_sig_ty_subst`; and
`PresheafSigmaPair`, `psh_sig_str`, over hypotheses `sigc`, `El_sigc`
as in `CwFFamiliesSigma`) and (b2) Π (landed 2026-10-29 as
`TypeTheory/PresheafPiData`, `PresheafPi`, `PresheafPiSubst`,
`PresheafPiLam` and `PresheafPiStr`, `psh_pi_str`, over hypotheses
`pshpic` and `El_pshpic` as planned below; application is
`psh_pi_unlam_val`, the decoded term at `(id, x)`). For (b2): a code for the
Π-fibre at `(I, γ)` cannot depend on `Γ`, `A` and `B` directly, or
`pi_ty_subst` fails (the fibre at `σ γ` and the substituted one are
different codes). Index the hypothesis by the representable instead:
`pshpic I A' B' : U` for `A'` a type over `yoneda_obj K I` and `B'`
one over its comprehension, with `El (pshpic I A' B')` equivalent to
the terms of `B'` (Hofmann's `Π(σ, τ)_I(γ)`), and take the fibre at
`(I, γ)` at `A[ŷγ]`, `B[(ŷγ)⁺]`. Substitution is then `ap` of
`pshpic I` along a path of pairs from `σ ∘ ŷδ = ŷ(σ δ)`; the pair
path needs `ty_subst_comp` and a composition law for `psh_wk`. In the
proofs reach every path of codes or of elements of `El u` with
`path_ishprop`, as `transport_El_sigc` does. (c) `KanStr`, its stability, and the cwf of fibrant types,
split 2026-10-29 into (c1) (landed 2026-10-29 as `TypeTheory/KanFamily`,
partial families `PFam` on a sieve over a generalised element `GenEl`,
`PAgree`, `pfam_mono`, `pfam_restrict`; `KanStructure`, `Tube`, `Cap` on
the face sieve `cap_sieve n r` (`z = r`), `KanStr`, `ishset_kanstr`,
`path_kanstr`; and `KanSubst`, `kan_subst`) and (c2) the cwf of fibrant
types (landed 2026-10-29 as `TypeTheory/CwFStructured`, `str_cwf` and
`str_proj`, and `KanCwF`, `kan_psh` and `fib_cwf`, as planned below). (c1) departs from the record above in two ways: a line is a
generalised element with a separate naturality proof, not a
`NatTrans`, and the cap and the composite are families on the faces
`z = r` and `z = r'`, so the cap law is `PAgree b (kan_comp ...)` and no
statement has a transport. A family's naturality quantifies over every
path of points, so `kan_subst`'s composite is `K`'s along `σ ∘ x` with
the same values. For (c2): build a cwf from any cwf `M` and a functor
`P : Functor (elements (cwf_ty M)) hset_precategory` of structures on
types (types `{A & P (Γ; A)}`, terms and comprehension those of `M`),
then take `P (Γ; A) := KanStr A` with `kan_subst` moved along the path
of the morphism of elements; its functor laws are `path_kanstr` with
`transport_El_any`, since a transported composite has, at a point, the
value of the composite at the same point up to a path of codes; (d) Π and Σ preserve Kan structures, split 2026-10-29 into (d1) Σ
(landed 2026-10-29 as `TypeTheory/KanFill`, `pfam_repoint`,
`kan_comp_shift`, the filler `kan_fill` with `kan_fill_tube`,
`kan_fill_cap` and `kan_fill_uniform`, and `KanSigma`, `kan_sigma`) and
(d2) Π, split 2026-10-29 into (d2a) coercion (landed 2026-10-29 as
`TypeTheory/KanCoe`, the cap of a point `pt_cap` with `pt_cap_end` and
`pt_cap_restrict`, `kan_coe_fill` with `kan_coe_fill_face`,
`kan_coe_fill_end` and `kan_coe_fill_uniform`, and `kan_coe`) and (d2b)
the Π composite, split 2026-10-29 into (d2b1) the values (landed
2026-10-29 as `TypeTheory/KanPiApp`, values compared in the total space
by `elv`, `kan_comp_elv`, application at the identity `psh_pi_app` with
`psh_pi_app_restr` and `psh_pi_app_nat`, `pfam_app` and `pagree_app`; and
`KanPiValue`, `pi_value` for any problem over a line of `[k + 1]` and a
point over its end `z = r'`, `pi_value_congr`, `pi_value_restrict`,
`pi_value_tube`, `pi_value_cap` and `dim_inst_restrict`) and (d2b2)
the composite as a family of terms (landed 2026-10-29 as
`TypeTheory/KanPiTerm`, `pi_value_at` along `h` with
`pi_value_at_congr`, `pi_value_at_comp` and `pi_value_at_act`, and the
term `pi_term`; and `KanPi`, `pi_comp` with `pi_comp_tube`,
`pi_comp_cap`, `pi_comp_uniform`, and `kan_pi`). The filler is the composite from `r` to the line's own name
`z`: weaken the problem along `cube_wk n` (the line becomes
`genel_restrict (cube_lift (cube_wk n)) x`, whose last name `w` is the
direction), compose to `dim_last n`, restrict along the diagonal
`dim_inst (S n) (dim_last n)`, and move the values along the paths of
points `fill_point`. Paths of lines are pointwise paths of points in a
set, so composites along related problems are related by moving
values (`kan_comp_shift`), and every remaining equation is between two
moves of one value (`transport_point_any`). For (d2b), the Π
fibre at `(m, x f)` is a term over the representable `y m`, so the
composite at `f` on the face `z = r'` is, at each `g : k -> m` and
`a` over `x (g f)`: coerce `a` from `r'` over the line
`genel_restrict (cube_lift (g f · wk)) x` (`kan_coe_fill`, with `a`
moved to the end point, which equals `x (g f)` by `cap_face_factor`),
apply the tube's and the cap's terms to the coerced line, compose in
`B` from `r` to `r'` over `(line, coerced line)` and read the result at
the end, as Orton and Pitts's (5.21) does. Naturality in `(k, g, a)`
is `kan_coe_fill_uniform` with `kan_comp_uniform` for `B` and
`kan_comp_shift`; the term's values come from `PresheafPiData`'s
`PiTm` through `El_pshpic`. For (d2b2): at `f` in the face `z = r'` and
`(L, g, a)`, take `h := (g f) · wk`, the problem restricted along `h`
(`genel_restrict (cube_lift h) x`, `tube_restrict h t`, `cap_restrict h
b`), and `pi_value` at `a` moved to its end, which is `g f` by
`dim_inst_restrict` and `cap_face_factor`. The term's naturality in
`(L, g, a)` is `pi_value_restrict` followed by `pi_value_congr` (lines
equal by `cube_lift_comp` and `assoc`); the family's naturality in `f`
is `pi_value_congr` along `assoc`; the tube and cap laws are
`pi_value_tube` and `pi_value_cap` with `psh_pi_app_restr`; uniformity is
`pi_value_congr`. Make the term a value of `Π` with `El_pshpic^-1` and
compare terms with `path_pshtm`; declare the code hypotheses as
`KanPiValue` does; (e) path types, split 2026-10-29 into (e1) the type
former (landed 2026-10-29 as `TypeTheory/PresheafPath`: `line_el`, the
point weakened to `[c + 1]`, `line_at` and `line_end`, `line_el_mor`
with `line_end_mor`, the fibre `path_fib` and its code `path_code` over a
hypothesis `pathc`, `path_act`, `psh_path_ty s a0 a1` over any
`s : Δ -> Γ` and terms of `A[s]`, `psh_path_ty_subst`, and the instance
`psh_path_aa` over `Γ.A.A`) and (e2) its Kan structure, split 2026-10-29 into (e2a) the
join and the problem (landed 2026-10-29 as `TypeTheory/KanJoin`,
`pfam_join` with `pagree_join_l`, `pagree_join_r`, `pagree_join` and
`pagree_sym`; `KanPathRead`, `path_at`, `path_at_end`, `path_read`,
`pfam_term`, `path_end`, `pagree_end_read`, `pagree_ends`; and
`KanPathProblem`, `path_line`, `path_cof`, `path_ends`, `path_tube`,
`path_cap`, `path_agree`, `path_point` with `path_point_line`) and (e2b)
the composite and `kan_path` (landed 2026-10-29 as `TypeTheory/KanPathPoint`,
`path_point_comp`, `path_point_holds`, `path_point_tube`, `path_point_end`
and the moves `transport_term`, `transport_loop`, `cpsh_mor_idarrow`,
`path_at_transport`; `KanPathComp`, `path_comp_A`, `path_comp_line`,
`path_comp_end`, `path_comp_line_nat`, `path_comp`, `path_read_point`,
`path_comp_tube`, `path_comp_cap`; and `KanPath`, `path_tube_restrict`,
`path_cap_restrict`, `path_comp_uniform` and `kan_path`). For (e2): compose
in `A` at dimension `n + 1`, the names `(old, j, z)` of `[n + 2]` with the
path name `j` the penultimate one, over the line `s ∘ x` restricted along
`π := cube_lift (cube_wk n)` (which forgets `j`), from `dim_subst r
(cube_wk n)` to `dim_subst r' (cube_wk n)`, with the cofibration
`ds_or (ds_pull φ (cube_wk n)) (ds_or (j = 0) (j = 1))`. The tube joins
three families, so (e2) first needs the join of two agreeing families
on `ds_or`, by cases on `ds_mem`: on `φ` the tube's path at `g · π`
read at `line_at _ (g j)`, on `j = 0` and `j = 1` the terms `a0` and
`a1` at `x (g · π)`; they agree by the paths' end conditions. The
cap is the cap's path read the same way. The composite's path at `f`
in the face `z = r'` is its value at `cube_lift f` followed by the swap
of the last two names of `[n + 2]`, whose composite with `π` is
`cube_wk · f`, moved to `line_el`. Its ends are the tube's values on
`j = 0` and `j = 1`. For (e2b): the composite `kan_comp K (path_line x)
(isnaturalel_path_line s x xn) (dim_subst r (cube_wk n)) (dim_subst r'
(cube_wk n)) (path_cof φ) (path_tube ...) (path_cap ...) (path_agree ...)`
at `path_point f` lies over `s (x (cube_wk · f))` (`path_point_line`),
which `xn` and the naturality of `s` move to `(line_el (m; s (x f))).2`;
its ends are the composite at `path_point f` followed by
`⟨id, b⟩`, a map where `j = b`, so `kan_comp_tube` and `path_ends` give
`a0` and `a1`. The problem restricted along `h` is (e2a)'s problem
restricted along `cube_lift h` up to the line
(`cube_lift (cube_lift h) · π = π · cube_lift h`), so uniformity is
`kan_comp_uniform` with `kan_comp_shift`, as for Σ; (f) the Orton–Pitts axioms checked,
ax1 through cosiftedness (one batch; landed 2026-10-29 as
`TypeTheory/CubeAxioms`: `ds_complemented` and `ds_connected` for ax1,
proved directly by whether the identity is in the sieve, since
`y[n] × I` is `y[n + 1]`; `ds_faces_disjoint` for ax2; the family
`DFam`, `ds_dand`, `ds_holds_dand`, `ds_dand_total` and `ds_pull_dand`
for ax7; ax9 is left to the Glue row).

**Checked against.** Bezem, Coquand and Huber (2014), pp. 109–120
(text), Theorems 4–7 checked by `grep`; Cohen et al., arXiv 1611.02108v1, pp. 7, 19–21 (text) and the
rendered p. 21; Orton and Pitts (2018), pp. 4, 10–14, 27–28 (text) and
the rendered p. 10; Angiuli et al. (2021), pp. 427–431, 461–463 (text)
and the rendered p. 461. The statements typechecked at `05b6a89`.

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
  glueing; Definition 6.11 and Theorem 6.12 (p. 21) and Corollary 6.14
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

**Route.** The backlog's notes of 2026-10-20 apply: build the universe
on presheaves directly, as Hofmann and Streicher do, and record how
the first sub-node handles the groupoid of small sets.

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
   The full axiom needs path types (Kan fibrations hint, step 5) and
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

- The backlog's two notes (2026-10-20) bind this row. Licata et al.'s
  Theorem 3.1 rules out an internal universe, so build on presheaves
  directly. The groupoid of small sets is avoided by working with
  codes. The cost is that every type former needs codes in `U`; record
  that decision in the first sub-node, as the notes ask.
- `hs_mor` composes `codepsh_pre` along `elements_on_nattrans`, whose
  functor laws hold only up to `path_codepsh`. `hs_mor_id` and
  `hs_mor_comp` are therefore real lemmas. `PresheafTypes.psh_ty`
  proves the same two laws for the presheaf of types; reuse that
  proof's pattern. The pitfalls entry of 2026-10-21 on transport
  lemmas whose path comes from `path_codepsh` (`PresheafTerms`)
  applies: match the goal for the path rather than `refine`.
- Strict Glue needs `φ` decidable at each stage. The `Bool`-valued
  sieves of the Kan fibrations hint give that by `if`. Orton and
  Pitts's ax9 (Theorem 8.4) is the same fact for `Ω_dec`.
- Cohen et al.'s universe assumes a Grothendieck universe of small
  sets in set theory. Here it is `(U₀, El₀)` inside `(U, El)`, with
  `uu` and `e_uu` hypotheses. `KanStr U₀ El₀` must form a set
  (`ishset_kanstr`) for `fib_univ_ob` to be an `HSet`.
- Univalence in the full sense needs path types and equivalences
  inside the model. `ua_line` is the part statable before them.

**Split.** (a) the Hofmann–Streicher lifting for codes:
`hs_presheaf`, `hs_classify`, `hs_univ`, and the recorded decision
(one batch); (b) restricted contexts and semantic glueing with
strictness (one batch); (c) the equivalence structure and composition
for Glue (two batches); (d) the fibrant universe and its Kan structure
(one or two batches); (e) `ua_line` and transport along it (one
batch); (f) the univalence axiom, after path types (one batch).

**Checked against.** Hofmann and Streicher (1997), p. 2 (text);
Cohen et al., arXiv 1611.02108v1, pp. 16, 20–21 (text) and the
rendered p. 21; Orton and Pitts (2018), pp. 19–28 (text); Licata et
al., arXiv 1801.07664v4, pp. 22:7, 22:11–22:13 (text) and the rendered
p. 22:11. Step 1's handling of the groupoid of small sets is this
hint's suggestion. The statements typechecked at `05b6a89`.
