# Hints: 19. Categorical logic and proof theory

Hints for the absent original nodes of section 19 of the
[concept map](../concept-map/19-logic.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`. `theories/Logic/` does not exist at that
commit, so every definition marked "proposed" is a shape for the first
batch to adopt or change, typechecked over Quince's hierarchy. Since
2026-10-30 the first node, propositional and first-order logic, is in
`theories/Logic/` (`Syntax`, `NaturalDeduction`, `SequentG3`,
`HeytingSemantics`, `Lindenbaum`, `Fragments` for `qfree` and
`neg_fragment`, and `ContextIncl` for `ctx_incl` and its laws), and its
hint is deleted; where a hint below proposes `FolSig`, `form`,
`sfsubst`, `nd`, `g3i`, `prop_sig`, `heval`, `qfree`, `neg_fragment` or
`ctx_incl`, those files' declarations are the ones to use.

The hints share one design choice, made in `Logic/Syntax`: formulas use
well-scoped de Bruijn syntax, indexed by the number of free variables,
and terms are section 17's `TypeTheory/Binding` terms over a signature
whose operations bind nothing, so renaming and substitution of terms
and their laws are reused, not re-proved. The texts this file follows
(Forster, Kirst and Wehr; Herbelin and Lee; Kirst and Peters) use
unscoped indices, where a fresh variable always exists. Where a proof
in those texts needs freshness, the hint says how the scoped version
replaces it.

## Propositional and first-order logic (b2)

Complete Heyting algebras on a preorder. The section "Propositional and first-order logic" has
no hint in this file: its hint was deleted when the first node landed.
This hint and the next start it again, before "Cut elimination".

Ready now: (b) is present (`Logic/HeytingPreorder`, `Logic/Lindenbaum`).
The row is a definition and three one-line consequences.

**Statements.**

- F1. FKW, Definition 66, p. 23. A Heyting algebra is a preorder
  `(H, ≤)` with `0`, `⊓`, `⊔`, `⇒` such that `0 ≤ x`;
  `z ⊓ x ≤ y ↔ z ≤ x ⇒ y`; `z ≤ x ∧ z ≤ y ↔ z ≤ x ⊓ y`;
  `x ≤ z ∧ y ≤ z ↔ x ⊔ y ≤ z`. It is complete if there is
  `⨅ : (H → ℙ) → H` with `(∀ y ∈ P. x ≤ y) ↔ x ≤ ⨅ P`.
- F2. Same paragraph: `⨆ P := ⨅ (λx. ∀ y ∈ P. y ≤ x)` satisfies
  `(∀ y ∈ P. y ≤ x) ↔ ⨆ P ≤ x`.
- F3. FKW p. 23, next paragraph: `⨅_i F i := ⨅ (λx. ∃i. x = F i)` and
  `⨆_i F i := ⨆ (λx. ∃i. x = F i)`; equations hold only up to
  `x ≡ y := x ≤ y ∧ y ≤ x`.

**Route.**

1. Extend Quince's `IsHeytingPreorder` with the meet of a predicate (F1).
   Quince's class has a top, which FKW's lacks; keep it, since
   `Logic/Lindenbaum` supplies `⊥ → ⊥`.
2. F2: `x` is an upper bound of `P` iff `x` lies in the predicate of upper
   bounds, so `⨆ P ≤ x` by the meet's lower-bound property, and conversely
   each `y ∈ P` is below every upper bound, hence below their meet.
3. F3: unfold to F1 and F2 through the image predicate, using
   `hexists` for "∃i".

**Lemmas in build order.**

1. The class (F1); a predicate's meet is a lower bound.

```coq
Class IsCompleteHeytingPreorder (H : Type) `{Le H, Meet H, Join H, Top H, Bot H}
  (imp : H -> H -> H) (pinf : (H -> HProp) -> H) := {
  chp_heyting :: IsHeytingPreorder H imp ;
  chp_pinf : forall (P : H -> HProp) (x : H), (forall y, P y -> x ≤ y) <-> x ≤ pinf P }.

Lemma chp_pinf_lower (P : L -> HProp) (y : L) (p : P y) : pinf P ≤ y.
```

2. Joins from meets (F2).

```coq
Definition chp_ub (P : L -> HProp) (x : L) : HProp
  := Build_HProp (forall y, P y -> y ≤ x).
Definition psup (P : L -> HProp) : L := pinf (chp_ub P).
Theorem psup_spec (P : L -> HProp) (x : L) : (forall y, P y -> y ≤ x) <-> psup P ≤ x.
```

3. Families (F3).

```coq
Definition chp_image {I : Type} (F : I -> L) (x : L) : HProp
  := Build_HProp (hexists (fun i => x = F i)).
Definition finf {I : Type} (F : I -> L) : L := pinf (chp_image F).
Definition fsup {I : Type} (F : I -> L) : L := psup (chp_image F).
Theorem finf_spec {I : Type} (F : I -> L) (x : L) : (forall i, x ≤ F i) <-> x ≤ finf F.
Theorem fsup_spec {I : Type} (F : I -> L) (x : L) : (forall i, F i ≤ x) <-> fsup F ≤ x.
```

4. Instances. The one-point preorder, with a real proof
   (`repeat constructor; intros; try exact _; try exact tt.`):

```coq
Example iscompleteheytingpreorder_unit
  : IsCompleteHeytingPreorder Unit (fun _ _ => tt) (fun _ => tt).
```

   `HProp` under `PropResizing`, the meet of `P` being "every member of `P`
   holds", resized:

```coq
Definition hprop_pinf `{Funext} `{PropResizing} (P : HProp -> HProp) : HProp
  := let s := issmall_hprop (forall Q : HProp, P Q -> Q) _ in
     @Build_HProp (smalltype _ (IsSmall := s))
       (istrunc_equiv_istrunc _ (equiv_smalltype _)^-1).
Theorem hprop_pinf_spec (P : HProp -> HProp) (x : HProp)
  : (forall y, P y -> x ≤ y) <-> x ≤ hprop_pinf P.
```

**Already in Quince.** `Logic/HeytingPreorder`: `IsHeytingPreorder`
(fields `hpo_*`, with `hpo_imp_intro`, `hpo_imp_elim`).
`OrderTheory/PreorderLattice`: `IsLatticePreorder`; `OrderTheory/PreorderHeyting`:
`lp_imp_quot`, `isbooleanalgebra_lp_quot`; its header records that FKW
call a Heyting algebra Boolean when `(x ⇒ y) ⇒ x ≤ x` (p. 25).
`Hierarchy/CompleteLattice`: `IsCompleteLattice`, set-level, with `Sup`
over families indexed by a parameter universe. `Logic/Lindenbaum`:
`nd_le`, `islatticepreorder_nd`. The names proposed here were checked with
`git grep -w` at `f34319d0`: none occurs.

**Obstacles.**

- Universes (`pitfalls.md`, Universes). FKW's `ℙ` is Coq's impredicative
  `Prop`, so the meet of a predicate on `H` is unproblematic there. In
  Quince the meet of a predicate on a type of predicates does not land
  among those predicates: a `Fail` check records that
  `fun P x => Build_HProp (forall S : X -> HProp, P S -> S x)` cannot have
  type `let T := X -> HProp in (T -> HProp) -> T` (universe inconsistency),
  and that the resized version typechecks. So F1 as the row states it
  makes the MacNeille completion in (b3) depend on `PropResizing`.
- Predicative alternative, for the planner and not a rewording: (b3) uses
  only meets and joins of families indexed by closed terms, and finite
  meets of contexts. A class with family meets and joins over a parameter
  universe, as `IsCompleteLattice` has, would make the completion work
  without resizing, because the intersection of a family of down-complete
  sets indexed by a small type stays in the same universe. This is
  inference; it was not typechecked.
- `Le` is a `Type`-valued relation, but Quince's `IsPreOrder`
  (`Hierarchy/Orders`) has the field `preorder_mere : forall x y,
  IsHProp (x ≤ y)`, reached through `hpo_preorder`. That instance is what
  lets `Build_HProp` accept `chp_ub`'s body under `Funext`.

**Split.** None; one session.

**Checked against.** FKW, p. 23 (rendered pages). FKW is Forster, Kirst and
Wehr, arXiv 2006.04399v2, whose printed pages equal the PDF's; Kirst and
Peters' page 30:N and Kirst and Hermes' page 23:N are PDF page N. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Propositional and first-order logic (b3)

Algebraic semantics and completeness through the MacNeille completion.

Ready after (b2). The row's locator, "Definition 69 to Theorem 79
(pp. 24-26)", omits two results it needs: Lemma 67 (p. 23), used in
Fact 70's proof, and Fact 68, the MacNeille completion (pp. 23-24).

**Statements.**

- F1. FKW, Definition 69, p. 24. For a complete Heyting algebra `H` and an
  interpretation of atoms `∀P. T^|P| → H`: `[[⊥]] := 0`, `[[φ ∧ ψ]] :=
  [[φ]] ⊓ [[ψ]]`, `[[φ → ψ]] := [[φ]] ⇒ [[ψ]]`, `[[φ ∨ ψ]] := [[φ]] ⊔ [[ψ]]`,
  `[[∀φ]] := ⨅_t [[φ[t]]]`, `[[∃φ]] := ⨆_t [[φ[t]]]`, `t` over terms;
  `[[Γ]] := ⨅ λx. ∃φ ∈ Γ. x = [[φ]]`; `φ` is valid in `H` when
  `x ≤ [[φ]]` for all `x`.
- F2. Fact 70, p. 24: `Γ ⊢ φ` implies `∀σ. [[Γ[σ]]] ≤ [[φ[σ]]]` in every
  complete Heyting algebra; Corollary 71, p. 25. Fact 75, p. 25: `Γ ⊢c φ`
  implies `[[Γ]] ≤ [[φ]]` in every complete Boolean algebra, Boolean
  meaning `(x ⇒ y) ⇒ x ≤ x` (p. 25).
- F3. Lemma 67, p. 23: `x ⊓ (y ⊔ z) ≡ (x ⊓ y) ⊔ (x ⊓ z)`, and in a complete
  algebra `x ⊓ ⨆_i F ≡ ⨆_i (λi. x ⊓ F i)`.
- F4. Fact 68, pp. 23-24: every Heyting algebra `H` embeds in a complete
  one `H_c` by `f` with `x ≤ y ↔ f x ≤_c f y`, preserving `0`, `⇒`, `⊓`,
  `⊔` up to `≡`. The proof (p. 24): `L X := λx. ∀y ∈ X. x ≤ y`,
  `U X := λx. ∀y ∈ X. y ≤ x`; `H_c := ΣX. L (U X) ⊆ X` under `⊆`;
  `⨅_c P := ⋂ P`, `0_c := 0⇓`, `X ⊓_c Y := X ∩ Y`,
  `X ⊔_c Y := L (U (X ∪ Y))`, `X ⇒_c Y := λx. ∀y ∈ X. x ⊓ y ∈ Y`;
  `f x := x⇓`.
- F5. Fact 72, p. 25, and Fact 76, p. 26: formulas under `φ ⊢ ψ` (for
  Fact 76, any `⊢i` with the rules of intuitionistic ND, weakening and
  Lemma 4's fresh-variable equivalences, p. 26) form a Heyting algebra.
- F6. Lemma 73, p. 25: in the completion of the Lindenbaum algebra, with
  `[[P t⃗]] := (P t⃗)⇓`, `[[φ]] ≡ φ⇓`. Lemma 77, p. 26, the same for `⊢i`.
- F7. Lemma 78, p. 26 (no proof given): the MacNeille completion of a
  Boolean algebra is Boolean.
- F8. Theorem 74, p. 25: valid in every complete Heyting algebra implies
  `⊢ φ`. Theorem 79, p. 26: valid in every complete Boolean algebra
  implies `⊢c φ`.

**Route.**

1. Evaluate over closed terms of an arbitrary signature `S`, with an
   environment `σ : Fin n → term S 0`, so `[[φ[σ]]]` is `aeval φ σ` and
   the size recursion of F1 becomes structural recursion. A completeness
   proof uses `S := hsig Sg`, whose closed terms play the role of FKW's
   terms with free variables (FKW's variables become Henkin constants).
2. Soundness (F2) by induction on `nd`. Disjunction and existential
   elimination use F3; `nd_peirce` uses the Boolean inequality.
3. The MacNeille completion (F4) of any Heyting preorder whose order is
   propositional, with `⨅_c` the resized intersection (see Obstacles).
   Down-complete sets are down-closed and contain `0`.
4. Lemma 78 (F7), by this argument, written here because FKW give none:
   let `z ∈ (X ⇒_c Y) ⇒_c X` and `u ∈ U X`; to get `z ∈ X` it suffices
   that `z ≤ u`. Then `¬u := u ⇒ 0` lies in `X ⇒_c Y`: for `y ∈ X`,
   `¬u ⊓ y ≤ ¬u ⊓ u ≤ 0`, and `0 ∈ Y` and `Y` is down-closed. So
   `z ⊓ ¬u ∈ X`, hence `z ⊓ ¬u ≤ u`, so `z ≤ ¬u ⇒ u = (u ⇒ 0) ⇒ u ≤ u` by
   the Boolean inequality with `y := 0`. The argument is constructive.
5. The Lindenbaum preorder (F5) on closed formulas of `hsig Sg` under
   `nd_le m 0`; Peirce's inequality in the classical mode.
6. Lemma 73 (F6) by induction on `φ`, generalising over `σ`. The `∀`
   case: from `ψ ⊢ φ[c; σ]` for a constant `c` fresh for `ψ` and `φ[σ]`,
   `nd_gen_const` gives `ψ ⊢ ∀φ[σ]`; take `c` above `fcmax` of both. The
   `∃` case uses existential elimination with a fresh constant, the dual
   of `nd_gen_const`, which a session derives from `nd_exE` and
   `nd_fcsub`.
7. Completeness (F8): instantiate validity at the completion with
   `syn_iota`; `⊤⇓ ≤ [[φ]] ≤ φ⇓` gives `⊤ ⊢ φ` over `hsig Sg` at scope 0,
   and `nd_unhenkin` returns it to `Sg` one scope up, the form all of
   Quince's completeness results take, since scope 0 admits empty
   domains.

**Lemmas in build order.**

1. Evaluation (F1), with `ι` the interpretation of atoms.

```coq
Fixpoint aeval {n : nat} (φ : form Sg n) : (Fin n -> term Sg 0) -> L
  := match φ with
     | @fbot _ _ => fun σ => ⊥
     | @fatom _ _ P ts => fun σ => ι P (fun i => subst (ts i) σ)
     | @fimp _ _ φ ψ => fun σ => imp (aeval φ σ) (aeval ψ σ)
     | @fand _ _ φ ψ => fun σ => aeval φ σ ⊓ aeval ψ σ
     | @forr _ _ φ ψ => fun σ => aeval φ σ ⊔ aeval ψ σ
     | @fall _ _ φ => fun σ => finf (pinf := pinf) (fun t : term Sg 0 => aeval φ (fin_snoc σ t))
     | @fex _ _ φ => fun σ => fsup (pinf := pinf) (fun t : term Sg 0 => aeval φ (fin_snoc σ t))
     end.

Example aeval_fbot (σ : Fin 0 -> term Sg 0) : aeval fbot σ = ⊥ := idpath.

Lemma aeval_fsubst {m : nat} (φ : form Sg m) {n : nat} (τ : Fin m -> term Sg n)
  (σ : Fin n -> term Sg 0) : aeval (fsubst φ τ) σ = aeval φ (fun i => subst (τ i) σ).

Fixpoint actx {n : nat} (Γ : list (form Sg n)) (σ : Fin n -> term Sg 0) : L
  := match Γ with nil => ⊤ | φ :: Γ => aeval φ σ ⊓ actx Γ σ end.

Definition AValid (φ : form Sg 0) : Type := forall (x : L) (σ : Fin 0 -> term Sg 0), x ≤ aeval φ σ.
```

   `actx` folds finite meets; FKW's `[[Γ]]` is the predicate meet of the
   members, equivalent up to `≡`.

2. Soundness (F2), with F3 as its first sublemmas.

```coq
Theorem aeval_sound {m : ndmode} {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
  (d : nd m Γ φ) (hb : m = clas -> forall x y : L, imp (imp x y) x ≤ x)
  (σ : Fin n -> term Sg 0) : actx Γ σ ≤ aeval φ σ.
```

3. The Lindenbaum preorder (F5), as local instances `le_lind := nd_le m 0`,
   `fand`, `forr`, `fimp fbot fbot`, `fbot` on `form (hsig Sg) 0`.

```coq
Lemma isheytingpreorder_lind : IsHeytingPreorder (form (hsig Sg) 0) fimp.
Lemma lind_peirce (hm : m = clas) (φ ψ : form (hsig Sg) 0) : fimp (fimp φ ψ) φ ≤ φ.
```

4. The completion (F4), over a Heyting preorder `X`, with
   `hle : forall x y, IsHProp (x ≤ y)` passed explicitly. The argument is
   redundant, since `preorder_mere` (`Hierarchy/Orders`) supplies it
   through `hpo_preorder`; a session can drop it.

```coq
Definition mn_lower (S : X -> HProp) (x : X) : HProp := Build_HProp (forall y, S y -> x ≤ y).
Definition mn_upper (S : X -> HProp) (x : X) : HProp := Build_HProp (forall y, S y -> y ≤ x).
Definition macneille : Type := {S : X -> HProp & forall x, mn_lower (mn_upper S) x -> S x}.
Definition mn_le (S T : macneille) : Type := forall x, S.1 x -> T.1 x.
Definition mn_emb (x : X) : macneille.
Lemma mn_emb_le (x y : X) : x ≤ y <-> mn_le (mn_emb x) (mn_emb y).
Definition mn_bot : macneille := mn_emb ⊥.
Definition mn_meet (S T : macneille) : macneille.
Definition mn_join (S T : macneille) : macneille.
Definition mn_imp (S T : macneille) : macneille.
Lemma mn_emb_imp (x y : X)
  : mn_le (mn_emb (imp x y)) (mn_imp (mn_emb x) (mn_emb y))
    * mn_le (mn_imp (mn_emb x) (mn_emb y)) (mn_emb (imp x y)).
Lemma mn_emb_join (x y : X)
  : mn_le (mn_emb (x ⊔ y)) (mn_join (mn_emb x) (mn_emb y))
    * mn_le (mn_join (mn_emb x) (mn_emb y)) (mn_emb (x ⊔ y)).
```

   A session adds `mn_emb_meet` and `mn_emb_bot` in the same form.

5. The meet, under `PropResizing`.

```coq
Definition mn_pinf (P : macneille -> HProp) : macneille.
Lemma mn_pinf_spec (P : macneille -> HProp) (S : macneille)
  : (forall T, P T -> mn_le S T) <-> mn_le S (mn_pinf P).
```

6. Lemma 78 (F7), by Route step 4.

```coq
Theorem macneille_boolean (hb : forall x y : X, imp (imp x y) x ≤ x) (S T : macneille)
  : mn_le (mn_imp (mn_imp S T) S) S.
```

7. The completion of the Lindenbaum preorder is a complete Heyting
   preorder; the syntactic interpretation.

```coq
Lemma ishprop_nd_le : is_mere_relation F (nd_le m 0).
Proof. intros φ ψ. exact _. Qed.

Local Instance iscompleteheytingpreorder_lm
  : IsCompleteHeytingPreorder LM (mn_imp (imp := fimp) ishprop_nd_le)
      (mn_pinf (imp := fimp) ishprop_nd_le).

Definition syn_iota (P : fol_pred (hsig Sg)) (ts : Fin (fol_pred_arity P) -> term (hsig Sg) 0)
  : LM := mn_emb ishprop_nd_le (fatom P ts).
```

8. Lemma 73 and Lemma 77 (F6), by Route step 6.

```coq
Theorem aeval_syn {n : nat} (φ : form (hsig Sg) n) (σ : Fin n -> term (hsig Sg) 0)
  : (aeval (imp := mn_imp (imp := fimp) ishprop_nd_le)
       (pinf := mn_pinf (imp := fimp) ishprop_nd_le) syn_iota φ σ
       ≤ mn_emb (imp := fimp) ishprop_nd_le (fsubst φ σ))
    * (mn_emb (imp := fimp) ishprop_nd_le (fsubst φ σ)
         ≤ aeval (imp := mn_imp (imp := fimp) ishprop_nd_le)
             (pinf := mn_pinf (imp := fimp) ishprop_nd_le) syn_iota φ σ).
```

9. Theorems 74 and 79 (F8): `b := Empty` for `m := intu`, `b := Unit` for
   `m := clas`.

```coq
Definition AValidAll `{Funext} {Sg : FolSig} (boolean : Type) (φ : form Sg 0) : Type
  := forall (L : Type) `(Le L, Meet L, Join L, Top L, Bot L)
       (imp : L -> L -> L) (pinf : (L -> HProp) -> L) `(!IsCompleteHeytingPreorder L imp pinf),
       (boolean -> forall x y : L, imp (imp x y) x ≤ x) ->
       forall ι : forall P : fol_pred Sg, (Fin (fol_pred_arity P) -> term Sg 0) -> L,
       AValid (imp := imp) (pinf := pinf) ι φ.

Theorem avalid_complete `{Funext} `{PropResizing} {Sg : FolSig} (m : ndmode) (b : Type)
  (hb : m = clas -> b) (φ : form Sg 0) (v : AValidAll b (femb φ))
  : merely (nd m nil (fshift φ)).
```

**Already in Quince.** `Logic/Lindenbaum`: `nd_le`,
`islatticepreorder_nd`, `nd_imp_intro`, `nd_imp_elim`, `nd_distr`; its
`heyting_complete` and `boolean_complete` are the quantifier-free cases,
and its header says the paper's first-order case completes the preorder
(Fact 68). `Logic/HeytingSemantics`: `heval`, `nd_sound` (propositional,
quantifiers read as their bodies). `Logic/NaturalDeduction`: `nd_peirce`,
`nd_exE`. `Logic/HenkinSig`: `hsig`, `hconst`, `fcsub`. `Logic/HenkinNd`:
`femb`, `nd_fcsub`, `nd_gen_const`, `nd_unhenkin`. `Logic/HenkinEnum`:
`fcmax`. `Hierarchy/FinSnoc`: `fin_snoc`.

**Obstacles.**

- Universes (`pitfalls.md`, Universes). The completion's meet needs
  `PropResizing` (see (b2)); `mn_pinf` takes it, and so does
  `avalid_complete`. Without resizing, Theorem 74 needs the family form of
  completeness described under (b2).
- Freshness. FKW use Lemma 4 for a fresh variable (p. 25); here a constant
  above `fcmax` is fresh, and `nd_gen_const` needs `AllBound c Γ` and
  `fbound c φ`, so Lemma 73 is stated on single-formula contexts, as
  `nd_le` has.
- Implicit arguments: `finf`, `fsup` and the `mn_*` operations do not
  infer `pinf` or `imp`; pass `(pinf := pinf)` and
  `(imp := fimp)` by name.
- With `Funext` named `H`, a carrier also named `H` clashes
  ("H already exists"), so name the carrier `L`.

**Split.**

- (b3x1) Evaluation, `aeval_fsubst`, Lemma 67, soundness (Lemmas 1-2).
  FKW Definition 69, p. 24; Lemma 67, p. 23; Fact 70, p. 24;
  Corollary 71 and Fact 75, p. 25.
- (b3x2) The MacNeille completion and Lemma 78 (Lemmas 4-6). FKW Fact 68,
  pp. 23-24; Lemma 78, p. 26.
- (b3x3) The Lindenbaum preorder of closed `hsig` formulas and Lemma 73
  (Lemmas 3, 7, 8). FKW Fact 72, Lemma 73, p. 25; Fact 76, Lemma 77,
  p. 26.
- (b3x4) Theorems 74 and 79 (Lemma 9). FKW pp. 25-26.

**Faults in the source.** Lemma 77 (p. 26, rendered) reads "the set of all
`ψ` with `φ ⊢i ψ`", the up-set of `φ`; Lemma 73 (p. 25), which it
generalises, has `ψ ⊢ φ`, and only the down-set `φ⇓` is an element of the
completion. Lemma 77 should read `ψ ⊢i φ`.

**Checked against.** FKW, pp. 23, 26 (rendered pages), pp. 24–25 (page
text). FKW is Forster, Kirst and Wehr, arXiv 2006.04399v2, whose printed
pages equal the PDF's; Kirst and Peters' page 30:N and Kirst and Hermes'
page 23:N are PDF page N. The Quince declarations named were found by `git
grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Cut elimination

**Landed (a), 2026-10-30.** `Logic/G3Structural` has `g3i_weaken`,
`g3i_contract`, `g3i_subst`, `g3i_shift` and `g3i_inst`, and
`Logic/CutAdmissible` has `g3i_cut` and `nd_g3i`, with route steps 1-5 below done another way: there is no
`g3i_height` and no `fsize`. Cut is by induction on `form_shape` of
the cut formula (`shape_fsubst` keeps it under substitution), then on
the left derivation, then on the right one, carrying the left rule's
premises (`rdata`) instead of the derivation. `g3i_bot_r` is
`g3i_cut d (g3_botL (inlist_here _ _))`.

**Landed (b), 2026-10-30.** `Logic/G3Properties`: `g3i_atoms_rdata`
(from atomic hypotheses a derivation ends in a right rule) gives
`g3i_consistent`, `g3i_disjunction`, `g3i_existence` (at any scope, not
only 0) and `g3i_no_lem`; `SubformulaClosed` (a record for the hint's
`sf_closed`), `g3i_all`, `g3i_subformula`.

**Landed (c), 2026-10-30.** `Logic/NormalDeduction`: `nf_up` and
`ne_down` as below, proved over by mutual `Fixpoint`s (`nf_weaken`,
`nf_subst`, `nf_hsubst`, the last substituting a use for each
hypothesis, `ctx_uses`); `Logic/NormalForm`: `g3i_nf_up` is route step 8 with
`nf_up_use` for the left rules, and `nf_up_g3i` is the converse
(a use of `φ` turns `g3i (φ :: Γ) χ` into `g3i Γ χ`), so
`nf_up_iff_g3i`.

**Landed (d), 2026-10-30.** `Logic/ClassicalG3`, `ClassicalCut` and
`ClassicalNd`: `g3c` with every
rule persistent on both sides (Pfenning p. L9.10; `∨R₁`, `∨R₂`, not
one `∨R`), `g3c_weaken`, `g3c_subst`, `g3c_id`, `g3c_cut` by (a)'s
method (outer induction on the derivation with the cut formula on the
right, which first cuts it out of a principal right rule's premises,
`crdata`), `nd_g3c`, and `g3c_nd` through `g3c_nd_bot` (`Γ ⇒ Δ` gives
`⊥` from `Γ` and the negations of `Δ`). The node is complete.

**Statements.** Pfenning, 15-317 (2017): Lecture 9, p. L9.7, Theorem 4
(weakening) and Theorem 5 (contraction), each "with a structurally
identical deduction"; p. L9.6, Theorem 1 (consistency: not `⇒ ⊥`) and
Theorem 2 (disjunction property). Lecture 10, p. L10.2, Theorem 1 (cut:
`Γ ⇒ A` and `Γ, A ⇒ C` give `Γ ⇒ C`), proved by nested induction on the
cut formula, then on the two derivations, one getting smaller while the
other stays fixed. Lecture 10, p. L10.7: natural deduction into the
sequent calculus, by cut in the elimination cases. Lecture 10, p. L10.8,
Theorem 3 (cut elimination for the calculus with a cut rule). The notes
are propositional; the quantifier cases are this hint's extension.

Herbelin and Lee, "Forcing-based cut-elimination for Gentzen-style
intuitionistic sequent calculus", WoLLIC 2009, LNCS 5514, read in the
authors' copy (HAL inria-00381554): Theorem 15, p. 8, cut admissibility
for LJT on sentences, obtained by composing soundness (Theorem 7, p. 6)
with strong completeness (Theorem 9, p. 6) for Kripke models. Remark
14, p. 8, extends this to `⊥` with exploding nodes. This is the
semantic route, and the Kripke node rebuilds it.

**Route.**

1. Height. Define `g3i_height`. Weakening along `ctx_incl`
   preserves height, because the rules find formulas by membership.
   Contraction is weakening along `φ :: φ :: Γ ⊆ φ :: Γ`.
2. Height-preserving substitution `g3i_subst`: the `∀R` and `∃L` cases
   push `σ` under `ctx_shift` with `fsubst_fsubst` and `lift_sub`.
3. `g3i_bot_r`: a derivation of `⊥` on the right gives one of any `χ`
   (no right rule for `⊥`; replace the leaves).
4. Cut, by induction on `fsize φ`, then on the sum of heights. The
   principal cases: `∧`, `∨`, `→` as Pfenning's p. L10.3–L10.4; `∀R`
   against `∀L t` substitutes `inst_sub t` into the `∀R` premise
   (`g3i_subst`, then `finst_fshift` to get `Γ` back); `∃R t` against
   `∃L` the same on the other side. `fsize_fsubst` keeps the cut formula
   `finst φ t` smaller than `fall φ`.
5. ND to G3 (`nd_g3i`): the introduction rules are right rules; each
   elimination is a cut against a one-step G3 proof (Pfenning p. L10.7,
   `→E` shown there).
6. Consequences: consistency, disjunction and existence properties read
   off the last rule of a cut-free derivation with empty context.
   Derivations are data, so these give a sum or a Σ-type, with no
   truncation.
7. Subformula property: a predicate closed under immediate subformulas,
   their instances and shifts holds of every sequent of a derivation
   whose end sequent satisfies it (`g3i_subformula`).
8. Normal natural deductions (verifications `nf_up` and uses `ne_down`,
   Pfenning's Lecture 9 terms): `g3i_nf_up` by induction on the G3
   derivation, so `nd_normalise` follows from `nd_g3i`. This is weak
   normalisation by existence of a normal form. Strong normalisation
   of detour reduction, if wanted, is separate work and is where
   section 17's abstract rewriting enters.
9. Classical G3 with multiple succedents (`g3c`), cut there, and
   `nd clas` equivalent to it.

**Lemmas in build order.**

```coq
(* in a section with `{Funext} {Sg : FolSig} *)
Fixpoint g3i_height {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ) : nat.
Fixpoint fsize {n : nat} (φ : form Sg n) : nat.
Lemma fsize_fsubst {m n : nat} (φ : form Sg m) (σ : Fin m -> term Sg n)
  : fsize (fsubst φ σ) = fsize φ.
Theorem g3i_weaken {n : nat} {Γ Δ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
  (h : ctx_incl Γ Δ) : {d' : g3i Δ χ & g3i_height d' = g3i_height d}.
Corollary g3i_contract {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
  (d : g3i (cons φ (cons φ Γ)) χ) : {d' : g3i (cons φ Γ) χ & g3i_height d' = g3i_height d}.
Theorem g3i_subst {n n' : nat} {Γ : list (form Sg n)} {χ : form Sg n} (σ : Fin n -> term Sg n')
  (d : g3i Γ χ)
  : {d' : g3i (list_map (fun ψ => fsubst ψ σ) Γ) (fsubst χ σ) & g3i_height d' = g3i_height d}.
Lemma g3i_bot_r {n : nat} {Γ : list (form Sg n)} (χ : form Sg n) : g3i Γ fbot -> g3i Γ χ.
Theorem g3i_cut {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
  : g3i Γ φ -> g3i (cons φ Γ) χ -> g3i Γ χ.
Theorem nd_g3i {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : nd intu Γ φ -> g3i Γ φ.
Theorem g3i_consistent : @g3i Sg 0 nil fbot -> Empty.
Theorem g3i_disjunction {φ ψ : form Sg 0} : g3i nil (forr φ ψ) -> g3i nil φ + g3i nil ψ.
Theorem g3i_existence {φ : form Sg 1} : g3i nil (fex φ) -> {t : term Sg 0 & g3i nil (finst φ t)}.
Corollary nd_disjunction {φ ψ : form Sg 0} : nd intu nil (forr φ ψ) -> nd intu nil φ + nd intu nil ψ.
Definition sf_closed (P : forall n, form Sg n -> Type) : Type
  := (forall n (φ ψ : form Sg n), P n (fimp φ ψ) -> P n φ * P n ψ)
     * (forall n (φ ψ : form Sg n), P n (fand φ ψ) -> P n φ * P n ψ)
     * (forall n (φ ψ : form Sg n), P n (forr φ ψ) -> P n φ * P n ψ)
     * (forall n (φ : form Sg (S n)) (t : term Sg n), P n (fall φ) -> P n (finst φ t))
     * (forall n (φ : form Sg (S n)) (t : term Sg n), P n (fex φ) -> P n (finst φ t))
     * (forall n (φ : form Sg (S n)), P n (fall φ) -> P (S n) φ)
     * (forall n (φ : form Sg (S n)), P n (fex φ) -> P (S n) φ)
     * (forall n (φ : form Sg n), P n φ -> P (S n) (fshift φ)).
Fixpoint g3i_all (P : forall n, form Sg n -> Type) {n : nat} {Γ : list (form Sg n)}
  {χ : form Sg n} (d : g3i Γ χ) : Type.   (* P on the sequent, and on every premise's *)
Theorem g3i_subformula (P : forall n, form Sg n -> Type) (hP : sf_closed P)
  {n : nat} {Γ : list (form Sg n)} {χ : form Sg n} (d : g3i Γ χ)
  : (forall φ, InList φ Γ -> P n φ) -> P n χ -> g3i_all P d.
Inductive nf_up : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| nfu_down {n} {Γ : list (form Sg n)} P ts : ne_down Γ (fatom P ts) -> nf_up Γ (fatom P ts)
| nfu_impI {n} {Γ : list (form Sg n)} {φ ψ} : nf_up (cons φ Γ) ψ -> nf_up Γ (fimp φ ψ)
| nfu_andI {n} {Γ : list (form Sg n)} {φ ψ} : nf_up Γ φ -> nf_up Γ ψ -> nf_up Γ (fand φ ψ)
| nfu_orI1 {n} {Γ : list (form Sg n)} {φ ψ} : nf_up Γ φ -> nf_up Γ (forr φ ψ)
| nfu_orI2 {n} {Γ : list (form Sg n)} {φ ψ} : nf_up Γ ψ -> nf_up Γ (forr φ ψ)
| nfu_orE {n} {Γ : list (form Sg n)} {φ ψ χ}
  : ne_down Γ (forr φ ψ) -> nf_up (cons φ Γ) χ -> nf_up (cons ψ Γ) χ -> nf_up Γ χ
| nfu_botE {n} {Γ : list (form Sg n)} {χ} : ne_down Γ fbot -> nf_up Γ χ
| nfu_allI {n} {Γ : list (form Sg n)} {φ} : nf_up (ctx_shift Γ) φ -> nf_up Γ (fall φ)
| nfu_exI {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : nf_up Γ (finst φ t) -> nf_up Γ (fex φ)
| nfu_exE {n} {Γ : list (form Sg n)} {φ χ}
  : ne_down Γ (fex φ) -> nf_up (cons φ (ctx_shift Γ)) (fshift χ) -> nf_up Γ χ
with ne_down : forall {n : nat}, list (form Sg n) -> form Sg n -> Type :=
| ned_ax {n} {Γ : list (form Sg n)} {φ} : InList φ Γ -> ne_down Γ φ
| ned_impE {n} {Γ : list (form Sg n)} {φ ψ} : ne_down Γ (fimp φ ψ) -> nf_up Γ φ -> ne_down Γ ψ
| ned_andE1 {n} {Γ : list (form Sg n)} {φ ψ} : ne_down Γ (fand φ ψ) -> ne_down Γ φ
| ned_andE2 {n} {Γ : list (form Sg n)} {φ ψ} : ne_down Γ (fand φ ψ) -> ne_down Γ ψ
| ned_allE {n} {Γ : list (form Sg n)} {φ} (t : term Sg n) : ne_down Γ (fall φ) -> ne_down Γ (finst φ t).
Theorem nf_up_nd {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : nf_up Γ φ -> nd intu Γ φ.
Theorem g3i_nf_up {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : g3i Γ φ -> nf_up Γ φ.
Corollary nd_normalise {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : nd intu Γ φ -> nf_up Γ φ.

(* proposed: classical G3; the →, ∀ rules shown, ∧, ∨, ∃ analogous *)
Inductive g3c {Sg : FolSig} : forall {n : nat}, list (form Sg n) -> list (form Sg n) -> Type :=
| g3c_ax {n} {Γ Δ : list (form Sg n)} P ts : InList (fatom P ts) Γ -> InList (fatom P ts) Δ -> g3c Γ Δ
| g3c_botL {n} {Γ Δ : list (form Sg n)} : InList fbot Γ -> g3c Γ Δ
| g3c_impR {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (fimp φ ψ) Δ -> g3c (cons φ Γ) (cons ψ Δ) -> g3c Γ Δ
| g3c_impL {n} {Γ Δ : list (form Sg n)} {φ ψ}
  : InList (fimp φ ψ) Γ -> g3c Γ (cons φ Δ) -> g3c (cons ψ Γ) Δ -> g3c Γ Δ
| g3c_allR {n} {Γ Δ : list (form Sg n)} {φ}
  : InList (fall φ) Δ -> g3c (ctx_shift Γ) (cons φ (ctx_shift Δ)) -> g3c Γ Δ
| g3c_allL {n} {Γ Δ : list (form Sg n)} {φ} (t : term Sg n)
  : InList (fall φ) Γ -> g3c (cons (finst φ t) Γ) Δ -> g3c Γ Δ.
Theorem g3c_cut {n : nat} {Γ Δ : list (form Sg n)} {φ : form Sg n}
  : g3c Γ (cons φ Δ) -> g3c (cons φ Γ) Δ -> g3c Γ Δ.
Theorem nd_g3c {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : nd clas Γ φ -> g3c Γ (cons φ nil).
Theorem g3c_nd {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} : g3c Γ (cons φ nil) -> nd clas Γ φ.
```

**Already in Quince.**

- Everything of the first node (it is a prerequisite), in particular
  `fsubst_fsubst` and `finst_fshift`.
- The kernel's `nat_max` (`Spaces.Nat.Core`) for heights; Stdlib's
  `Nat.max` is not available.
- `OrderTheory/WellFounded` (`Accessible`, `IsWellFounded`, `wf_ind`,
  `iswellfounded_pullback`) for the lexicographic induction of step 4,
  as the pullback of `lt` on pairs of naturals.
- `TypeTheory/Rewriting`, `NormalForm`, `Newman` only if strong
  normalisation is attempted.

**Obstacles.**

- The cut proof cannot be a structural induction in Rocq, because the
  induction hypothesis is applied to a weakened derivation. Pfenning's
  "structurally identical" becomes the height equality in
  `g3i_weaken` and `g3i_subst`, and the induction is on
  `(fsize φ, height d + height e)`.
- In the quantifier principal case the cut formula `finst φ t` has the
  size of `φ`, which is smaller than `fall φ` only through
  `fsize_fsubst`. The proof goes through `sfsubst`, and `sfsubst` is not
  definitionally size-preserving.
- Contexts are lists with `InList`, which is Type-valued. A
  derivation can depend on which occurrence it uses. Weakening only
  needs `ctx_incl`, a map of occurrences, so this does no harm.
- The existence property is stated in scope 0. It may be vacuous for a
  signature with no constants (no `term Sg 0`). That is correct, since
  then `g3i nil (fex φ)` has no derivation, but the batch should test
  it on a signature with a constant.
- No classical axiom is used anywhere in this node.

**Split.** (a) height, weakening, contraction, substitution, cut for
`g3i`, and `nd_g3i` (moved from the first node); (b) consistency,
disjunction, existence, subformula property; (c) normal natural
deductions; (d) classical `g3c`. (a) is the large batch.

**Checked against.** Pfenning, 15-317 Lectures 9 and 10 (2017), text;
Herbelin and Lee (WoLLIC 2009), pp. 6–8, text, p. 8 rendered;
Troelstra and Schwichtenberg and Negri and von Plato not read (closed);
the statements typechecked at `05b6a89`.

## Kripke semantics and translations

**Split** (2026-10-30) into six map rows: Kripke semantics (a)
(models, forcing, soundness: route steps 1-3), (b) (the universal
model and completeness for exploding models: steps 4-6), (c)
(standard models: step 7), Negative translations (step 8), Kripke
semantics (d) (Fact 55 and Theorem 56, added when (c) landed; its
`MP_L` part split off as (e) when (d) landed) and
Tarski semantics (the sub-node called (d) under Obstacles), itself
split on 2026-10-30 into (a) (soundness, completeness to stability,
theories), (b) (the Henkin extension and model existence) and (c)
(section 3.2: full syntax and free variables).

**Landed** (2026-10-30): (a), as `Logic/KripkeModel` and
`KripkeSound`. The record and class are as proposed below, with
`kforce_ctx` a function on membership rather than a fixpoint, and
`keval` taking the term before the assignment (`keval K t ρ`).
`fin_snoc ρ d` (Hierarchy/FinSnoc) extends an assignment by the new
index 0;
`kforce_ext` moves forcing along pointwise equal assignments.

**Landed** (2026-10-30): (b), as `Logic/UniversalModel` and
`KripkeComplete`. Departures from the plan below: `∃` is also forced
at a world forcing `⊥` (`KripkeModel`), since the universal model's
domain at scope 0 may be empty and must still explode; the assignment
in reify and reflect is the substitution `σ` itself (evaluation in the
universal model is substitution, `keval_umodel`), so there is no
`uassign`; reflect's hypothesis is `Usable φ w σ`. The instance
`iskripkemodel_umodel` is opaque, so its projections do not reduce:
use `tlift_refl` and `tlift_tlift`, not `kdom_map_id` and
`kdom_map_comp`, at the universal model. A world below another is
built with `exist (fun p => ...) p (tr _)` (a cast `: w ≤ v` on a pair
leaves `tr`'s index unsolved), or with `assert` when only `h.1 : leq
n n` matters. Fact 49 (2), the minimal fragment for all models, is not
in (b).

**Landed** (2026-11-16): (b2), as `Logic/UniversalForce`, with
`min_fragment` in `Fragments`. Fact 49 (2)'s `⊨` is over standard
models (Definition 43, p. 17), not all models; the universal model is
not standard, so it is used with `⊥` read as empty (`kinterp_bot`,
`umodel_std`), which forces the same `⊥`-free formulas (`kforce_bot`).
Corollary 48's converse uses the syntactic `g3i_cut`, as
`cmodel_force_iff` does. A model built with `{| ... |}` from another's
fields needs its `IsKripkeModel` fields passed explicitly
(`@kdom_map_id Sg W _ K hK`): the instance of the old model is not
found for the new one.

**Landed** (2026-10-30): (c), as `Logic/StandardModel` (the model,
`CUsable`) and `StandardComplete`. Worlds are
`cworld`, a scoped context with a proof that it does not derive `⊥`,
ordered as their underlying `uworld`; `CUsable` is `Usable` with `¬¬`
on the conclusion and later worlds consistent, and a `Usable` formula
is `CUsable` (`usable_cusable`). The `→` and `∀` cases of reify get the
consistency of the extended context from the negated goal, with
`g3i_cut` against `g3_botL`, so there is no case split on consistency.
Corollary 53 is `cmodel_force_iff`; Fact 54 is
`kripke_complete_standard` (G3 stable) and
`kripke_complete_standard_nd` (ND stable), both over
`kripke_complete_standard_dneg`. Fact 55 and Theorem 56 are the new
row Kripke semantics (d), after Negative translations, since Fact 55
uses a negative translation.

**Landed** (2026-10-30): Negative translations, as `Logic/NdNegation`
(derived ND rules in either mode: `nd_h1` to `nd_h3`, `nd_comp`, the
`_mono` rules, `nd_neg_stable`, Lemma 1 (1)-(4) as `nd_dn_*`),
`NegativeTranslation` (`gg`, `gg_fsubst`, `NdStable`, `gg_stable`,
`gg_sound`) and `Glivenko` (`nd_ctx_cut`, `gg_equiv_clas`,
`gg_correct`, `forall_free`, `gg_forall_free_dneg`, `glivenko`).
`glivenko` takes a `∀`-free context, not only `nil`. The tactic
`nd_hyp` (in `NdNegation`) closes a goal that is a member of the
context; under `refine` with an unknown context use `nd_h1` to
`nd_h3`, since `nd_ax (inr (inl idpath))` does not elaborate there.

**Landed** (2026-10-30): (d), as `Logic/NegativeFragment` (`ggn`,
the Gödel-Gentzen translation with `∨` as `¬(¬A ∧ ¬B)` and `∃` as
`¬∀¬`, so it lands in `neg_fragment`; `ggn_gg`, its intuitionistic
equivalence with `gg`; `ggn_stable`, `ggn_correct`;
`ishprop_neg_fragment`) and `KripkeStability` (Fact 55 as
`standard_complete_stable_clas` from G3 completeness and
`standard_complete_nd_stable_clas` from ND completeness, Lemma 60 as
`stable_intu_stable_clas`, Theorem 56 (3) as `theory_complete_lem`,
(2) as `enum_theory_complete_mp`, both through `bot_theory_stable`).
Completeness is assumed only in the fragment, while stability of
classical ND follows for the whole language. Theories are predicates on
closed formulas (`NdTheory`, `SValidT`); the theory `bot_theory P`
holds `⊥` merely when `P` does, truncated so that its membership is a
proposition (the enumeration lemma strips it). The `MP_L` equivalence
of Theorem 56 (1) is the row Kripke semantics (e): it needs Lemma 61
(`L`'s halting problem reduces to `⊢c` through PCP) and Lemma 63 (`⊢`
is `L`-enumerable), pp. 21-22.

**Landed** (2026-10-30): Tarski semantics (a), as
`Logic/TarskiModel` and `TarskiSound`. Departures from the proposed
statements under Obstacles: a structure is `TarskiStructure` with
`sfunc` and `spred`, and satisfaction `tsat M A φ ρ` reads `⊥` as an
HProp `A`; `tarski_kripke M A` is the same structure as a Kripke model
on `Unit` (order `le_one`, steps the identity), `teval` is its
`keval`, and `tsat_kforce` says satisfaction is forcing there for
exploding `A` (`TExploding`). Soundness (`tarski_sound`, any exploding
`A`, classical structures `IsClassicalStructure`) is
`KripkeSound.kripke_sound_mode`, `kripke_sound` generalised to either
mode under forced Peirce. `TValid` takes standard `A` (`A -> Empty`)
in place of the proposed `Bool` flag. Fact 14's half
`tarski_complete_stable_clas` assumes completeness in `neg_fragment`
and concludes stability for the whole language through `ggn`
(`ggn_equiv_clas`, `ggn_clas_back`); Theorem 15 (2)-(3) halves reuse
`KripkeStability.bot_theory` and `bot_enum`. For (b), Lemma 11 (pp.
7-9) builds `Ω` in three steps over an enumeration `φ_n` with `n`
fresh for `φ_n`; in scoped syntax the hint below proposes `ℕ`
constants added to the signature.

**Split** (2026-10-30): Tarski semantics (b) into (b1) Henkin
constants, (b2) an enumeration of formulas with fresh constants, (b3)
the extension lemma (Lemma 11 for `ϕ⊥ := ⊥`) and (b4) the syntactic
model and completeness.

**Landed** (2026-10-30): Tarski semantics (b1), as `Logic/HenkinSig`
and `HenkinNd`. `hsig Sg` adds the constant `hconst k` (`inr k`) for
each `k : nat`; `fcsub F φ κ σ` sends constants by `κ` and variables
by `σ` into any signature that `F : SigMap Sg Sg2` receives `Sg` in
(`sigmap_hsig`, `sigmap_id`); `fbound N φ` says every constant of `φ`
is below `N`. `nd_gen_const`, `henkin_elim` and `nd_unhenkin` take a
context and formula of any scope. Plan for the rest:

- (b2): from surjections `nat -> maybe` onto `fol_func Sg` and
  `fol_pred Sg` (stripped from `Combinatorics/Countable`'s
  `IsCountable` inside a truncated goal), a surjection onto
  `form (hsig Sg) n`, through terms of bounded height; then
  `φ_n := e k` when `n = diag_index (k, j)` and `e k` is bounded by
  `n`, else `fbot`, so the `n`-th formula's constants are below `n`
  and every formula still appears (take `j` past its bound). A bound
  for each formula (`{N & fbound N φ}`) needs a maximum over `Fin k`.
**Landed** (2026-10-30): (b2), as `Logic/FormEnum` and `HenkinEnum`,
as planned: the symbol codes are section hypotheses `fe`, `pe` with
`Hits fe f` for every `f` (an `IsSurjection` onto `maybe` gives them
by `center`, as `countable_form` does); `hsig_fdec fe` codes the
symbols of `hsig Sg`; closed formulas of `hsig Sg` are
`fenum (hsig_fdec fe) pe (m := 0)`. In proofs about the decoders use
`cbn [tdec]`, `cbn [fdec]` or `fdec_node`: a bare `cbn` unfolds
`nat_split` of a symbolic code and blocks the rewrites.

- (b3): `H := femb T ∪ {henkin_ax (henum n) n}`; removing the Henkin axioms
  of a finite context takes the largest index first, whose constant is
  above every other member's bound (`henkin_elim`); embedded members
  are bounded by 0 (`fbound_femb`). The maximal step adds `φ_n` when
  `Ωₙ, φ_n ⊢ ⊥ → Ωₙ ⊢ ⊥`. Membership of `Ω` should be an HProp, so the
  `∀` clause can strip the merely existing index of `φ`; consistency
  is then `merely` derivability. Only the `→, ∧, ∀, ⊥` fragment
  (`neg_fragment`): a maximal theory need not decide `∨` or `∃`.
**Landed** (2026-10-30): (b3), as `Logic/NdcTheoryLaws`, `HenkinStep`
and `HenkinExtension`; `cenum` (closed formulas) is in `HenkinEnum`. `omega_thy fe pe T` is `merely {k & omega_n k φ}`
over `hsig Sg` at scope 0, with `omega_n 0 = henkin_thy` (the embedded
`thy_emb T` and the Henkin axioms) and `omega_n (S k)` adding
`cenum k` under `cons_keep`. Clause (1) is `omega_consistent`
(`merely (NdcTheory Ω ⊥) -> merely (NdcTheory (thy_emb T) ⊥)`); the
term clauses `omega_imp`, `omega_and`, `omega_all` are `<->` over
closed terms `term (hsig Sg) 0`; `omega_theory` puts `femb ψ` in `Ω`.
In this file a bare `0` in `(0; _)` reads as a `trunc_index`: write
`0%nat` (pitfalls, "Notations").

- (b4): `nd_unhenkin` turns `femb T ⊢ ⊥` over `hsig Sg` into
  `ctx_shift T ⊢ ⊥` over `Sg` at scope 1, not scope 0. Scoped
  derivations at scope 0 allow empty domains (`TValid` at scope 0
  includes structures on an empty `D`), while the syntactic model's
  domain, the closed terms of `hsig Sg`, is inhabited. State model
  existence and completeness, as the paper's `ρ : ℕ → D` does, for
  inhabited structures, with conclusions at scope `S n`, or for
  formulas at scope `S n`; completeness at scope 0 for possibly empty
  structures is a separate question, not in the paper.

**Landed** (2026-10-30): (b4), as `Logic/SyntacticModel` and
`TarskiComplete`. Validity there is `TValidE` (exploding) or `TValidSF`
(standard), over structures with an inhabited domain that satisfy
`IsClassicalFrag`, Peirce's law for `neg_fragment` only: Peirce's law
for `∨` and `∃`, read as truncations, fails in a syntactic model
constructively. Contexts and formulas are closed and in the fragment;
the conclusions are `merely (nd clas (ctx_shift Γ) (fshift φ))`. For
(c), open formulas, close them with Henkin constants and take `T` as
the closed theory of the context.

**Landed** (2026-10-30): (c), as `Logic/TarskiOpen` and `TarskiFull`.
A finite context needs no Henkin constants: `fall_close n (fimps Γ φ)`
closes the sequent within `Sg`, and `nd_close` instantiates the closure
back at the variables. The whole language goes through `ggn` (not the
paper's de Morgan translation), whose satisfaction agrees with the
original's in a standard structure under `ExcludedMiddle` (`tsat_ggn`);
excluded middle also makes every structure classical, so
`tarski_complete_full` takes the library's `TValid`. Open: completeness
for infinite theories with free variables (Lemma 26 proper), and for
`TValid` at scope 0 itself, where the domain may be empty.

**Statements.** Forster, Kirst and Wehr, arXiv 2006.04399v2, section
3.4, pp. 17–20, for the `→, ∀, ⊥` fragment:

- Definition 43, p. 17: a Kripke model is a preorder of worlds over a
  domain `D`, with monotone predicates and a monotone interpretation of
  `⊥`; `w ⊩ φ → ψ` quantifies over `v ≥ w`. The model is standard if
  `⊥` is never forced, and exploding if it forces `⊥ → φ` for every
  `φ`.
- Fact 44, p. 17: soundness of intuitionistic ND for exploding models.
- Definition 46 and Lemma 47, p. 18: the universal model on contexts
  ordered by inclusion, atoms and `⊥` read as cut-free provability.
  Lemma 47 has two directions, (1) forcing gives a cut-free derivation
  and (2) a formula usable in every extension is forced. Fact 49, p. 19:
  completeness for exploding models. Lemma 50, p. 19: cut admissibility
  from soundness and completeness.
- Definition 51, Lemma 52, Corollary 53, pp. 19–20: the standard
  universal model on consistent contexts, atoms doubly negated. Fact
  54, p. 20: completeness for standard models given that provability
  is stable (`¬¬` elimination). Theorem 56, p. 20: completeness for
  finite contexts is equivalent to a form of Markov's principle; for
  arbitrary theories it implies `EM`.

Herbelin and Lee (WoLLIC 2009), p. 8, Remark 13: their constant-domain
completeness also covers `∧`. Remark 14 covers `⊥` with exploding nodes,
and notes that standard models force a case split on consistency,
hence Markov's principle (citing Kreisel).

Ferreira and Oliva, "On various negative translations", Classical Logic
and Computation 2010, EPTCS 47 (2011), pp. 21–33, p. 22: the
Gödel–Gentzen translation double-negates atoms, `∨` and `∃` and
commutes with `∧`, `→`, `∀`; `CL ⊢ A` iff `IL ⊢ A^GG`. On the same page,
from Kuroda: for `A` with no universal quantifier, `CL ⊢ A` iff
`IL ⊢ ¬¬A`. This is Glivenko's theorem, extended to `∀`-free
first-order formulas. Lemma 1, p. 23, lists the intuitionistic
equivalences the route uses (items 3 and 4: `¬¬(¬¬A → ¬¬B) ↔ ¬¬(A → B)`
and `¬¬∃x¬¬A ↔ ¬¬∃xA`). The paper omits all proofs.

Troelstra and van Dalen (closed, not read) are not needed for any
statement here.

**Route.**

1. Kripke models with expanding domains. A world has its own domain,
   and an order step `w ≤ v` maps `D_w` to `D_v` functorially. This is
   forced by the scoped syntax: in the universal model the `∀R` case
   moves from `Γ` in scope `n` to `ctx_shift Γ` in scope `S n`, which
   needs a new domain element, the new variable. In unscoped syntax,
   Forster, Kirst and Wehr and Herbelin and Lee use a fresh variable
   and a constant domain instead (Lemma 4, p. 5). The route is this
   hint's adaptation.
2. Forcing `kforce`: `∨` by `hor`, `∃` by `hexists`, `∀` over later
   worlds and their domains. With HProp atoms and `⊥` it is an HProp
   (`ishprop_kforce`, Funext). Monotonicity and the substitution lemma
   by induction on `φ`.
3. Soundness for exploding models, for the whole language
   (`kripke_sound`).
4. The universal model `umodel` on scoped contexts `(n; Γ)`:
   `(n; Γ) ≤ (n'; Γ')` is `leq n n'` with a mere inclusion of the
   lifted `Γ` in `Γ'`. That is an HProp, as `IsPreOrder` asks, and the
   `leq` part carries the domain map `fin_lift`. Atoms and `⊥` are
   `merely (g3i Γ _)`.
5. Reify and reflect (`umodel_reify`, `umodel_reflect`) by joint
   induction on `φ` in the `→, ∧, ∀, ⊥` fragment. Forster, Kirst and
   Wehr's Lemma 47 (2) uses LJT's focused sequent `Γ; φ ⇒ ψ`. With
   Pfenning's G3 the same hypothesis reads "for every extension `Γ'`
   and goal `χ`, `g3i (φ :: Γ') χ` gives `g3i Γ' χ`". The `→` case is
   then `g3_impL` with the principal formula kept; the `∀` case of (1)
   goes to world `(S n; ctx_shift Γ)` with the new variable and ends
   with `g3_allR`. The G3 form of (2) is suggested here, not taken from
   the text.
6. Completeness for exploding models (`kripke_complete_exploding`):
   the identity assignment forces `Γ`, so it forces `φ`, and reify.
   Constructive.
7. Standard models: restrict to consistent worlds and double-negate
   atoms, as Definition 51. Completeness assumes stability of `g3i`
   (`kripke_complete_standard`), as Fact 54.
8. Negative translations: `gg_fsubst`; `gg φ` is stable
   (`gg_stable`, by induction, the `→`, `∧`, `∀` cases from stability of
   the parts); `gg_sound` by induction on classical derivations, with
   Peirce's law sound because its translation is stable; `gg_equiv_clas`;
   then Glivenko through `gg φ ↔ ¬¬φ` for `∀`-free `φ`.

**Lemmas in build order.**

```coq
(* proposed: Logic/Kripke; operations over an explicit carrier W, laws in a class *)
Record KripkeInterp (Sg : FolSig) (W : Type) `{Le W} := {
  kdom : W -> Type ;
  kdom_map : forall {w v : W}, w ≤ v -> kdom w -> kdom v ;
  kfunc : forall (w : W) (f : fol_func Sg), (Fin (fol_func_arity f) -> kdom w) -> kdom w ;
  kpred : forall (w : W) (P : fol_pred Sg), (Fin (fol_pred_arity P) -> kdom w) -> HProp ;
  kbot : W -> HProp }.
Class IsKripkeModel (Sg : FolSig) (W : Type) `{Le W} (K : KripkeInterp Sg W) := {
  kripke_preorder :: IsPreOrder W ;
  kdom_map_id : forall (w : W) (h : w ≤ w) (a : kdom K w), kdom_map K h a = a ;
  kdom_map_comp : forall (u v w : W) (h : u ≤ v) (h' : v ≤ w) (a : kdom K u),
      kdom_map K h' (kdom_map K h a) = kdom_map K (transitivity h h') a ;
  kfunc_natural : forall (w v : W) (h : w ≤ v) f xs,
      kdom_map K h (kfunc K w f xs) = kfunc K v f (fun i => kdom_map K h (xs i)) ;
  kpred_mono : forall (w v : W) (h : w ≤ v) P xs,
      kpred K w P xs -> kpred K v P (fun i => kdom_map K h (xs i)) ;
  kbot_mono : forall (w v : W) (h : w ≤ v), kbot K w -> kbot K v }.
(* in a section over K with `{!IsKripkeModel Sg W K} *)
Definition keval {w : W} {m : nat} (ρ : Fin m -> kdom K w) (t : term Sg m) : kdom K w.
Fixpoint kforce {m : nat} (φ : form Sg m) : forall (w : W), (Fin m -> kdom K w) -> Type.
  (* ⊥ ↦ kbot; → and ∀ over v ≥ w along kdom_map; ∨ ↦ hor; ∃ ↦ hexists *)
Fixpoint kforce_ctx {m : nat} (Γ : list (form Sg m)) (w : W) (ρ : Fin m -> kdom K w) : Type.
Global Instance ishprop_kforce `{Funext} {m : nat} (φ : form Sg m) (w : W) (ρ : Fin m -> kdom K w)
  : IsHProp (kforce φ w ρ).
Lemma kforce_mono {m : nat} (φ : form Sg m) (w v : W) (h : w ≤ v) (ρ : Fin m -> kdom K w)
  : kforce φ w ρ -> kforce φ v (fun x => kdom_map K h (ρ x)).
Lemma kforce_fsubst {m n : nat} (φ : form Sg m) (σ : Fin m -> term Sg n) (w : W)
  (ρ : Fin n -> kdom K w)
  : kforce (fsubst φ σ) w ρ <-> kforce φ w (fun x => keval ρ (σ x)).
Definition IsExploding : Type
  := forall (m : nat) (φ : form Sg m) (w : W) (ρ : Fin m -> kdom K w), kbot K w -> kforce φ w ρ.
Definition IsStandard : Type := forall w : W, kbot K w -> Empty.
Lemma standard_exploding : IsStandard -> IsExploding.
Theorem kripke_sound (hK : IsExploding) {m : nat} {Γ : list (form Sg m)} {φ : form Sg m}
  : nd intu Γ φ -> forall w ρ, kforce_ctx Γ w ρ -> kforce φ w ρ.

(* the universal model; in a section with `{Funext} {Sg : FolSig} *)
Fixpoint fin_lift {n n' : nat} (p : leq n n') : Fin n -> Fin n'.
Definition ctx_lift {n n' : nat} (p : leq n n') (Γ : list (form Sg n)) : list (form Sg n')
  := list_map (fun φ => fsubst φ (fun x => tvar (fin_lift p x))) Γ.
Definition term_lift {n n' : nat} (p : leq n n') (t : term Sg n) : term Sg n' := rename t (fin_lift p).
Definition uworld : Type := {n : nat & list (form Sg n)}.
Global Instance le_uworld : Le uworld
  := fun w v => {p : leq w.1 v.1 & merely (ctx_incl (ctx_lift p w.2) v.2)}.
Global Instance ispreorder_uworld : IsPreOrder uworld.
Definition umodel : KripkeInterp Sg uworld.          (* atoms, ⊥: merely (g3i Γ _) *)
Global Instance iskripkemodel_umodel : IsKripkeModel Sg uworld umodel.
Fixpoint neg_fragment {n : nat} (φ : form Sg n) : Type.   (* Empty at ∨ and ∃ *)
Definition uassign (w : uworld) : Fin w.1 -> kdom umodel w.
Lemma umodel_reify {m : nat} (φ : form Sg m) (hφ : neg_fragment φ) (w : uworld)
  (σ : Fin m -> term Sg w.1)
  : kforce umodel φ w (fun x => keval umodel (uassign w) (σ x)) -> merely (g3i w.2 (fsubst φ σ)).
Lemma umodel_reflect {m : nat} (φ : form Sg m) (hφ : neg_fragment φ) (w : uworld)
  (σ : Fin m -> term Sg w.1)
  : (forall (v : uworld) (h : w ≤ v) (χ : form Sg v.1),
       g3i (cons (fsubst φ (fun x => term_lift h.1 (σ x))) v.2) χ -> merely (g3i v.2 χ))
    -> kforce umodel φ w (fun x => keval umodel (uassign w) (σ x)).
Theorem kripke_complete_exploding {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
  (hv : forall (W : Type) `(Le W) (K : KripkeInterp Sg W) `(!IsKripkeModel Sg W K),
          IsExploding K -> forall w ρ, kforce_ctx K Γ w ρ -> kforce K φ w ρ)
  : merely (g3i Γ φ).
Theorem kripke_complete_standard
  (stable : forall n (Γ : list (form Sg n)) φ, ~ ~ merely (g3i Γ φ) -> merely (g3i Γ φ))
  {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
  (hv : forall (W : Type) `(Le W) (K : KripkeInterp Sg W) `(!IsKripkeModel Sg W K),
          IsStandard K -> forall w ρ, kforce_ctx K Γ w ρ -> kforce K φ w ρ)
  : merely (g3i Γ φ).
Corollary g3i_cut_semantic {n : nat} {Γ : list (form Sg n)} {φ χ : form Sg n}
  (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ) (hχ : neg_fragment χ)
  : g3i Γ φ -> g3i (cons φ Γ) χ -> merely (g3i Γ χ).

(* proposed: Logic/NegativeTranslation; in a section with `{Funext} {Sg : FolSig} *)
Fixpoint gg {n : nat} (φ : form Sg n) : form Sg n.
  (* atoms, ∨, ∃ double-negated; ⊥, →, ∧, ∀ kept *)
Fixpoint forall_free {n : nat} (φ : form Sg n) : Type.
Lemma gg_fsubst {m n : nat} (φ : form Sg m) (σ : Fin m -> term Sg n) : gg (fsubst φ σ) = fsubst (gg φ) σ.
Lemma gg_stable {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  : nd intu Γ (fimp (fneg (fneg (gg φ))) (gg φ)).
Lemma gg_equiv_clas {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  : nd clas Γ (fimp φ (gg φ)) * nd clas Γ (fimp (gg φ) φ).
Theorem gg_sound {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
  : nd clas Γ φ -> nd intu (list_map gg Γ) (gg φ).
Corollary gg_correct {n : nat} {Γ : list (form Sg n)} {φ : form Sg n}
  : nd clas Γ φ <-> nd intu (list_map gg Γ) (gg φ).
Lemma gg_forall_free_dneg {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) (h : forall_free φ)
  : nd intu Γ (fimp (gg φ) (fneg (fneg φ))) * nd intu Γ (fimp (fneg (fneg φ)) (gg φ)).
Theorem glivenko {n : nat} (φ : form Sg n) (h : forall_free φ)
  : nd clas nil φ <-> nd intu nil (fneg (fneg φ)).

(* proposed sub-node (d), see Obstacles: Tarski semantics *)
Record TarskiStructure (D : Type) := {
  sfunc : forall f : fol_func Sg, (Fin (fol_func_arity f) -> D) -> D ;
  spred : forall P : fol_pred Sg, (Fin (fol_pred_arity P) -> D) -> HProp }.
Definition tsat {m : nat} (ρ : Fin m -> D) (φ : form Sg m) : Type.   (* ⊥ ↦ bot : HProp *)
Definition IsClassicalStructure : Type
  := forall (m : nat) (ρ : Fin m -> D) (φ ψ : form Sg m), tsat ρ (fimp (fimp (fimp φ ψ) φ) φ).
Definition tvalid {n : nat} (Γ : list (form Sg n)) (φ : form Sg n) (exploding : Bool) : Type
  := forall (D : Type) (M : TarskiStructure (Sg := Sg) D) (bot : HProp),
       (if exploding then Unit else (bot -> Empty))
       -> IsClassicalStructure M bot
       -> (forall m (ρ : Fin m -> D) (ψ : form Sg m), bot -> tsat M bot ρ ψ)
       -> forall ρ : Fin n -> D, (forall ψ, InList ψ Γ -> tsat M bot ρ ψ) -> tsat M bot ρ φ.
Theorem tarski_sound {n : nat} {Γ : list (form Sg n)} {φ : form Sg n} (b : Bool)
  : nd clas Γ φ -> tvalid Γ φ b.
Theorem tarski_complete_exploding `{Funext}
  (enum : nat -> {n : nat & form Sg n}) (enum_surj : forall n φ, hexists (fun k => enum k = (n; φ)))
  {n : nat} (Γ : list (form Sg n)) (φ : form Sg n)
  (hΓ : forall ψ, InList ψ Γ -> neg_fragment ψ) (hφ : neg_fragment φ)
  : tvalid Γ φ true -> merely (nd clas Γ φ).
Theorem tarski_complete_standard_iff `{Funext}
  : (forall n (Γ : list (form Sg n)) φ, neg_fragment φ -> tvalid Γ φ false -> merely (nd clas Γ φ))
    <-> (forall n (Γ : list (form Sg n)) φ, neg_fragment φ ->
           ~ ~ merely (nd clas Γ φ) -> merely (nd clas Γ φ)).
```

**Already in Quince.**

- `Hierarchy/Orders`: `IsPreOrder` (with `preorder_mere`, so the order
  of a frame must be an HProp), `Hierarchy/OrderStructures`:
  `Preorder`.
- The kernel's `Truncations.Core` (`hor`, `hexists`, `merely`) and
  `Spaces.Nat.Core` (`leq`, `leq_refl`, `leq_succ_r`, `ishprop_leq`).
- `Categories/Presheaf` and `preorder_precategory`. An expanding-domain
  Kripke structure is a presheaf on the opposite of a preorder. A batch
  may state that agreement as a lemma, but the forcing clauses are
  easier to write against the record above.
- The cut-elimination node's `g3i_weaken` (for monotonicity of the
  universal model's atoms) and `g3i_bot_r` (for its explosion).

**Obstacles.**

- Constructivity, after Forster, Kirst and Wehr. Completeness for
  exploding models is constructive. For standard models it is
  equivalent to stability of provability, a Markov-type principle
  (Fact 54, Theorem 56). For arbitrary theories it implies `EM`
  (Theorem 56.3). In Quince the standard form takes the stability
  hypothesis as an argument, as `kripke_complete_standard` does, and
  `ExcludedMiddle` (a section hypothesis) gives that hypothesis.
- Fragment. Completeness through the universal model holds for `→, ∧,
  ∀, ⊥` (`neg_fragment`). With `∨` or `∃` the universal model is not
  complete, since `Γ ⇒ φ ∨ ψ` does not give `Γ ⇒ φ` or `Γ ⇒ ψ` for
  non-empty `Γ`. Full intuitionistic first-order logic needs another
  semantics; Herbelin and Ilik (arXiv 2401.13304v1, p. 10) list
  variants of Kripke semantics, Beth models and topological models.
  Soundness holds for the whole language. Constant domains would
  validate `∀x(A ∨ B(x)) → A ∨ ∀x B(x)`, which is not intuitionistic,
  so expanding domains are also the right choice if `∨` is added
  later. That example is from memory.
- Scope: the node names no first-order classical completeness (Gödel's
  completeness theorem for Tarski semantics), yet it cites Forster,
  Kirst and Wehr, whose section 3.1 is that theorem. Sub-node (d)
  below gives its statements: soundness (Fact 10, p. 7), model existence
  for exploding models in the `→, ∀, ⊥` fragment, hence constructive
  completeness for them (Lemma
  18, p. 10), and, for standard models, equivalence with stability
  (Facts 13–14, p. 9) and with `EM` for arbitrary theories (Theorem
  15.3, p. 10). Herbelin and Ilik, section 1.7, pp. 10–11, give the same
  analysis. Its Henkin step (Lemma 11, pp. 7–9) enumerates formulas and
  takes variable `n` fresh for the `n`-th formula. With scoped syntax,
  extend the signature by `ℕ` constants instead (`fol_func Sg + nat`),
  and require `fol_func` and `fol_pred` to be enumerable with decidable
  equality, as the paper assumes (p. 6).
- Universes: the validity hypotheses quantify over `W : Type`. The
  universal model's worlds live in the universe of the formulas, so the
  hypothesis universe must contain it (as `Lindenbaum.heyting_complete`
  instantiates its hypothesis at the Lindenbaum algebra).
- The universal model's forcing is truncated, so completeness gives
  `merely (g3i Γ φ)`, and the semantic cut `g3i_cut_semantic` is
  truncated too. The syntactic cut of the previous node gives data and
  should stay the main one.

**Split.** (a) Kripke models, forcing, monotonicity, substitution,
soundness; (b) the universal model, reify and reflect, completeness for
exploding and, under stability, standard models; (c) the Gödel–Gentzen
translation and Glivenko; (d) proposed: Tarski semantics and classical
completeness as analysed by Forster, Kirst and Wehr. (c) needs only the
first node and can go first.

**Checked against.** Forster, Kirst and Wehr, arXiv 2006.04399v2,
pp. 5–10, 17–20 (text; pp. 10 and 19 rendered); Herbelin and Lee
(WoLLIC 2009), pp. 1–8, text, p. 8 rendered; Herbelin and Ilik, arXiv
2401.13304v1, pp. 1, 10–11, text; Ferreira and Oliva, EPTCS 47,
pp. 21–23, text, p. 22 rendered; Troelstra and van Dalen not read
(closed); the statements typechecked at `05b6a89`.

## Tarski semantics (b3b)

Continues "Kripke semantics and translations": the extension lemma for a
falsity substitute `φ⊥`.

Ready now: (b3) is present (`HenkinStep`, `HenkinExtension`).

**Statements.** FKW, Lemma 11, pp. 7-8, and its proof, pp. 8-9.

- F1. For every closed `φ⊥` and closed `T` there is `T′ ⊇ T` that keeps
  `φ⊥`-consistency (`T ⊢c φ⊥` whenever `T′ ⊢c φ⊥`), is deductively closed
  and respects `→` and `∀` (clauses 1-4, p. 8).
- F2. Step a, p. 8: `E := T ∪ {φ⊥ → φ | φ closed}` keeps
  `φ⊥`-consistency: a context member `φ⊥ → φ` is removed by Peirce's
  rule.
- F3. Steps b and c: the Henkin and maximal extensions of `E` keep
  `φ⊥`-consistency (pp. 8-9).

**Route.**

1. Step a, generic in the signature and scope: from
   `fimp φ⊥ φ :: Γ ⊢c φ⊥` get `Γ ⊢c (φ⊥ → φ) → φ⊥` and apply `nd_peirce`
   (with `ψ := φ`) and modus ponens; iterate over the context.
2. `E` contains `φ⊥ → ⊥`, that is `¬φ⊥`. So any theory containing `E`
   derives `φ⊥` iff it derives `⊥` (`nd_botE` one way, modus ponens with
   `¬φ⊥` the other). Steps b and c therefore keep `φ⊥`-consistency
   because the existing steps keep `⊥`-consistency: take
   `Ω := omega_thy fe pe E`. This replaces FKW's sketch of step b ("in a
   context `∆′` extending `∆` by suitable instances of `φ⊥`-explosion",
   p. 8), which a session cannot follow as written.
3. Clause 1: `Ω ⊢ φ⊥` gives `Ω ⊢ ⊥`, so `thy_emb E ⊢ ⊥` by
   `omega_consistent`, so `thy_emb E ⊢ φ⊥`. Since
   `thy_emb E ⊆ thy_explode (thy_emb T) (femb φ⊥)`, step a over `hsig Sg`
   gives `thy_emb T ⊢ φ⊥`.
4. Explosion for every closed `hsig` formula holds in `Ω`, from `¬φ⊥ ∈ Ω`
   and `omega_closed`. Maximality for `φ⊥` follows from `omega_maximal`
   through the equivalence of step 2. Clauses 2-4 are the existing
   `omega_closed`, `omega_imp`, `omega_all`.

**Lemmas in build order.**

1. Step a.

```coq
Definition thy_explode {n : nat} (A : form Sg n -> Type) (φb : form Sg n) : form Sg n -> Type
  := fun χ => A χ + {φ : form Sg n & fimp φb φ = χ}.

Example thy_explode_bot {n : nat} (A : form Sg n -> Type) (φb : form Sg n)
  : thy_explode A φb (fneg φb) := inr (fbot; idpath).

Lemma nd_explode_elim {n : nat} {Γ : list (form Sg n)} {φb φ : form Sg n}
  (d : nd clas (fimp φb φ :: Γ) φb) : nd clas Γ φb.

Theorem explode_consistent {n : nat} (A : form Sg n -> Type) (φb : form Sg n)
  (d : NdcTheory (thy_explode A φb) φb) : NdcTheory A φb.
```

2. In the section with `fe`, `pe`, `hfe`, `hpe`, `T`, `φb`, and
   `E := thy_explode T φb`, `Ω := omega_thy fe pe E`:

```coq
Lemma thy_emb_explode (χ : form (hsig Sg) 0) (h : thy_emb E χ)
  : thy_explode (thy_emb T) (femb φb) χ.

Lemma ndc_phibot_bot {A : form (hsig Sg) 0 -> Type} (hA : A (fneg (femb φb)))
  : (NdcTheory A (femb φb) -> NdcTheory A fbot) * (NdcTheory A fbot -> NdcTheory A (femb φb)).
```

3. Steps b and c, and clause 1.

```coq
Theorem henkin_phibot_consistent (d : NdcTheory (henkin_thy fe pe E) (femb φb))
  : NdcTheory (thy_emb T) (femb φb).

Theorem omega_phibot_consistent (d : merely (NdcTheory Ω (femb φb)))
  : merely (NdcTheory (thy_emb T) (femb φb)).

Theorem omega_phibot_maximal {φ : form (hsig Sg) 0}
  (h : merely (NdcTheory (thy_add Ω φ) (femb φb)) -> merely (NdcTheory Ω (femb φb)))
  : Ω φ.

Theorem omega_phibot_exploding (φ : form (hsig Sg) 0) : Ω (fimp (femb φb) φ).

Example omega_phibot_extends {ψ : form Sg 0} (t : T ψ) : Ω (femb ψ)
  := omega_theory fe pe E (inl t).
```

**Already in Quince.** `Logic/NaturalDeduction`: `nd_peirce`, `nd_botE`.
`Logic/TarskiSound`: `NdcTheory`. `Logic/NdcTheoryLaws`: `thy_add`,
`ndc_mono`, `ndc_deduct`. `Logic/HenkinStep`: `thy_emb`, `henkin_thy`,
`henkin_consistent`. `Logic/HenkinExtension`: `cons_keep`, `omega_thy`,
`omega_consistent`, `omega_maximal`, `omega_theory`, `omega_closed`,
`omega_henkin`. `omega_theory` takes the section's `fe`, `pe` and `T`
only, not `hfe` and `hpe` (an `Example` that passed them
failed).

**Obstacles.** The explosion instances in `E` range over closed formulas
of `Sg`, as FKW's "closed" does; instances with Henkin constants would
break the freshness that `henkin_consistent` needs, and Route step 4 gets
them from `¬φ⊥` instead.

**Split.** None; one session.

**Checked against.** FKW, pp. 7–9 (page text). FKW is Forster, Kirst and
Wehr, arXiv 2006.04399v2, whose printed pages equal the PDF's; Kirst and
Peters' page 30:N and Kirst and Hermes' page 23:N are PDF page N. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Tarski semantics (c2)

Continues "Kripke semantics and translations": completeness for infinite
and open theories.

Ready now: (c) and (b1) are present (`TarskiComplete`, `TarskiOpen`,
`TarskiFull`, `HenkinSig`). The hint for Kripke semantics and translations
recorded this as open: "completeness for infinite theories with free
variables (Lemma 26 proper), and for `TValid` at scope 0".

**Statements.**

- F1. FKW, Fact 13, p. 9: `T ⊨ φ` implies `¬¬(T ⊢c φ)` for arbitrary `T`
  and `φ`. Its proof does the closed case and defers the open case to
  Lemma 26.
- F2. Lemma 26, p. 13: if `T ⊨ φ` entails `¬¬(T ⊢c φ)` for closed `T` and
  `φ`, this extends to arbitrary `T` and `φ`, through (1) `φ[c⁻]` is
  closed and `⇓⁰((⇑φ)[c⁻]) = φ`, and (2) `T ⊨ φ → ⇑T ⊨ ⇑φ` and
  `φ, T ⊢c φ → ⇓ₘT ⊢c ⇓ₘφ`.
- F3. Theorem 24, p. 12: given `EM`, `T ⊨ φ` implies `T ⊢c φ` for closed
  `T` and `φ` in the whole language.

**Route.**

1. Theory validity: `TValidTSF T φ`, the theory form of `TValidSF`
   (inhabited, standard, classical in the fragment).
2. F1, closed: as `tarski_complete_std_nn`, with `tarski_model_existence`
   applied to `T` plus `¬φ`, where the existing proof applies `syn_refute`
   to the list `¬φ :: Γ`. A model of `T, ¬φ` refutes `T ⊨ φ`, and the
   model's `⊥` gives a finite `Γ ⊆ T` with `Γ, ¬φ ⊢c ⊥` one scope up.
3. F2, open, scope `n`: close `T` and `φ` with the Henkin constants
   `c₀ … c_{n-1}` (`hclose`); validity passes to the closed theory over
   `hsig Sg` (`tvalidtsf_hclose`); apply step 2 over `hsig Sg` with the
   enumerations `hsig_fdec`; map constants back to variables one scope up
   with `nd_fcsub` and `kdrop` (`fcsub_hclose_kdrop`).
4. For theories at a successor scope, as `tarski_complete_full_succ`
   does for contexts, drop the extra shift (`nd_unshift`), giving
   `T ⊢c φ` without a shift.
5. F3: as `tarski_complete_full`, through `ggn`, `tsat_ggn` and
   `isclassical_lem`, with the theory form of `ggn_clas_back`.

**Lemmas in build order.**

1. Theory validity and the shifted theory.

```coq
Definition TValidTSF {n : nat} (T : form Sg n -> Type) (φ : form Sg n) : Type
  := forall (D : Type) (M : TarskiStructure Sg D) (A : HProp),
       D -> (A -> Empty) -> IsClassicalFrag M A ->
       forall ρ : Fin n -> D, (forall ψ, T ψ -> tsat M A ψ ρ) -> tsat M A φ ρ.

Definition thy_shift {n : nat} (T : form Sg n -> Type) : form Sg (S n) -> Type
  := fun χ => {ψ : form Sg n & (T ψ * (fshift ψ = χ))%type}.

Example thy_shift_mem {n : nat} (T : form Sg n -> Type) (ψ : form Sg n) (t : T ψ)
  : thy_shift T (fshift ψ) := (ψ; (t, idpath)).
```

2. F1 for closed theories.

```coq
Theorem tarski_theory_complete_nn (T : form Sg 0 -> Type)
  (hT : forall ψ, T ψ -> neg_fragment ψ) (φ : form Sg 0) (hφ : neg_fragment φ)
  (v : TValidTSF T φ)
  : ~ ~ merely (NdcTheory (thy_shift T) (fshift φ)).
```

3. Closing with constants and opening again.

```coq
Definition hclose {n : nat} (φ : form Sg n) : form (hsig Sg) 0
  := fsubst (femb φ) (fun i => hconst (fin_to_nat i)).

Definition thy_hclose {n : nat} (T : form Sg n -> Type) : form (hsig Sg) 0 -> Type
  := fun χ => {ψ : form Sg n & (T ψ * (hclose ψ = χ))%type}.

Definition kdrop (n : nat) (k : nat) : term Sg (S n)
  := match fin_of_nat_opt n k with
     | inl i => tvar (fin_incl i)
     | inr _ => tvar var0
     end.

Lemma tvalidtsf_hclose {n : nat} (T : form Sg n -> Type) (φ : form Sg n)
  (v : TValidTSF T φ) : TValidTSF (thy_hclose T) (hclose φ).

Lemma fcsub_hclose_kdrop {n : nat} (φ : form Sg n)
  : fcsub (sigmap_id Sg) (fshift (hclose φ)) (kdrop n) (fun _ => tvar var0) = fshift φ.
```

4. F2.

```coq
Theorem tarski_theory_complete_nn_open {n : nat} (T : form Sg n -> Type)
  (hT : forall ψ, T ψ -> neg_fragment ψ) (φ : form Sg n) (hφ : neg_fragment φ)
  (v : TValidTSF T φ)
  : ~ ~ merely (NdcTheory (thy_shift T) (fshift φ)).

Theorem tarski_theory_complete_nn_succ {n : nat} (T : form Sg (S n) -> Type)
  (hT : forall ψ, T ψ -> neg_fragment ψ) (φ : form Sg (S n)) (hφ : neg_fragment φ)
  (v : TValidTSF T φ)
  : ~ ~ merely (NdcTheory T φ).
```

5. F3.

```coq
Theorem tarski_theory_complete_full `{ExcludedMiddle} (T : form Sg 0 -> Type)
  (φ : form Sg 0) (v : TValidT T φ)
  : merely (NdcTheory (thy_shift T) (fshift φ)).
```

**Already in Quince.** `Logic/TarskiComplete`: `TValidSF`,
`tarski_model_existence` (for any closed theory in the fragment, as a
predicate), `syn_refute`, `tarski_complete_std_nn`,
`tarski_complete_std_stable`. `Logic/TarskiOpen`:
`tarski_complete_std_nn_open`, `tarski_complete_std_stable_open`
(contexts). `Logic/TarskiFull`: `tsat_ggn`, `isclassical_lem`,
`tarski_complete_full`. `Logic/TarskiSound`: `TValidT`, `NdcTheory`,
`ggn_clas_back`. `Logic/SyntacticModel`: `IsClassicalFrag`.
`Logic/HenkinSig`: `hconst`, `fcsub`; `Logic/HenkinNd`: `femb`,
`nd_fcsub`; `Logic/DioFinite`: `fin_of_nat_opt`,
`fin_of_nat_opt_to_nat`. `Logic/NegativeFragment`: `ggn`,
`ggn_neg_fragment`.

**Obstacles.**

- The open case over `hsig Sg` needs enumerations of `hsig Sg`'s symbols;
  `hsig_fdec` and `hsig_fdec_hits` (`Logic/HenkinEnum`) supply them, as
  `TarskiOpen` does.
- `ExcludedMiddle` comes from `HoTT.ExcludedMiddle`; a first attempt
  failed with "Unbound and ungeneralizable variable
  ExcludedMiddle" until it was imported.
- `kdrop` sends constants at or above `n` to the new variable; the proof of
  `fcsub_hclose_kdrop` needs `fbound n (hclose φ)` and
  `fin_of_nat_opt_to_nat`.

**Split.**

- (c2x1) Lemmas 1-2: closed infinite theories. FKW Fact 13, p. 9.
- (c2x2) Lemmas 3-4: open theories. FKW Lemma 26, p. 13.
- (c2x3) Lemma 5: `EM`. FKW Theorem 24, p. 12.

**Checked against.** FKW, pp. 9, 12–13 (page text). FKW is Forster, Kirst
and Wehr, arXiv 2006.04399v2, whose printed pages equal the PDF's; Kirst and
Peters' page 30:N and Kirst and Hermes' page 23:N are PDF page N. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Proofs as morphisms

**Statements.** Abramsky and Tzevelekos, "Introduction to categories
and categorical logic", arXiv 1102.1313v1 (2011), section 1.6, read in
the arXiv PDF:

- Table 1.7, p. 66: natural deduction for `∧, ⊃` read in a cartesian
  closed category; a proof of `A₁, …, Aₖ ⊢ A` is a morphism
  `A₁ × ⋯ × Aₖ → A`.
- Definition 96, p. 67: the interpretation of the simply typed
  λ-calculus with `×` and `→` in a CCC, contexts as iterated products.
- Proposition 97, p. 68: naturality of currying. Definition 98 and
  Proposition 99, pp. 68–69: the substitution lemma,
  `⟦t[t₁/x₁, …]⟧ = ⟦t⟧ ∘ ⟨⟦t₁⟧, …⟩`.
- p. 70: β and η (for `→` and `×`) are preserved, so the interpretation
  is sound.
- Section 1.6.6, Definitions 101–102 and Propositions 103–105,
  pp. 70–72: the term model `C_λ`, with morphisms terms in one variable
  up to `=_λ`, composition by substitution, products and exponentials;
  p. 72–73: in it a term's interpretation is its class, so the term
  model is complete. Their calculus has no unit type and adds `1` as an
  object; with `⊤` as a type (the row's fragment) the objects are just
  the types.

Lambek and Scott, part I, is closed and was not read; its statements
are not needed beyond these.

**Route.**

1. Types `ptype B`: base, `punit`, `pprod`, `parr`. Terms `ptm Γ A`
   over lists of types, variables by section 17's `fvar`. Renaming,
   substitution and their fusion laws, as `SimpleLambda` and
   `SimpleLambdaSubst` do for the arrow-only terms.
2. Conversion `pconv`: congruence, `β` and `η` for `→`, the two
   projection `β`s, surjective pairing, and `η` for the unit. Stable
   under substitution. Quotient `pqtm`.
3. Agreement with section 17: `ptype_of_stype` and `ptm_of_ltm` embed
   the arrow-only calculus, and `pconv_of_lconv` shows conversion is
   preserved, the agreement lemma `hierarchy.md` asks for when two
   definitions overlap.
4. Interpretation in any `CartesianClosed C` with `I : B -> C`: types to
   objects, contexts to left-nested products ending in the terminal
   object (as `CwFSimple` reads `Γ.A` as `Γ × I A`), terms to morphisms
   by `bp_pair`, projections, `exp_lam` and evaluation. Substitution
   lemma, then soundness `ccc_sound` from `exp_beta`, `exp_eta`,
   `bp_pair_pr1`, `bp_pair_pr2`, `bp_unique` and terminal uniqueness.
5. The term model `pterm_cat`: objects the types, `hom A A'` the classes
   of terms of `A'` in context `[A]`, composition by substitution,
   laws from the substitution laws on classes. Products are `pprod`,
   the terminal object is `punit`, and exponentials are `parr` (A–T
   Propositions 103–105).
6. Completeness `ccc_complete`: interpret in the term model with `I :=
   pbase`. The interpretation of `t` is the class of `t` with its
   variable read through the projections (A–T p. 72). Hence equal
   interpretations give equal classes. Stated as an equality of
   classes, so no `Univalence` is needed.
7. Heyting algebras as thin CCCs: `heyting_preorder` from
   `lattice_le`, and `heyting_ccc` on `preorder_precategory` with meet,
   top and `himp` as product, terminal object and exponential. Uniqueness
   is free, since homs are propositions. Then a term gives an inequality
   (`ptm_heyting_le`), the proof-irrelevant shadow of soundness.

**Lemmas in build order.**

```coq
(* proposed: Logic/ProductLambda *)
Inductive ptype (B : Type) : Type :=
| pbase : B -> ptype B
| punit : ptype B
| pprod : ptype B -> ptype B -> ptype B
| parr : ptype B -> ptype B -> ptype B.
Global Instance ishset_ptype {B : Type} `{IsHSet B} : IsHSet (ptype B).
Definition ptype_hset (B : HSet) : HSet := Build_HSet (ptype B).
Fixpoint ptype_of_stype {B : Type} (A : stype B) : ptype B.
(* in a section over {B : HSet}, T := ptype_hset B *)
Inductive ptm : list T -> T -> Type :=
| pvar {Γ : list T} {A : T} : fvar Γ A -> ptm Γ A
| pstar {Γ : list T} : ptm Γ punit
| ppair {Γ : list T} {A A' : T} : ptm Γ A -> ptm Γ A' -> ptm Γ (pprod A A')
| pfst {Γ : list T} {A A' : T} : ptm Γ (pprod A A') -> ptm Γ A
| psnd {Γ : list T} {A A' : T} : ptm Γ (pprod A A') -> ptm Γ A'
| plam {Γ : list T} {A A' : T} : ptm (cons A Γ) A' -> ptm Γ (parr A A')
| papp {Γ : list T} {A A' : T} : ptm Γ (parr A A') -> ptm Γ A -> ptm Γ A'.
Definition PSub (Γ Δ : list T) : Type := forall A : T, fvar Γ A -> ptm Δ A.
Definition pren {Γ Δ : list T} {A : T} (t : ptm Γ A) (ρ : forall A, fvar Γ A -> fvar Δ A) : ptm Δ A.
Definition psubst {Γ Δ : list T} {A : T} (t : ptm Γ A) (σ : PSub Γ Δ) : ptm Δ A.
Definition pinst {Γ : list T} {A A' : T} (b : ptm (cons A Γ) A') (a : ptm Γ A) : ptm Γ A'.
Definition pwk {Γ : list T} {A A' : T} (t : ptm Γ A) : ptm (cons A' Γ) A.
Definition pzero {Γ : list T} {A : T} : ptm (cons A Γ) A := pvar (inr idpath : fvar (cons A Γ) A).
Inductive pconv : forall {Γ : list T} {A : T}, ptm Γ A -> ptm Γ A -> Type :=
  (* refl, sym, trans, congruences for ppair, pfst, psnd, plam, papp, and: *)
| pc_beta {Γ A A'} (b : ptm (cons A Γ) A') (a : ptm Γ A) : pconv (papp (plam b) a) (pinst b a)
| pc_eta {Γ A A'} (c : ptm Γ (parr A A')) : pconv (plam (papp (pwk c) pzero)) c
| pc_fst_beta {Γ A A'} (t : ptm Γ A) (u : ptm Γ A') : pconv (pfst (ppair t u)) t
| pc_snd_beta {Γ A A'} (t : ptm Γ A) (u : ptm Γ A') : pconv (psnd (ppair t u)) u
| pc_pair_eta {Γ A A'} (t : ptm Γ (pprod A A')) : pconv (ppair (pfst t) (psnd t)) t
| pc_unit_eta {Γ} (t : ptm Γ punit) : pconv t pstar.
Definition pqtm (Γ : list T) (A : T) : Type := Quotient (@pconv Γ A).
Definition pqcl {Γ : list T} {A : T} (t : ptm Γ A) : pqtm Γ A := class_of _ t.
Theorem pconv_subst {Γ Δ : list T} {A : T} {t t' : ptm Γ A} (σ : PSub Γ Δ)
  : pconv t t' -> pconv (psubst t σ) (psubst t' σ).
Definition ptm_of_ltm {Γ : list (stype_hset B)} {A : stype_hset B} (t : ltm B Γ A)
  : ptm (list_map ptype_of_stype Γ) (ptype_of_stype A).
Theorem pconv_of_lconv {Γ : list (stype_hset B)} {A : stype_hset B} {t t' : ltm B Γ A}
  : lconv t t' -> pconv (ptm_of_ltm t) (ptm_of_ltm t').
Definition pterm_cat : PreCategory.
Definition pterm_ccc : CartesianClosed pterm_cat.

(* in a section over {B : HSet} {C : PreCategory} (X : CartesianClosed C) (I : B -> C) *)
Fixpoint pty_interp (A : ptype B) : C.        (* exp_ob (ccc_exps C X _ _) at parr *)
Fixpoint pctx_interp (Γ : list (ptype B)) : C. (* prod_ob (ccc_prods C X) (pctx_interp Γ) _ *)
Definition ptm_interp {Γ : list (ptype_hset B)} {A : ptype_hset B} (t : ptm B Γ A)
  : hom (pctx_interp Γ) (pty_interp A).
Theorem ptm_interp_subst {Γ Δ : list (ptype_hset B)} {A : ptype_hset B} (t : ptm B Γ A)
  (σ : PSub Γ Δ)
  : {s : hom (pctx_interp Δ) (pctx_interp Γ) & ptm_interp (psubst t σ) = cat_comp s (ptm_interp t)}.
Theorem ccc_sound {Γ : list (ptype_hset B)} {A : ptype_hset B} {t t' : ptm B Γ A}
  : pconv t t' -> ptm_interp t = ptm_interp t'.
Theorem ccc_complete {A A' : ptype_hset B} (t t' : ptm B (cons A nil) A')
  (h : forall (C : PreCategory) (X : CartesianClosed C) (I : B -> C),
         ptm_interp X I t = ptm_interp X I t')
  : pqcl t = pqcl t'.

(* in a section over {H : Type} `{IsHeytingAlgebra H} *)
Definition heyting_preorder : Preorder := Build_Preorder H _ _.
Definition heyting_ccc : CartesianClosed (preorder_precategory heyting_preorder).
Corollary ptm_heyting_le {B : HSet} (v : B -> H) {Γ : list (ptype_hset B)} {A : ptype_hset B}
  (t : ptm B Γ A)
  : @pctx_interp B _ heyting_ccc v Γ ≤ @pty_interp B _ heyting_ccc v A.
```

**Already in Quince.**

- `Categories/CartesianClosed`: the record `CartesianClosed`
  (`ccc_terminal`, `ccc_isterminal`, `ccc_prods`, `ccc_exps`),
  `exp_functor`, `exp_adjunction`, `cartesian_closed_hset` (a test
  instance). `Categories/Exponential`: `BinProducts`, `prod_ob`,
  `bp_map`, `exp_lam`, `exp_beta`, `exp_unique`, `exp_eta`,
  `exp_lam_eval`, `exp_lam_natural` (A–T's Proposition 97).
  `Categories/BinProduct`: `bp_pair`, `bp_pair_pr1`, `bp_pair_pr2`,
  `bp_unique`. `Categories/Terminal`: `IsTerminal`.
- `Categories/Category`: `preorder_precategory`; composition
  `cat_comp f g` is diagrammatic (`f` then `g`).
- Section 17's arrow-only calculus: `SimpleTypes` (`stype`, `tarr`),
  `FreeSCwF` (`fvar`), `SimpleLambda` (`ltm`, `lren`, `lren_lren`),
  `SimpleLambdaSubst` (`lsubst`, `linst`, `lsubst_lsubst`,
  `lsubst_linst`), `SimpleConversion` (`lconv`, `lconv_subst`),
  `SimpleLambdaQuot` (`qtm`, `qsubst`, `qsubst_qsubst`,
  `qsub_merely_rep`), and the initiality `LambdaCwFInitial`. Copy
  their proof structure for `ptm`; the merely-representatives argument
  for substituting classes carries over.
- `TypeTheory/CwFSimple` (`simple_cwf`) reads contexts as products, the
  same nesting `pctx_interp` uses.

**Obstacles.**

- One definition per concept: `ptype` overlaps `stype`. The other
  option is to add `punit` and `pprod` to `stype` and update section
  17's dozen files, including the initiality proof. That is a larger
  batch, and the arrow-only cwf results would have to be restated. The
  hint proposes the separate type with the embedding and
  `pconv_of_lconv`.
- Order: the old row said the term model "is section 17's free
  cartesian closed category". That node (Gluing and normalisation by
  evaluation) is absent and comes later. This node builds the term
  model; the gluing node will need its freeness (initiality among CCCs
  with an interpretation of `B`), which is not in this row and can be a
  later sub-node. The row was reworded accordingly.
- A–T write composition right to left (`f ∘ g`); Quince's `cat_comp f g`
  is `g ∘ f`. Their `⟨f, g⟩` is `bp_pair f g`, and their `Λ(f)` is
  `exp_lam _ f`.
- Funext: `LambdaCwF` takes it and `SimpleLambdaQuot` does not. If the
  term model's laws need it, keep it a section hypothesis.
- `pconv` is an equivalence, never oriented as a reduction: the route
  uses only its quotient. Normalisation for this calculus, with unit
  and pairing `η`, belongs to section 17's gluing node.

**Split.** (a) `ptype`, `ptm`, substitution and its laws; (b)
conversion, quotient, the embedding of section 17's calculus; (c)
interpretation, substitution lemma, soundness; (d) term model,
completeness, Heyting algebras as thin CCCs. (a) is a port of three
existing files and is the largest.

**Landed** (2026-10-30): (a), as `Logic/ProductLambda` and
`ProductLambdaSubst`, named as proposed above except that renamings are
`PRen` and the weakening renaming `pwk_ren`; `pwk t` is
`pren t (pwk_ren Γ A'')`. Beyond the proposal: `psubst_pwk` and
`pinst_pwk`. The embedding of section 17's calculus, `ptype_of_stype`
and `ptm_of_ltm`, moves to (b) with `pconv_of_lconv`.

**Landed** (2026-10-30): (b), as `Logic/ProductConversion` (`pconv`
with constructors `pc_*`, `pconv_ren`, `pconv_subst`,
`pconv_subst_pointwise`, `pconv_inst`), `ProductLambdaQuot` (`pqtm`,
`pqcl`, `pqpair`, `pqfst`, `pqlam`, `pqapp`, `pqren`, `pqinst`,
`pqbeta`, `pqeta`, the projection and pairing laws, `pqunit_eta`) and
`ProductEmbedding` (`ptype_of_stype`, `fvar_map`, `ptm_of_ltm`,
`ptm_of_ltm_subst`, `pconv_of_lconv`, `pqtm_of_qtm`). Substitution of
a whole substitution of classes, section 17's `qsubst`, is not built;
the term model in (d) has one-variable contexts, where `pqinst`-style
recursion on one class suffices.

**Landed** (2026-10-30): (c), as `Logic/ProductInterp` (`pty_interp`,
`pctx_interp`, `pbang`, `pvar_interp`, `ptm_interp`, `psub_interp`,
`pren_interp`, `psub_interp_post`, `psub_interp_id`,
`pren_interp_pwk`, `ptm_interp_pren`, `ptm_interp_pwk`,
`ptm_interp_psubst`) and `ProductSound` (`ptm_interp_pinst`,
`ccc_sound`, `pqtm_interp`). The substitution lemma is stated with the
reading of the substitution, `cat_comp (psub_interp σ) (ptm_interp t)`,
not the proposed Σ-type. The product laws `bp_pair_precomp` and
`bp_pair_bp_map`, first proved here, moved to `Categories/BinProduct`
and `Categories/Exponential` on 2026-11-01 (defect S7-15). No Funext. For (d), `ccc_complete` needs `ptm_interp` in the term model
equal to a term's class read through `pctx_interp (cons A nil)`
`= 1 × A`, so the term model's hom from `1 × A` must be related to
terms in context `[A]` by the projection `bp_pr2`.

**Split again** (2026-10-30): (d) into (d1) the term model and its
cartesian closed structure, (d2) completeness (Route step 6), (d3)
Heyting algebras as thin CCCs (step 7), which needs only (c).

**Landed** (2026-10-30): (d1), as `Logic/ProductTermModel`: one-variable
substitution `psub1`, `psubst1 t u` (`t[u/x]`) with `psubst1_var` and
`psubst1_psubst1`, on classes `pqsubst1`; `pterm_cat`, whose hom from
`A` to `A'` is `pqtm B (cons A nil) A'` and whose `cat_comp f g` is
`pqsubst1 g f`; `isterminal_pterm`, `pterm_pr1`, `pterm_pr2`,
`pterm_prods`, `pterm_eval`, `pterm_curry`, `pterm_exps`, `pterm_ccc`.
`bp_pair` and `exp_lam` compute to `pqpair` and `pterm_curry` (the
contractions are `Defined`), so for (d2) the interpretation of a term
in `pterm_ccc` reduces on representatives. No Funext. For (d2):
`pty_interp pterm_ccc pbase A` is `A` only up to a path built by
induction on `A`, and `pctx_interp [A]` is `pprod punit A`; plan the
statement so that transport along that path is avoided or confined to
one lemma.

**Landed** (2026-10-30): (d2), as `Logic/ProductComplete`: `pqsubst`
(a class under a term substitution) with its laws; in `pterm_ccc` with
`I := pbase`, `pty_term : pty_interp A = A` by induction; `ptuple Γ`,
the tuple of `Γ`'s variables; the readback `pread`, transport along
`pty_term` then substitution of `ptuple`; `pread_interp : pread
(ptm_interp t) = pqcl t` for every context; `ccc_complete` and, with
soundness, `ccc_complete_iff`. Transport lemmas `tr_*` are proved by
path induction over a generic `X = A` and applied at `pty_term A`;
generalizing `pty_interp A` in the goal fails, because `cbn` leaves it
unfolded inside implicit arguments. No Funext. (d3) remains.

**Landed** (2026-10-30): (d3), as `Logic/ProductHeyting`: for any
preorder with a greatest element, meets and an exponential,
`thin_isterminal`, `thin_binproduct`, `thin_prods`, `thin_exponential`
and `thin_ccc`; `heyting_preorder`, `heyting_ccc` (top, `⊓`, `himp`),
`ptm_heyting_le` as proposed, and `ptm_heyting_valid` (a closed term of
`A` gives `⟦A⟧ = ⊤`); in `Bool`, `true → false` has no closed term
(`ptm_heyting_unprovable`). Source: A–T, the example after
Definition 78, p. 55, which states it for Boolean algebras. No Funext.
The node is complete.

**Landed** (2026-11-16): (d2b), as `Logic/ProductTermInterp`: the
projection substitution `pproj Γ : PSub Γ [⟦Γ⟧]` (the last variable to
`π₂ x` transported along `pty_term`, an earlier one to its projection
with `π₁ x` substituted); `ptuple_pproj`, `ptuple Γ[pproj Γ] ∼ x` by
the pair and unit η-laws; `pread_pproj`, so substituting the
projections undoes `pread`; `ptm_interp_term`, the paper's
`⟦Γ ⊢ t : T⟧ = [x, t[πᵢx/xᵢ]]` with the interpretation transported
along `pty_term`, from `pread_interp` with no new induction on terms;
`term_model_complete`. No Funext.

**Checked against.** Abramsky and Tzevelekos, arXiv 1102.1313v1,
pp. 66–73, text, p. 70 rendered; Lambek and Scott not read (closed);
the statements typechecked at `05b6a89`.

## Subobjects and regular logic

This file had no section for these rows until 2026-11-16, though
several link it; the rows' own Sources cells carry their plans.

**Landed** (2026-11-16): (a2), as `Logic/SubobjectIso`: `SubIso S T`,
an isomorphism of domains with `i ; T = S` (the type `sub_equiv_iso`
of `Logic/Subobject` returns); `sub_le_of_iso`, `sub_ge_of_iso`;
`ishprop_subiso` (by `path_iso` and `T`'s monic);
`sub_equiv_iso_equiv : (S ≤ T) * (T ≤ S) <~> SubIso S T` by
`equiv_iff_hprop`, and Theorem `sub_equiv_iff_iso`. No Funext.

**Landed** (2026-11-16): (b1b), as `Logic/SubobjectMonic`, over
`sub_postcomp` of `Logic/SubobjectExists` (no images): `sub_postcomp_adj`
(`∐_m K ≤ T <-> K ≤ m^*T`, from `sub_le_pull` and `sub_pull_factor`),
`sub_pull_postcomp` (`m^*∐_m K ≤ K`, by `m` monic), and
`sub_le_postcomp_pull` (`U` through `m` gives `U ≤ ∐_m m^*U`), which
gives Frobenius's hard half. Beck-Chevalley takes any `IsPullback`
square, wrapped as a `PullbackOf` to use `pb_lift`. Write `ap (fun z :
hom _ a => cat_comp z m)`: without the binder's type, `ap` leaves the
category's instances unsolved.

**Landed** (2026-11-16): (b2a2), as `Logic/RegularCoproducts`:
`SubCoproducts PB`, a Σ-family `(∐_u; adjunction)` for every `u`, with
`sub_coprod`, its unit, counit and `sub_coprod_mono`;
`factors_iff_top_le_pull` (`u` through `S` iff `⊤ ≤ u^*S`) turns the
unit into `im_factor` and transposition into `im_least`. Stability is
Beck-Chevalley at `⊤` then `sub_le_top`. `subcoproducts_of_simple`
composes `sub_postcomp_adj` along the graph `bp_pair u id` (monic by
`ismonic_cancel` against `bp_pr2`) with the projection's adjoint, by
`iff_compose`, `sub_pull_comp` and `sub_pull_path_le`.

**(b2a2b) split.** (b2a2b1) landed as `Logic/SubobjectFibration`:
the total category `sub_total` of pairs `(I, S)`, a morphism the base
map `u` with `FactorsThrough (S·u) T`, so equality is on `.1`
(`path_sub_total_hom`); `sub_proj`, cartesian morphisms by
`iscartesian_sub_iff` (`u^*T ≤ S`), `sub_cleaving` by `sub_pull`.
Plans for the rest:

- (b2a2b2) landed as `Logic/RegularSimple`: the square of the graph
  of `u`, `w × id` and `⟨q₁, q₂⟩` is a pullback (`graph_ispullback`),
  so `sub_postcomp_bc_ge` applies; `simple_postcomp_le` compares
  `∐_π ∘ ⟨q₁, q₂⟩_!` with `∐_{q₁}`.
- (b2a2b3) landed as `Logic/SubobjectReflection`: `sub_incl`, fibred
  by `ispullback_sub_cartesian`; a fibred left adjoint as vertical
  universal arrows (`SubReflection`, uniqueness free by
  `contr_vertical_factor`), with `refl_functor` and `refl_adjunction`
  derived; `Categories/Adjunction` served unchanged, and no general
  fibred adjunction was defined. A cartesian arrow morphism is not a
  chosen pullback, so stability is used with `im (pb_pr1) ≤ im f`
  from the comparison map.
- (b2a2b4) landed (2026-11-16) as `Logic/SubobjectFibres` and
  `RegularFibration`. The fibres of `sub_proj` are read as subobjects by
  `sub_fib_val` (a transport along the object's path) and
  `sub_fib_le_iff`; reindexing by `sub_cleaving` is `sub_pull` along
  `u ∘ id`, compared with `sub_pull_path_le`. Equality is
  `sub_postcomp` along `δ`, monic as a section of `π₁`; its
  Beck-Chevalley needs the square of `δ` over `s × 1` to be a pullback
  (`hd_diag_ispullback`). The base products are `pbprod_binproduct`, so
  that `fext_beck_chevalley` and `fext h = hd_times BP b h` apply by
  conversion.

**Landed** (2026-11-16): (c1b), as `Logic/SortedRegularSyntax` and
`SortedRegularCalculus`. Variables are `(sort, name)` pairs, decided by
`dec_svar` from the sorts' `DecidablePaths`; terms are indexed by their
sort, so (T1)-(T3) need no typing judgement. Substitution is Butz's,
without renaming, and `Substitutable` is rule 1.4's side condition; the
free variables of `φ[b/y]` are bounded by `ffree_sfsubst` alone, so
`sderiv_fv` needs no substitutability. For (c3b): contexts are lists
and may repeat a variable (rules 1.3 and 2.3's first half cons without
a check), so the interpretation of a context should read a variable at
its first occurrence; 2.3's second half has `y ∉ F`.

**Landed** (2026-11-16): (e2d), as `Logic/SortedCoherentSyntax`,
`SortedCoherentCalculus` and `SortedCoherentDerived`, over (c1b)'s terms
and `SVar`. A proposition context is a list whose head is Jacobs's
rightmost entry, so his `Θ, φ` is `φ :: Θ` and cut ends in `Θ' ++ Θ`;
`scd_shift` moves a proposition by exchanges, with `app_assoc` rewritten
in the derivation's type. Every rule whose conclusion does not inherit
well-formedness carries it (`CFvIn`, `CtxFvIn`, `TFvIn`), and
`scfree_scfsubst_keep` lets `∃` introduction and replacement go without
it. For (e3g): add `⊃` and `∀` to `scform` in a new file, as (e3c) did
over (e2a), and reuse `scderiv`'s rules; a soundness theorem would read
the context as (c3b) does, at a variable's first occurrence.

**Landed** (2026-11-16): (e3f), as `Logic/LogosConverse`, over any chosen
binary products `BP`, with the hyperdoctrine on `Subobject` a hypothesis
whose order, meets, top and reindexing are fixed to the subobjects' and
whose joins, bottoms, implication and quantifiers are variables. Its `∃`
is `SimpleCoproducts` as it stands, and `hd_ex_bc` is `SimpleCoproductsBC`
by conversion (`hd_times BP a w` is `prod_map_l BP w a`). `∀_u` uses the
graph subobject, not `eq`; the counit and the universal property are
proved through `sub_le_pull` and `sub_pull_factor` on morphisms, not by
order algebra. `join` and `bot` must be written `@join _ (jn c)`, since a
section variable is not an instance.

**Landed** (2026-11-16): (e3g), as `Logic/SortedFirstOrderSyntax`,
`SortedFirstOrderCalculus` and `SortedFirstOrderDerived`. `sfoform` is
`scform` with `sfoimp` and `sfoall`, a new inductive, not a wrapper, and
`sfoderiv` repeats `scderiv`'s rules; `sfoderiv_of_scderiv` maps a coherent
derivation over the axioms `sfo_of_coh A`. `∀` introduction asks `x ∉ Γ`
and `Θ` well formed in `Γ`, as `∃` elimination does. The mates take `∀`
elimination or `∃` introduction at the variable itself, with
`fosubstitutable_self` and `sfosubst_self` (Funext). In an Example, give a
rule's contexts (`Γ := ...`, `Θ := nil`): `fun x e => inl e` and `tt` do
not fix them. For Hyperdoctrines (b2) and a soundness theorem: read the
context as (c3b) does, at a variable's first occurrence.

**Landed** (2026-11-16): (c3b), as `Logic/SortedSemantics`,
`SortedSubstitution` and `SortedSoundness`. A context is read as nested `pbprod_ob`s, the head
last; `ctx_proj` reads a variable at its first occurrence, and every
interpretation takes the proof that the free variables lie in the
context, so lemmas quantify over those proofs (`ctx_proj_irr`,
`sinterp_term_irr`, `sinterp_irr`). One renaming lemma,
`sinterp_rename`, for any arrow `ρ` between contexts that reads each
free variable as the target does (`Agree`), gives Lemma 3.3, weakening
along `sctx_incl` and proof irrelevance; Lemma 3.4 is `sinterp_subst` for
any `ρ` reading `y` as `b`, and rule 1.4 uses `ctx_subst_mor`. Rule
2.3's first half, with `y` possibly in `F`, goes through
`sinterp_ex_unit`, the arrow doubling the head. Unification here is
slow: give `term_unique`, `assoc`, `pbpair_comp`, `famtup_comp` and the
contexts of the induction hypotheses explicitly, or a step can run out
of memory.

**Landed** (2026-11-16): (d2c2), as `Logic/RegularClasses`,
`RegularClassCat` and `RegularClassLimits`, one-sorted like (d2c).
Classes are `Quotient` by the truncated relation `rpeq`, so
`related_quotient_paths` reads an equation back as a derivation;
functionality on classes, `rfun_cls`, is a `Quotient_rec` into `HProp`
(Univalence) that computes to `merely (RFunctional p q γ)`. A morphism
is a class with that proof, compared by `path_sigma_hprop`; write
`refine (path_sigma_hprop _ _ _)`, since `apply` and a named wrapper
fail to unify with the unfolded hom type. Universal properties go along
the fully faithful comparison functor (`Categories/FullyFaithfulLimits`)
after `rt_cls_surj` puts each object in its image. Further limits on
classes (pullbacks, equalisers) would go the same way.

**Landed** (2026-11-16): (d4c), as `Logic/RegularKernelCoeq`: any
kernel pair of `e ; m`, `m` monic, is one of `e`, and two pullbacks of a
cospan map to each other over the projections, so `iscoequalizer_compare`
moves (d3e2)'s `iscoequalizer_rt_cover` to every kernel pair; `fac_comm`
of `rt_factorisation` gives `e ; m = {φ}`. Over (d2c2)'s class objects
the image is a function of the class, so the coequalisers could be
chosen there, not only merely.

**Landed** (2026-11-16): (d5e1), as `Logic/RegularClassRegular`,
`RegularMereTransfer` and `Categories/FullyFaithfulPullbacks`. Butz's
pullback formula `rpb_form φ γ` and the image `∃x̄ φ°` read only the
morphisms' formulas, so `rcls_lift2` and a one-argument `Quotient_rec`
give them on classes. Every property (universal property, regular epi,
monic, an equation of morphisms) is a proposition, so a proof reduces to
representatives by `ff_surj_ind` (objects, from `rt_cls_surj`),
`ff_hom_ind` (morphisms, from fully faithfulness) and
`Quotient_ind_hprop`; after them the goal is a β-redex, so `cbv beta`
before `rewrite`. In an `Ltac`, name no hypothesis inside a `rewrite`
term: names are resolved when the tactic is defined. (d5e2) plan: the
generic chain (`RegularGenericPower` to `RegularCompleteness`) takes
`R : IsRegular (rt_cat T)` and tests factoring against objects of
`rt_cat`; redo it over a regular `D` with a fully faithful `F` from
`rt_cat` onto objects merely, test objects `F c`, then instantiate at
`rtc_regular`.

**Landed** (2026-11-16): (d5e2). The chain `RegularGenericPower` to
`RegularCompleteness` now takes a regular `D` and `E : FFOnto (rt_cat T)
D` (`Categories/FullyFaithfulPullbacks`); `X` is `F {x | ⊤}`, `rt_sub φ`
the image of `{x̄ | φ}`'s inclusion followed by the comparison. Test
objects stay arbitrary in `D` (the ∃ case uses the domain of `⟦φ⟧`); only
`factors_ff_incl_*` reduce them to images, with `ff_surj_ind` and
`ff_hom_ind`, then `factors_ff_iff` of `Logic/SubobjectFullyFaithful`.
An `Ltac` that reverts hypotheses must take their names as arguments.
`reg_completeness` uses `rtc_regular`; `reg_completeness_rt` is the
identity instance.

**Landed** (2026-11-16): Hyperdoctrines (b2), as
`Logic/ProductClosedPowerset` and `SetModelFibration`. The general file
takes any `j : X -> HSet` with `pr` and equivalences
`pe : j (pr a b) <~> j a * j b`; `pcp_isbinproduct` is `Defined` so that
`hd_times` and `hd_diag` compute to `pcp_pair`, and the proofs go through
`pcp_pr1_pair`, `pcp_pr2_pair` and `pcp_pair_eta`. `sm_app_equiv` is
built with `equiv_adjointify` from `sm_split` to `sm_join`, so its
inverse, the pairing, computes on concrete sequences. A soundness theorem
for the sorted first-order calculus in this fibration would read a
context as (c3b) does; no row asks for it yet.

## Subobjects and regular logic (a3)

Continues (a), (b2a2b1) (`Logic/SubobjectFibration`) and (c2)
(`Logic/FinitePowers`). Ready.

**Statements.**

- F1. Jacobs (1999), Lemma 1.7.5, p. 74: for categories `A`, `B` with
  pullbacks and a pullback-preserving functor `K : A → B`, `K` extends
  to morphisms of fibrations from the subobject fibration of `A` to
  that of `B`, and from the codomain fibration of `A` to that of `B`.
- F2. Jacobs (1999), Example 1.8.3 (iii), p. 81: for a finite-limit
  preserving functor `F : A → B` between categories with finite limits,
  the induced morphisms of codomain and subobject fibrations preserve
  fibred finite limits. Fibrewise, this is: (F2a) each
  `Sub(I) → Sub(F I)` preserves `⊤` and `∧`; (F2b) each
  `A/I → B/F I` preserves the terminal object `id_I` and pullbacks.
- F3. Jacobs (1999), p. 184 (unnumbered paragraph on conditional
  equations): in a model `M` in `B` with finite limits,
  `Eq(M(M_1), M(M'_1)) ∧ ⋯ ∧ Eq(M(M_n), M(M'_n))` in `Sub(M(Γ))` is
  isomorphic to the single equaliser of the two context morphisms
  `M(⟨M_1, …, M_n⟩), M(⟨M'_1, …, M'_n⟩) : M(Γ) ⇉ M(σ_1 × ⋯ × σ_n)`.

Butz (BRICS LS-98-2), pp. 10-11, gives F2a for a regular functor, by the
same remark that a functor preserving pullbacks preserves monos.

Departures. Quince states "preserves finite limits" as preserving the
terminal object and pullback squares (`PreservesPullbacks` below);
`Categories/Continuity` has `PreservesLimits` for all small limits,
which is more than the row needs. `Eq(u, v)` is the pullback of the
diagonal along `⟨u, v⟩` (`sub_equalizer`), since Quince's subobjects do
not carry a chosen equaliser. Quince's `fpow` is one-sorted, so F3 is
given twice: for two equations into different objects (lemma 18) and
for `n` equations into one object `X` (lemma 20). Jacobs's many-sorted
form follows from lemma 18 by induction on `n`.

**Route.**

1. A morphism `m` is monic iff the square with `m` on two sides and
   identities on the others is a pullback (Butz p. 10). So a
   pullback-preserving functor preserves monos.
2. `sub_fmap S := F(S)`; monotone by functoriality; `⊤` since
   `F id = id`.
3. `F` carries the chosen pullback of `S` along `u` to a pullback
   square in `B`, which compares both ways with `B`'s chosen pullback of
   `F S` along `F u`. Meets: `sub_meet S T` is the chosen pullback of
   `T` along `S`, composed with `S` (`Logic/Subobject`), so step 3
   gives `sub_fmap_meet`.
4. The total functor on `sub_total`: objects `(c, S) ↦ (F c, F S)`,
   morphisms by `fmor`. Cartesian maps are those with
   `sub_pull f T ≤ S` (`iscartesian_sub_iff`), and step 3 carries this
   inequality across.
5. The codomain part: `arrow_fmap` on `arrow_category`; cartesian maps
   are the pullback squares (`iscartesian_pullback`,
   `pullback_iscartesian`), preserved by hypothesis.
6. The fibres of the codomain fibration are slices. A square in `A/I`
   is a pullback there iff it is one in `A` (lemma 2 of (b2b4)), so
   `slice_fmap` preserves pullbacks; it sends `id_I` to `F id_I = id`,
   terminal by lemma 1 of (b2b4).
7. Equalisers: `h` factors through `sub_equalizer u v` iff
   `h · u = h · v` (`factors_diag` and the pullback's universal
   property). Both sides of F3 then have the same generalised elements:
   `h` factors through each equaliser iff `h` factors through the
   equaliser of the tuples, by `pbpair_pr1`, `pbpair_pr2` and
   `ftuple_proj`. For lemma 20, induct on `n`, matching `sub_meets` with
   `ftuple` (both recurse on the last coordinate).

Test: for `n = 0` both sides of lemma 20 are `⊤`, since any two maps
into `X^0 = 1` agree (`sub_meets_zero` below; the right side by hand).

**Lemmas in build order.**

1. `F` preserves pullback squares.

```coq
Definition PreservesPullbacks {C D : PreCategory} (F : Functor C D) : Type
  := forall (a b c P : C) (f : hom a c) (g : hom b c) (p1 : hom P a) (p2 : hom P b),
       IsPullback f g p1 p2 -> IsPullback (fmor F f) (fmor F g) (fmor F p1) (fmor F p2).
```

2. `m` monic iff its kernel square of identities is a pullback.

```coq
Lemma ismonic_iff_ispullback_id {C : PreCategory} {a c : C} (m : hom a c)
  : IsMonic m <-> IsPullback m m (cat_id a) (cat_id a).
```

Lemmas 3-10 are in a section with
`Context {C D : PreCategory} (F : Functor C D) (pres : PreservesPullbacks F).`,
and from lemma 6 on also `(PB : Pullbacks C) (PB' : Pullbacks D)`.

3. `F` preserves monos.

```coq
Lemma ismonic_fmor {a c : C} {m : hom a c} : IsMonic m -> IsMonic (fmor F m).
```

4. The map on subobjects, and 5. its monotonicity (proved in the
   scratch file as shown).

```coq
Definition sub_fmap {c : C} (S : Subobject c) : Subobject (F c)
  := Build_Subobject (F (sub_dom S)) (fmor F (sub_mor S)) (ismonic_fmor (sub_monic S)).

Lemma sub_fmap_mono {c : C} {S T : Subobject c} : S ≤ T -> sub_fmap S ≤ sub_fmap T.
Proof.
  intros [k p]. exists (fmor F k). exact ((fmor_comp F k (sub_mor T))^ @ ap (fmor F) p).
Defined.
```

6. `F ⊤ = ⊤`, one direction (the other is `sub_le_top`).

```coq
Lemma sub_fmap_top (c : C) : sub_top (F c) ≤ sub_fmap (sub_top c).
```

7. `F(u^* T) = (F u)^* (F T)`, and 8. `F(S ∧ T) = F S ∧ F T`.

```coq
Lemma sub_fmap_pull {c' c : C} (u : hom c' c) (T : Subobject c)
  : (sub_fmap (sub_pull PB u T) ≤ sub_pull PB' (fmor F u) (sub_fmap T))
    * (sub_pull PB' (fmor F u) (sub_fmap T) ≤ sub_fmap (sub_pull PB u T)).

Lemma sub_fmap_meet {c : C} (S T : Subobject c)
  : (sub_fmap (sub_meet PB S T) ≤ sub_meet PB' (sub_fmap S) (sub_fmap T))
    * (sub_meet PB' (sub_fmap S) (sub_fmap T) ≤ sub_fmap (sub_meet PB S T)).
```

9. The functor between total categories, over `F`; its identity and
   composition laws are proved in a scratch file by
   `path_sub_total_hom` and `fmor_id`, `fmor_comp`.

```coq
Definition sub_total_fmap_ob (X : sub_total C) : sub_total D := (F X.1; sub_fmap X.2).

Definition sub_total_fmap_mor {X Y : sub_total C} (m : hom X Y)
  : hom (sub_total_fmap_ob X) (sub_total_fmap_ob Y)
  := (fmor F m.1; (fmor F m.2.1;
       (fmor_comp F _ _)^ @ ap (fmor F) m.2.2 @ fmor_comp F _ _)).

Definition sub_total_fmap : Functor (sub_total C) (sub_total D)
  := Build_Functor _ _ sub_total_fmap_ob (@sub_total_fmap_mor)
       sub_total_fmap_id (@sub_total_fmap_comp).

Example sub_total_fmap_over (X Y : sub_total C) (m : hom X Y)
  : (fmor sub_total_fmap m).1 = fmor F m.1 := idpath.
```

10. It preserves cartesian morphisms (F1, subobject part).

```coq
Lemma iscartesian_sub_total_fmap {X Y : sub_total C} (m : hom X Y)
  : IsCartesian (sub_proj C) m -> IsCartesian (sub_proj D) (fmor sub_total_fmap m).
```

11. The functor on arrow categories, and 12. it preserves cartesian
    morphisms (F1, codomain part). Same section, without `PB`, `PB'`.

```coq
Definition arrow_fmap : Functor (arrow_category C) (arrow_category D).

Lemma iscartesian_arrow_fmap {X Y : arrow_category C} (m : hom X Y)
  : IsCartesian codomain_functor m -> IsCartesian codomain_functor (fmor arrow_fmap m).
```

13. The fibre functor `A/I → B/F I`, 14. preserving the terminal object
    and 15. pullbacks (F2b). Section
    `` Context `{Funext} {A B : PreCategory} (F : Functor A B) (pres : PreservesPullbacks F) (I : A). ``

```coq
Definition slice_fmap_ob (f : slice A I) : slice B (F I) := (F f.1; fmor F f.2).

Definition slice_fmap_mor {f g : slice A I} (s : hom f g)
  : hom (slice_fmap_ob f) (slice_fmap_ob g)
  := (fmor F s.1; ap (fmor F) s.2 @ fmor_comp F s.1 g.2).

Definition slice_fmap : Functor (slice A I) (slice B (F I)).

Lemma slice_fmap_terminal
  : IsTerminal (C := slice B (F I)) (slice_fmap_ob (exist (fun a : A => hom a I) I (cat_id I))).

Lemma slice_fmap_ispullback {a b c P : slice A I} (f : hom a c) (g : hom b c)
  (p1 : hom P a) (p2 : hom P b)
  : IsPullback f g p1 p2
    -> IsPullback (slice_fmap_mor f) (slice_fmap_mor g) (slice_fmap_mor p1) (slice_fmap_mor p2).

Example slice_fmap_mor_over `{Funext} {A B : PreCategory} (F : Functor A B) (I : A)
  {f g : slice A I} (s : hom f g) : (slice_fmap_mor F I s).1 = fmor F s.1 := idpath.
```

Lemmas 16-20 are in a section with
`Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C).`

16. `Eq(u, v)`, and 17. its generalised elements.

```coq
Definition sub_equalizer {a b : C} (u v : hom a b) : Subobject a
  := sub_pull PB (pbpair tz PB u v) (sub_diag tz PB b).

Lemma factors_sub_equalizer {a b x : C} (u v : hom a b) (h : hom x a)
  : FactorsThrough h (sub_equalizer u v) <-> cat_comp h u = cat_comp h v.
```

18. F3 for two equations: `Eq(u_1, v_1) ∧ Eq(u_2, v_2) = Eq(⟨u_1, u_2⟩, ⟨v_1, v_2⟩)`.

```coq
Lemma sub_equalizer_meet {a b1 b2 : C} (u1 v1 : hom a b1) (u2 v2 : hom a b2)
  : (sub_meet PB (sub_equalizer u1 v1) (sub_equalizer u2 v2)
     ≤ sub_equalizer (pbpair tz PB u1 u2) (pbpair tz PB v1 v2))
    * (sub_equalizer (pbpair tz PB u1 u2) (pbpair tz PB v1 v2)
       ≤ sub_meet PB (sub_equalizer u1 v1) (sub_equalizer u2 v2)).
```

19. Finite meets over `Fin n`, recursing on the last coordinate as
    `ftuple` does, and 20. F3 for `n` equations into one object.

```coq
Fixpoint sub_meets {a : C} (n : nat) : (Fin n -> Subobject a) -> Subobject a
  := match n return (Fin n -> Subobject a) -> Subobject a with
     | 0%nat => fun _ => sub_top a
     | S n => fun S => sub_meet PB (sub_meets n (fun i => S (inl i))) (S (inr tt))
     end.

Lemma sub_equalizer_ftuple {a X : C} {n : nat} (u v : Fin n -> hom a X)
  : (sub_meets n (fun i => sub_equalizer (u i) (v i))
     ≤ sub_equalizer (ftuple tz PB X u) (ftuple tz PB X v))
    * (sub_equalizer (ftuple tz PB X u) (ftuple tz PB X v)
       ≤ sub_meets n (fun i => sub_equalizer (u i) (v i))).

Example sub_meets_zero {a : C} (S : Fin 0 -> Subobject a) : sub_meets 0 S = sub_top a
  := idpath.
```

**Already in Quince.** `Logic/Subobject` (`Subobject`, `sub_meet`,
`sub_top`, `Pullbacks`); `Logic/SubobjectPullback` (`sub_pull`);
`Logic/SubobjectImage` (`FactorsThrough`, `factors_top`,
`factors_le`); `Logic/SubobjectStable` (`factors_meet`);
`Logic/SubobjectFibration` (`sub_total`, `sub_proj`,
`path_sub_total_hom`, `iscartesian_sub_iff`); `Categories/Comma`
(`arrow_category`); `Categories/CodomainFibration` (`codomain_functor`,
`iscartesian_pullback`, `pullback_iscartesian`);
`Categories/CartesianMorphism` (`IsCartesian`); `Categories/Slice`
(`slice`); `Categories/Equalizer` (`IsPullback`); `Logic/FinitePowers`
(`pbpair`, `pbpair_pr1`, `pbpair_pr2`, `sub_diag`, `factors_diag`,
`fpow`, `ftuple`, `ftuple_proj`). For the semantic special case,
`Logic/RegularSoundness` has `factors_req` and `factors_reqs`
(`h` factors through the interpretation of `⋀ s_i = t_i` iff
`h · s_i = h · t_i` for each `i`), which a session can cite for F3 on
interpreted terms. Quince lacks: preservation of pullbacks, the maps of
fibrations induced by a functor, the slice's finite limits (lemmas 1-3
of (b2b4)), and a named equaliser subobject.

**Obstacles.** None classical. `IsPullback` is a property, but
`sub_fmap_pull` compares two pullbacks, so prove it with the chosen
`pb_lift` and `pb_hom_unique`, not by transport. The functor laws of
`sub_total_fmap` need `sub_total_fmap` transparent (a `Defined`
functor), or `sub_total_fmap_over` fails. (`pitfalls.md`, Other tactics:
cbn, rewrite, change and apply) applies to the `fmor_comp` chains.

**Split.**

- (a3x1) Lemmas 1-12 and 16-20: subobject and codomain morphisms of
  fibrations, the equaliser form of F3. Jacobs Lemma 1.7.5, p. 74;
  Example 1.8.3 (iii), p. 81 (subobject part); p. 184; Butz pp. 10-11. One
  or two files.
- (a3x2) Lemmas 13-15: the codomain fibres. Needs (b2b4x1) for the
  slice's terminal object and pullbacks. Jacobs Example 1.8.3 (iii),
  p. 81 (codomain part).

**Faults in the source.** Jacobs's Example 1.8.3 (iii), p. 81, cites
"Proposition 1.7.5"; the result is Lemma 1.7.5 on p. 74. Checked on both
rendered pages.

**Checked against.** Jacobs, *Categorical Logic and Type Theory*, pp. 74,
81, 184 (rendered pages); Butz, BRICS LS-98-2, pp. 10–11 (rendered pages).
Jacobs's printed pages are PDF − 19; Butz's (BRICS LS-98-2) are PDF − 10.
UniMath is cited at commit `5ed6c6b7` by file and line. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Subobjects and regular logic (b2b3)

Continues (b2b2) (`Logic/KernelPair`, `Logic/KernelPairImage`). Ready.
A short hint: Butz gives a complete proof.

**Statements.** Butz (BRICS LS-98-2), Lemma 2.3, p. 3, in a regular
category in the sense of Definition 2.2, p. 3 (finite limits,
coequalisers of kernel pairs, regular epis stable under pullback):

- F1. (i) a regular epi is the coequaliser of its kernel pair;
- F2. (ii) a regular epi that is mono is an isomorphism;
- F3. (iii) the composite of two regular epis is a regular epi;
- F4. (iv) if `g ∘ f` and `f` are regular epis, so is `g`.

**Proof.** Butz, pp. 3-5, follow it. The proof of (i) goes through a
second coequaliser `e'` of the kernel pair and an inverse pair of
comparison maps; in Quince it is shorter to check the coequaliser
property of `e` against the kernel pair directly: a map that
coequalises the kernel pair coequalises `g1, g2` (they factor through
the kernel pair by its universal property), so it factors through
`e`. Parts (i), (ii) and (iv) need only pullbacks, (ii) none at all;
(iii) needs stability, where Butz's step that the canonical map
`e ×_{E'} e` is epi is Quince's `isepi_kernel_pair_map`. Gaps: in (iii) and (iv) Butz leaves the
uniqueness of the factor implicit; it holds because `e' e`, respectively
`f`, is epi (`isepi_regular_epi`). The proof of (iv) uses only that `f`
is epi. Quince's `IsRegularEpi` is a mere proposition, so start each
proof with `strip_truncations` on the hypotheses; the goal is a mere
proposition (`pitfalls.md`, Other tactics: truncations, destruct and
induction).

**Lemmas.** Section `` Context `{Funext} {C : PreCategory}. ``;
none of the statements uses `Funext`, so drop it unless a proof needs
it.

```coq
Lemma iscoequalizer_kernel_pair (PB : Pullbacks C) {a b : C} {e : hom a b}
  (R : IsRegularEpi e)
  : IsCoequalizer (pb_pr1 (PB _ _ _ e e)) (pb_pr2 (PB _ _ _ e e)) e.

Lemma isiso_regular_epi_monic {a b : C} {e : hom a b}
  (R : IsRegularEpi e) (m : IsMonic e) : IsIso e.

Lemma isregularepi_comp (PB : Pullbacks C) (st : RegularEpiPullbackStable PB)
  {a b c : C} {e : hom a b} {e' : hom b c}
  (R : IsRegularEpi e) (R' : IsRegularEpi e') : IsRegularEpi (cat_comp e e').

Lemma isregularepi_cancel (PB : Pullbacks C) {x y z : C} {f : hom x y} {g : hom y z}
  (Rfg : IsRegularEpi (cat_comp f g)) (Rf : IsRegularEpi f) : IsRegularEpi g.
```

One more lemma, used by (b2b4): a regular epi followed by an iso is a
regular epi.

```coq
Lemma isregularepi_comp_iso {a b c : C} {e : hom a b} {i : hom b c}
  (R : IsRegularEpi e) (I : IsIso i) : IsRegularEpi (cat_comp e i).
```

Test, proved in a scratch file:

```coq
Example isregularepi_id_example {C : PreCategory} (a : C)
  : IsRegularEpi (cat_id a).
Proof.
  apply (isregularepi_coequalizer (g1 := cat_id a) (g2 := cat_id a)).
  split; [reflexivity|].
  intros c h _. apply (Build_Contr {k : hom a c & cat_comp (cat_id a) k = h} (h; id_left h)).
  intros [k p]. srapply path_sigma_hprop. exact (p^ @ id_left k).
Defined.
```

**Already in Quince.** `Logic/RegularEpi` (`IsRegularEpi`,
`isregularepi_coequalizer`, `isepi_regular_epi`,
`RegularEpiPullbackStable`); `Categories/Coequalizer`
(`IsCoequalizer`); `Logic/KernelPair` (`kernel_pair_map`,
`isepi_kernel_pair_map`, `pullback_square_epi`);
`Categories/MonicEpi` (`isepi_comp`).

**Checked against.** Butz, BRICS LS-98-2, p. 3 (rendered pages), pp. 3–5
(page text). Jacobs's printed pages are PDF − 19; Butz's (BRICS LS-98-2) are
PDF − 10. UniMath is cited at commit `5ed6c6b7` by file and line. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Subobjects and regular logic (b2b4)

Continues (b2b2). Ready; part x2 needs (b2b3).

**Statements.**

- F1. Butz (BRICS LS-98-2), Exercise E.9, p. 33: for a regular category
  `C`, the slice `C/C'` is regular for each object `C'`.
- F2. Butz, Exercise E.8, p. 33: for a (small) regular category `C` and
  a (small) category `D`, the functor category `[D, C]` is regular.

Butz gives no proof. Regularity here is Butz's Definition 2.2, p. 3,
which Quince's `regular_of_kernel_pairs` turns into `IsRegular`. The
smallness in E.8 is not needed: Quince's `functor_precategory` exists
for any `D` and `C` (with `Funext`).

**Route.**

1. Slice. The terminal object is `id_X`. A square in `C/X` is a
   pullback there iff its underlying square is a pullback in `C`
   (a cone in `C/X` is a cone in `C` with its map to `X`, and the
   mediating map inherits it). So `C`'s chosen pullbacks give
   `slice_pullbacks`.
2. A morphism `h` of `C/X` is a regular epi there iff `h.1` is one in
   `C`. Forward: a coequaliser in `C/X` is one in `C`, because a map
   `k : b.1 → c` in `C` coequalising the pair becomes a slice map into
   `c` paired with `X` by `pbpair k (b.2)`, and the product projection
   recovers the factor. Backward: by (b2b3) F1 `h.1` coequalises its
   kernel pair, which lies over `X`.
3. With step 2, stability and kernel-pair coequalisers transfer from
   `C`, and `regular_of_kernel_pairs` gives F1.
4. Functor category. Constant terminal functor; pointwise chosen
   pullbacks, made functorial by `pb_lift`; a pointwise pullback square
   is a pullback, and a pointwise coequaliser is a coequaliser.
5. A natural transformation is a regular epi iff each component is.
   Backward: the pointwise kernel-pair coequalisers from `KC` form a
   coequaliser in `[D, C]` (step 4). Forward: by (b2b3) F1 in `[D, C]`,
   `α` is the coequaliser of its pointwise kernel pair; so is the
   pointwise coequaliser `q` of step 4; the comparison iso `i` gives
   `α = q · i`, and each component `q_d · i_d` is a regular epi by
   `isregularepi_comp_iso`.
6. Stability and kernel-pair coequalisers are then pointwise, and
   `regular_of_kernel_pairs` gives F2.

**Lemmas in build order.** Slice part in a section
`` Context `{Funext} {C : PreCategory} (X : C). `` with
`Local Notation CX := (slice C X).`

```coq
Lemma slice_terminal : IsTerminal (C := CX) (exist (fun a : C => hom a X) X (cat_id X)).

Lemma slice_ispullback_iff {a b c P : CX} (f : hom a c) (g : hom b c)
  (p1 : hom P a) (p2 : hom P b)
  : IsPullback f g p1 p2 <-> IsPullback f.1 g.1 p1.1 p2.1.

Definition slice_pullbacks (PB : Pullbacks C) : Pullbacks CX.

Lemma isregularepi_slice_iff {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  {a b : CX} (h : hom a b)
  : IsRegularEpi h <-> IsRegularEpi h.1.

Lemma slice_regular_epi_stable {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (st : RegularEpiPullbackStable PB)
  : RegularEpiPullbackStable (slice_pullbacks PB).

Definition slice_kernel_pair_coequalizers (PB : Pullbacks C)
  (KC : KernelPairCoequalizers PB)
  : KernelPairCoequalizers (slice_pullbacks PB).

Definition slice_regular {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (KC : KernelPairCoequalizers PB) (st : RegularEpiPullbackStable PB)
  : IsRegular CX
  := regular_of_kernel_pairs slice_terminal (slice_pullbacks PB)
       (slice_kernel_pair_coequalizers PB KC) (slice_regular_epi_stable tz PB st).
```

These are lemmas 1-7. Functor part, lemmas 8-17, in a section
`` Context `{Funext} (D C : PreCategory). `` with
`Local Notation DC := (functor_precategory D C).`

```coq
Definition functor_const (z : C) : Functor D C
  := Build_Functor D C (fun _ => z) (fun _ _ _ => cat_id z) (fun _ => idpath)
       (fun _ _ _ _ _ => (id_left _)^).

Lemma functor_terminal {z : C} (tz : IsTerminal z) : IsTerminal (C := DC) (functor_const z).

Definition functor_pullbacks (PB : Pullbacks C) : Pullbacks DC.

Lemma functor_ispullback_pointwise {F G K P : DC} (f : hom F K) (g : hom G K)
  (p1 : hom P F) (p2 : hom P G)
  : (forall d : D, IsPullback (f d) (g d) (p1 d) (p2 d)) -> IsPullback f g p1 p2.

Lemma functor_iscoequalizer_pointwise {F G Q : DC} (s t : hom F G) (q : hom G Q)
  : (forall d : D, IsCoequalizer (s d) (t d) (q d)) -> IsCoequalizer s t q.

Lemma isregularepi_functor_pointwise (PB : Pullbacks C) {F G : DC} (a : hom F G)
  : (forall d : D, IsRegularEpi (a d)) -> IsRegularEpi a.

Lemma pointwise_isregularepi_functor (PB : Pullbacks C) (KC : KernelPairCoequalizers PB)
  {F G : DC} (a : hom F G) (R : IsRegularEpi a) (d : D) : IsRegularEpi (a d).

Definition functor_kernel_pair_coequalizers (PB : Pullbacks C)
  (KC : KernelPairCoequalizers PB) : KernelPairCoequalizers (functor_pullbacks PB).

Lemma functor_regular_epi_stable (PB : Pullbacks C) (KC : KernelPairCoequalizers PB)
  (st : RegularEpiPullbackStable PB) : RegularEpiPullbackStable (functor_pullbacks PB).

Definition functor_regular {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (KC : KernelPairCoequalizers PB) (st : RegularEpiPullbackStable PB)
  : IsRegular DC
  := regular_of_kernel_pairs (functor_terminal tz) (functor_pullbacks PB)
       (functor_kernel_pair_coequalizers PB KC) (functor_regular_epi_stable PB KC st).

Example functor_const_fmor `{Funext} (D C : PreCategory) (z : C) {d d' : D} (f : hom d d')
  : fmor (functor_const D C z) f = cat_id z := idpath.
```

**Already in Quince.** `Categories/Slice` (`slice`);
`Categories/FunctorCategory` (`functor_precategory`, with `Funext`);
`Categories/Functor` (`Functor`); `Logic/KernelPairImage`
(`KernelPairCoequalizers`, `CoequalizerOf`, `regular_of_kernel_pairs`,
`iscoequalizer_compare`); `Logic/RegularEpi` (`IsRegularEpi`,
`RegularEpiPullbackStable`); `Logic/FinitePowers` (`pbpair`). Quince
lacks limits in slices and pointwise limits and colimits in functor
categories.

**Obstacles.** Both results take Butz's data (`tz`, `PB`, `KC`, `st`)
for `C`, not a bare `IsRegular C`: Jacobs's form has chosen images, and
recovering coequalisers of kernel pairs from it is a separate step that
Quince does not have. A session that wants `IsRegular C` as the
hypothesis should state that converse first. `functor_pullbacks` must
pick the pullback at each `d` and build the functor's action by
`pb_lift`; naturality then follows from `pb_hom_unique`. Keep the
section variable `Funext` named, or name it `fe` if a later binder is
called `H` (`pitfalls.md`, Other tactics: arguments, names and
unification).

**Split.**

- (b2b4x1) Lemmas 1-3: slice terminal object and pullbacks. Butz E.9,
  p. 33. Also used by (a3x2).
- (b2b4x2) Lemmas 4-7: slice regular. Needs (b2b3). Butz E.9, p. 33.
- (b2b4x3) Lemmas 8-17: functor category regular. Needs (b2b3). Butz
  E.8, p. 33.

**Checked against.** Butz, BRICS LS-98-2, pp. 3, 33 (rendered pages).
Jacobs's printed pages are PDF − 19; Butz's (BRICS LS-98-2) are PDF − 10.
UniMath is cited at commit `5ed6c6b7` by file and line. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Subobjects and regular logic (c2b)

Continues (c2) (`Logic/RegularSemantics`). Ready.

**Statements.** Butz (BRICS LS-98-2), p. 19 (the paragraph on
subscripts), for an interpretation `M` in a regular category:

- F1. For a closed regular formula `p`, `{· | p}^(M) ↣ 1` pulled back
  along `!` is `{x̄ | p}^(M)`; conversely, if `!_{X^(M)}` is a regular
  epi, `{· | p}^(M) = ∃_{!} {x̄ | p}^(M)`.
- F2. `X^(M)` has global support (`!_{X^(M)}` a regular epi) iff
  `M ⊨ ∃x. x = x`.

Departures. Global support is stated as: the image of `!` is `⊤`
(`IsCover`), which makes sense in any `IsRegular`; under Butz's data
(`regular_of_kernel_pairs`) it is equivalent to `!` being a regular epi
(lemmas 1 and 6). Butz's `x̄` ranges over the product `X̄^(M)` of the
sorts; Quince is one-sorted, so `x̄` is `n` variables and `X̄^(M)` is
`X^n`, whose global support follows from that of `X` (lemma 7). The
first half of F1 is `rinterp_rsubst` and needs no new lemma.

**Route.**

1. A regular epi covers. Let `u` be the coequaliser of `g1, g2` and
   factor it as `e` followed by the image's monic `m` (`im_factor`).
   Then `e` coequalises `g1, g2` too, since `m` is monic, so `e = u`
   followed by some `k`; `k` followed by `m` is the identity because
   `u` is epi, and `m` followed by `k` is the identity because `m` is
   monic. So `m` is an iso and the image is `⊤`.
2. `∃_u u^* S = S` when `u` covers: `≤` is the counit of `∃_u ⊣ u^*`
   (`sub_exists_adj`); `≥` is Frobenius (`regular_frobenius` with its
   `S := ⊤_a` and its `T := S`): `∃_u ⊤ ∧ S ≤ ∃_u (⊤ ∧ u^* S)`, and
   `∃_u ⊤ = ⊤`.
3. Covers are stable under the chosen pullbacks (`reg_stable`) and
   compose (`sub_exists_comp`). So `X^n → 1` covers by induction on
   `n`, since `fpow (S n)` is the pullback of `X → 1` along
   `fpow n → 1`.
4. F1: apply step 2 to `u = !_{X^n}` and `S = {· | p}`, rewriting
   `u^* S` as `{x̄ | p}` by `rinterp_rsubst` with the empty substitution
   `rclose`.
5. F2: `∃x. x = x` at `n = 0` is `∃_{pbpr1}` of the diagonal on
   `X^1 = pbprod_ob 1 X` (`rinterp_inhabited_unfold`), and the
   interpretation of `x = x` is `⊤` (`factors_req`). `pbpr2` is an iso,
   so `∃_{pbpr1} ⊤ = ⊤` iff `X → 1` covers.

Test, by hand in sets: `X = ∅`, `p = ⊤`, `n = 1`. Then `{x | ⊤} = ∅`
and `∃_! ∅ = ∅ ≠ {·} = {· | ⊤}`, so the global support hypothesis of F1
cannot be dropped; and `M ⊭ ∃x. x = x`, as F2 says.

**Lemmas in build order.**

1. Covers.

```coq
Definition IsCover {C : PreCategory} (IM : Images C) {a c : C} (u : hom a c) : Type
  := sub_top c ≤ sub_exists IM u (sub_top a).
```

Lemmas 2-5 are in a section with `Context {C : PreCategory} (R : IsRegular C).`,
`PB := reg_pullbacks R` and `IM := reg_images R`.

2. A regular epi covers. 3. `∃_u u^* S = S` along a cover. 4. Covers
   are stable under the chosen pullbacks, and 5. compose.

```coq
Lemma iscover_regular_epi {a c : C} {u : hom a c} : IsRegularEpi u -> IsCover IM u.

Lemma sub_exists_pull_cover {a c : C} (u : hom a c) (cu : IsCover IM u) (S : Subobject c)
  : (S ≤ sub_exists IM u (sub_pull PB u S)) * (sub_exists IM u (sub_pull PB u S) ≤ S).

Lemma iscover_pull {l i j : C} (w : hom l j) (u : hom i j)
  : IsCover IM u -> IsCover IM (pb_pr1 (PB _ _ _ w u)).

Lemma iscover_comp {a b c : C} (g : hom a b) (h : hom b c)
  : IsCover IM g -> IsCover IM h -> IsCover IM (cat_comp g h).
```

6. Under Butz's data a cover is a regular epi.

```coq
Lemma isregularepi_cover_kp {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  (KC : KernelPairCoequalizers PB) (st : RegularEpiPullbackStable PB) {a c : C} (u : hom a c)
  : IsCover (reg_images (regular_of_kernel_pairs tz PB KC st)) u -> IsRegularEpi u.
```

Lemmas 7-10 are in a section with
`Context {C : PreCategory} {R : IsRegular C} {Sg : FolSig} (M : RegStructure R Sg).`,
`tz := reg_isterminal R`, `X := rs_carrier M`, `pw := fpow tz PB X`.

7. The empty substitution, and global support of the powers.

```coq
Definition rclose {n : nat} : Fin 0 -> term Sg n := Empty_rec.

Lemma iscover_fpow (cX : IsCover IM (term_mor tz X)) (n : nat)
  : IsCover IM (term_mor tz (pw n)).
```

8. F1: `{· | p} = ∃_! {x̄ | p}` along a cover. Here
   `rinterp_sub M rclose : pw n → pw 0` is the map `!`.

```coq
Theorem rinterp_closed_exists (cX : IsCover IM (term_mor tz X)) (n : nat) (p : rform Sg 0)
  : (rinterp M p ≤ sub_exists IM (rinterp_sub M (@rclose n)) (rinterp M (rsubst p rclose)))
    * (sub_exists IM (rinterp_sub M (@rclose n)) (rinterp M (rsubst p rclose)) ≤ rinterp M p).
```

9. F2.

```coq
Theorem iscover_iff_models_inhabited
  : IsCover IM (term_mor tz X)
    <-> sub_top (pw 0) ≤ rinterp M (rex (req (tvar (inr tt : Fin 1)) (tvar (inr tt : Fin 1)))).
```

10. Tests, both `idpath`: the bound variable of `rex` is the last
    coordinate, and `rclose` at `n = 0`.

```coq
Example rinterp_inhabited_unfold {C : PreCategory} {R : IsRegular C} {Sg : FolSig}
  (M : RegStructure R Sg)
  : rinterp M (rex (req (tvar (inr tt : Fin 1)) (tvar (inr tt : Fin 1))))
    = sub_exists (reg_images R) (pbpr1 (reg_isterminal R) (reg_pullbacks R))
        (rinterp M (req (tvar (inr tt : Fin 1)) (tvar (inr tt : Fin 1)))) := idpath.

Example rclose_zero {Sg : FolSig} : @rclose Sg 0 = Empty_rec := idpath.
```

**Already in Quince.** `Logic/RegularCategory` (`IsRegular`,
`regular_frobenius`); `Logic/SubobjectExists` (`sub_exists`,
`sub_exists_adj`, `sub_exists_comp`); `Logic/SubobjectImage`
(`ImageOf`, `Images`); `Logic/SubobjectStable` (`StableImages`);
`Logic/RegularSemantics` (`RegStructure`, `rinterp`, `rinterp_sub`,
`rinterp_rsubst`); `Logic/RegularSoundness` (`factors_req`);
`Logic/RegularSyntax` (`rex`, `req`); `Logic/FinitePowers` (`fpow`,
`term_mor`, `pbpr1`); `Logic/KernelPairImage`
(`regular_of_kernel_pairs`); `Logic/RegularCoproducts`
(`factors_iff_top_le_pull`). Quince lacks a notion of cover.

**Obstacles.** None classical. Write `(inr tt : Fin 1)`: a bare
`inr tt` does not elaborate as a `Fin`. The pairs of inequalities
above typecheck with `*`; inside a Σ-type under `hierarchy_scope`
(as in (c3c)'s `RegStructureHom`) `*` was read as `Operations.mult`, and
`prod` fixed it (`pitfalls.md`, Notations, "Scopes and numerals").

**Split.** One session: lemmas 1-10, Butz p. 19. If it runs long,
(c2bx1) lemmas 1-6, (c2bx2) lemmas 7-10.

**Checked against.** Butz, BRICS LS-98-2, p. 19 (rendered pages). Jacobs's
printed pages are PDF − 19; Butz's (BRICS LS-98-2) are PDF − 10. UniMath is
cited at commit `5ed6c6b7` by file and line. The Quince declarations named
were found by `git grep` at `a2c0a23c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Subobjects and regular logic (c3c)

Continues (c3) (`Logic/RegularSoundness`). Ready.

**Statements.** Butz (BRICS LS-98-2), pp. 16-17:

- F1. p. 16, continued on p. 17 (definition): a morphism `h : M → N`
  of models of `T` in `C` is a family `h_X : X^(M) → X^(N)` such that
  `h_X ∘ c^(M) = c^(N)` for each constant `c : X`,
  `h_Y ∘ f^(M) = f^(N) ∘ (h_{X_1} × ⋯ × h_{X_n})` for each function
  symbol `f : X̄ → Y`, and `(h_{X_1} × ⋯ × h_{X_n}) ∘ i^(M)` factors
  through `R^(N) ↪ X̄^(N)` for each relation symbol `R ↣ X̄`. With these
  morphisms the models form a category `Mod(T, C)`.
- F2. p. 17, "By induction": for each term `t(z̄)` of type `Y`,
  `h_Y ∘ t^(M) = t^(N) ∘ h_{Z̄}`; for each regular formula `φ(z̄)`, the
  composite `{z̄ | φ}^(M) ↪ Z̄^(M) → Z̄^(N)` factors through
  `{z̄ | φ}^(N)`.

Departures. One-sorted, to match `RegStructure` and R(T) in Quince:
one map `h : X^(M) → X^(N)`, and `h × ⋯ × h` is `fpow_map h n`.
Constants are function symbols of arity 0, so the first condition is
the second at `n = 0` (`fpow_map_zero`). `Mod(T, C)` is the full
subcategory of the structures on the models of `T`. F2 is not needed
for the category, but (d5d2) needs it.

**Route.**

1. `fpow_map h n := ftuple (fun i => π_i · h)`; it commutes with the
   projections (proved), so it is functorial by `ftuple`'s uniqueness.
2. Structure morphisms as a Σ-type over `h` of a path family and a
   `FactorsThrough` family, both mere propositions (hom-sets are sets;
   `FactorsThrough` into a mono is an hprop), so equal when their maps
   are (`path_regstructurehom`, proved).
3. Identity and composition; the category of structures; `Mod(T, C)`
   by `full_subcategory`.
4. F2 for terms by induction on `t`: a variable is a projection
   (lemma 1), an application is the function-symbol square after
   `ftuple`.
5. F2 for formulas by induction on `φ`: `⊤` trivially; `s = t` by
   `factors_req` and step 4; `∧` by `factors_meet`; atoms by the
   relation condition after step 4; `∃` by `sub_exists_adj`: the image
   of `{z̄ x | φ}^(M)` under the projection lies below the pullback
   along `h^n` of `{z̄ | ∃x φ}^(N)`, because `h^{n+1}` commutes with the
   projection `pbpr1`.

**Lemmas in build order.** Section
`Context {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C).`

1. `h × ⋯ × h`, its projections (proved), identity and composition.

```coq
Definition fpow_map {X Y : C} (h : hom X Y) (n : nat) : hom (fpow tz PB X n) (fpow tz PB Y n)
  := ftuple tz PB Y (fun i => cat_comp (fpow_proj tz PB X i) h).

Lemma fpow_map_proj {X Y : C} (h : hom X Y) {n : nat} (i : Fin n)
  : cat_comp (fpow_map h n) (fpow_proj tz PB Y i) = cat_comp (fpow_proj tz PB X i) h.
Proof. exact (ftuple_proj tz PB Y _ i). Defined.

Lemma fpow_map_id (X : C) (n : nat) : fpow_map (cat_id X) n = cat_id (fpow tz PB X n).

Lemma fpow_map_comp {X Y Z : C} (h : hom X Y) (k : hom Y Z) (n : nat)
  : fpow_map (cat_comp h k) n = cat_comp (fpow_map h n) (fpow_map k n).

Example fpow_map_zero {C : PreCategory} {z : C} (tz : IsTerminal z) (PB : Pullbacks C)
  {X Y : C} (h : hom X Y) : fpow_map tz PB h 0 = term_mor tz z := idpath.
```

Lemmas 2-6 in a section
`` Context `{Funext} {C : PreCategory} {R : IsRegular C} {Sg : FolSig}. ``
with `tz := reg_isterminal R` and `PB := reg_pullbacks R`
(lemma 4 was typechecked with `R` explicit).

2. F1, the morphisms; they form a set and are equal when their maps
   are (proved).

```coq
Definition RegStructureHom (M N : RegStructure R Sg) : Type
  := {h : hom (rs_carrier M) (rs_carrier N)
      & prod (forall f : fol_func Sg,
           cat_comp (rs_func M f) h
           = cat_comp (fpow_map tz PB h (fol_func_arity f)) (rs_func N f))
        (forall P : fol_pred Sg,
             FactorsThrough (cat_comp (sub_mor (rs_pred M P)) (fpow_map tz PB h _))
               (rs_pred N P))}.

Global Instance ishset_regstructurehom (M N : RegStructure R Sg) : IsHSet (RegStructureHom M N).

Lemma path_regstructurehom {M N : RegStructure R Sg} (h k : RegStructureHom M N)
  : h.1 = k.1 -> h = k.
Proof. exact (path_sigma_hprop h k). Defined.
```

3. Identity and composition, and 4. the category of structures, with
   `Mod(T, C)` the full subcategory on the models. (Typechecked with the full
   subcategory named `reg_model_full`, beside an earlier opaque
   `reg_model_cat`. A session should use the name `reg_model_cat` for
   the full subcategory.)

```coq
Definition regstructurehom_id (M : RegStructure R Sg) : RegStructureHom M M.

Definition regstructurehom_comp {M N K : RegStructure R Sg}
  (h : RegStructureHom M N) (k : RegStructureHom N K) : RegStructureHom M K.

#[local] Instance hom_regstructure : Hom (RegStructure R Sg) := RegStructureHom.
#[local] Instance catid_regstructure : CatId (RegStructure R Sg) := regstructurehom_id.
#[local] Instance catcomp_regstructure : CatComp (RegStructure R Sg)
  := fun M N K h k => regstructurehom_comp h k.
#[local] Instance isprecategory_regstructure : IsPreCategory (RegStructure R Sg).

Definition reg_structure_cat : PreCategory
  := Build_PreCategory (RegStructure R Sg) _ _ _ _.

Example reg_structure_cat_hom (M N : reg_structure_cat)
  : hom M N = RegStructureHom M N := idpath.

Definition reg_model_full (T : RegTheory Sg) : PreCategory
  := full_subcategory reg_structure_cat (fun M => RegModel (R := R) (Sg := Sg) M T).

Definition RegModelOb (T : RegTheory Sg) : Type
  := {M : RegStructure R Sg & RegModel M T}.
```

`RegModelOb T` is the object type of `reg_model_full T`
(`full_subcategory` takes the Σ-type over `Pobj`).

5. F2 for terms, and 6. for formulas.

```coq
Lemma rinterp_term_hom {M N : RegStructure R Sg} (h : RegStructureHom M N) {n : nat}
  (t : term Sg n)
  : cat_comp (rinterp_term M t) h.1 = cat_comp (fpow_map tz PB h.1 n) (rinterp_term N t).

Lemma rinterp_hom {M N : RegStructure R Sg} (h : RegStructureHom M N) {n : nat}
  (φ : rform Sg n)
  : FactorsThrough (cat_comp (sub_mor (rinterp M φ)) (fpow_map tz PB h.1 n)) (rinterp N φ).
```

**Already in Quince.** `Logic/RegularSemantics` (`RegStructure`,
`rs_carrier`, `rs_func`, `rs_pred`, `rinterp`, `rinterp_term`);
`Logic/RegularSoundness` (`RegModel`, `factors_req`);
`Logic/RegularCalculus` (`RegTheory`); `Logic/FinitePowers` (`fpow`,
`fpow_proj`, `ftuple`, `ftuple_proj`, `term_mor`);
`Logic/SubobjectImage` (`FactorsThrough`); `Logic/SubobjectStable`
(`factors_meet`); `Logic/SubobjectExists` (`sub_exists_adj`);
`Categories/SigmaCategory` (`full_subcategory`). Quince lacks maps of
structures.

**Obstacles.** None classical. `ishset_regstructurehom` needs `Funext`
(the fields are dependent functions). The instance names
`hom_regstructure` and friends follow `hom_slice` in
`Categories/Slice`.

**Split.** (c3cx1) lemmas 1-4, Butz pp. 16-17; (c3cx2) lemmas 5-6,
Butz p. 17.

**Checked against.** Butz, BRICS LS-98-2, pp. 16–17 (rendered pages).
Jacobs's printed pages are PDF − 19; Butz's (BRICS LS-98-2) are PDF − 10.
UniMath is cited at commit `5ed6c6b7` by file and line. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Subobjects and regular logic (d5d2)

Continues (d5d) (`Logic/RegularCompleteness`). Blocked on (c3c) and
(a3x1); the equivalence itself (x5) is a far target.

**Statements.** Butz (BRICS LS-98-2):

- F1. p. 10 (definition): a functor between regular categories is
  regular if it preserves finite limits and coequalisers of kernel
  pairs.
- F2. Lemma 2.10, p. 11: a regular functor preserves inverse images and
  images.
- F3. p. 17 and Lemma 3.5, p. 18: a regular functor `F : C → D` sends a
  model `M` of `T` to the model `F(M)`, with `X^(F(M)) = F(X^(M))` and
  `{x̄ | φ}^(F(M)) = F({x̄ | φ}^(M))`, and induces a functor
  `F_T : Mod(T, C) → Mod(T, D)`. Footnote 5, p. 17: `F` need not
  preserve the chosen terminal object, products and equalisers; the
  equalities hold up to the canonical isomorphisms.
- F4. Lemma 2.8, p. 8: for each total and functional relation
  `R ↣ X × Y` there is a unique arrow `f : X → Y` with
  `R = graph(f)`.
- F5. p. 30: the functors `𝔐_C : RegCat(R(T), C) → Mod(T, C)`,
  `F ↦ F_T(U)`, and `𝔉_C : Mod(T, C) → RegCat(R(T), C)`, sending `M`
  to `{x̄ | p} ↦ {x̄ | p}^(M)` and `{γ}` to the unique `f` with
  `graph(f) = {(x̄, ȳ) | γ}^(M)` (by F4).
- F6. Theorem 6.5, p. 31: `𝔐_C` and `𝔉_C` induce an equivalence
  `Mod(T, C) ≅ RegCat(R(T), C)`, natural in `C`.

Butz's proof of F6 is one line ("straightforward from the explicit
definition"); the content is in F3-F5.

Departures. Quince's R(T) (`rtc_cat`, `rtc_regular`) is one-sorted and
needs `Univalence`. `IsRegularFunctor` below asks for preservation of
the terminal object, pullback squares and regular epis; given
pullbacks, preserving regular epis is equivalent to preserving
coequalisers of kernel pairs ((b2b3) F1 in both categories). F6 is
stated for fixed `C`; naturality in `C` is Lemma 3.5's square and is
left out of the lemmas.

**Route.**

1. Regular functors (F1), and the comparison isomorphisms
   `G(X)^n ≅ G(X^n)` of footnote 5, by induction on `n` from the
   preserved terminal object and pullbacks.
2. F2 by (a3x1)'s `sub_fmap_pull` and, for images, by the regular epi
   of the image factorisation being preserved.
3. F3: `reg_structure_fmap` transports carrier, functions (composed
   with the comparison isos) and predicates (`sub_fmap`, pulled back
   along the comparison). Its interpretation commutes with `G` by
   induction on formulas, using step 2 for `∃` and `sub_fmap_meet` for
   `∧`; models go to models (`regmodel_fmap`, proved).
4. F4 in a regular category: the graph's first projection is an iso
   (total: a cover; functional: monic), and `f` is its inverse
   followed by the second projection. `Logic/RegularCoproducts` has
   `graph_mor u : a → c × a` (`⟨u, id⟩`) and `Logic/LogosConverse` has
   `sub_graph` and `graph_pr1`, over chosen binary products; reuse them.
5. `𝔐_C` on objects is `G ↦ G(U)` with `U` the generic model
   (`rt_generic`, `rt_generic_model`). `𝔉_C` sends `M` to the functor
   of F5; it is regular by soundness (`reg_soundness`) and step 3.
6. F6: both composites are isomorphic to the identity: `𝔐_C(𝔉_C(M))`
   is `M` up to the comparisons, and `𝔉_C(G(U)) ≅ G` because every
   object of R(T) is `{x̄ | p}` and `G` preserves the structure.

**Lemmas in build order.**

1. Regular functors, at top level over (a3x1)'s `PreservesPullbacks`.

```coq
Record IsRegularFunctor {C D : PreCategory} (G : Functor C D) := {
  rf_terminal : forall t : C, IsTerminal t -> IsTerminal (G t) ;
  rf_pullbacks : PreservesPullbacks G ;
  rf_regular_epi : forall (a b : C) (e : hom a b), IsRegularEpi e -> IsRegularEpi (fmor G e) }.
```

2. The comparisons of footnote 5. Section
   `Context {C D : PreCategory} (G : Functor C D) (RG : IsRegularFunctor G) {z : C} (tz : IsTerminal z) (PB : Pullbacks C) {z' : D} (tz' : IsTerminal z') (PB' : Pullbacks D).`

```coq
Definition fpow_fmap_compare (X : C) (n : nat)
  : hom (fpow tz' PB' (G X) n) (G (fpow tz PB X n)).

Lemma fpow_fmap_compare_proj (X : C) {n : nat} (i : Fin n)
  : cat_comp (fpow_fmap_compare X n) (fmor G (fpow_proj tz PB X i))
    = fpow_proj tz' PB' (G X) i.

Lemma isiso_fpow_fmap_compare (X : C) (n : nat) : IsIso (fpow_fmap_compare X n).
```

3. F3. Section
   `` Context `{Funext} {C D : PreCategory} (RC : IsRegular C) (RD : IsRegular D) (G : Functor C D) (RG : IsRegularFunctor G) {Sg : FolSig}. ``
   `regmodel_fmap` is proved from `rinterp_fmap_le` as shown.
   `reg_model_fmap` was typechecked against an opaque placeholder
   `reg_model_cat`; with (c3c)'s full
   subcategory in its place the statement is unchanged.

```coq
Definition reg_structure_fmap (M : RegStructure RC Sg) : RegStructure RD Sg.

Lemma rinterp_fmap_le (M : RegStructure RC Sg) {n : nat} (φ : rform Sg n) (ψ : rform Sg n)
  : rinterp M φ ≤ rinterp M ψ
    -> rinterp (reg_structure_fmap M) φ ≤ rinterp (reg_structure_fmap M) ψ.

Lemma regmodel_fmap (M : RegStructure RC Sg) (T : RegTheory Sg)
  : RegModel M T -> RegModel (reg_structure_fmap M) T.
Proof. intros mT n φ ψ t. exact (rinterp_fmap_le M φ ψ (mT n φ ψ t)). Defined.

Definition reg_model_fmap (T : RegTheory Sg)
  : Functor (reg_model_cat (R := RC) T) (reg_model_cat (R := RD) T).
```

4. F4 is not typechecked here (not attempted): for `R ↣ X × Y` with
   `∃_{π_X} R = ⊤` and `R ×_X R ≤ X × Δ_Y`, a unique `f : X → Y` with
   `R` equivalent to `sub_graph f`.

5. `𝔐_C` and `𝔉_C` on objects, and `𝔉_C(M)` regular. Section
   `` Context `{Univalence} {Sg : FolSig} (T : RegTheory Sg) {C : PreCategory} (RC : IsRegular C). ``
   with `U := rt_generic T (rtc_regular T) (rtc_ffonto T)`.

```coq
Definition generic_model_fmap (G : Functor (rtc_cat T) C) (RG : IsRegularFunctor G)
  : RegModelOb (R := RC) T
  := (reg_structure_fmap (rtc_regular T) RC G RG U;
      regmodel_fmap (rtc_regular T) RC G RG U T (rt_generic_model T (rtc_regular T) (rtc_ffonto T))).

Definition model_functor (M : RegModelOb (R := RC) T) : Functor (rtc_cat T) C.

Lemma isregularfunctor_model_functor (M : RegModelOb (R := RC) T)
  : IsRegularFunctor (model_functor M).
```

6. `RegCat(D, C)` and F6 for fixed `C`.

```coq
Definition regcat `{Funext} (D C : PreCategory) : PreCategory
  := full_subcategory (functor_precategory D C) (fun G => IsRegularFunctor G).

Example regcat_hom `{Funext} (D C : PreCategory) (F G : regcat D C)
  : hom F G = @hom (functor_precategory D C) _ F.1 G.1 := idpath.

Definition model_to_regcat : Functor (reg_model_full RC T) (regcat (rtc_cat T) C).

Theorem model_to_regcat_equivalence : AdjEquivalence model_to_regcat.
```

**Already in Quince.** `Logic/RegularClassCat` (`rtc_cat`);
`Logic/RegularClassRegular` (`rtc_regular`); `Logic/RegularCompleteness`
(`rtc_ffonto`, `rt_generic_model`); `Logic/RegularGeneric`
(`rt_generic`); `Logic/RegularSoundness` (`RegModel`);
`Logic/RegularCoproducts` (`graph_mor`); `Logic/LogosConverse`
(`sub_graph`, `graph_pr1`);
`Categories/FunctorCategory` (`functor_precategory`);
`Categories/SigmaCategory` (`full_subcategory`);
`Categories/Equivalence` (`AdjEquivalence`). Quince lacks regular
functors, Butz's Lemmas 2.8 and 2.10, Lemma 3.5, and the comparisons of
footnote 5.

**Obstacles.** Footnote 5 is the main cost: `G (fpow X n)` and
`fpow (G X) n` differ, so every transported interpretation carries
`fpow_fmap_compare`; state F3 as mutual `≤` after pulling back along it,
not as an equality of subobjects. `Univalence` enters only through
R(T). The scratch file states F6 with `C` fixed in the section; if a
universe error appears when `C` varies, see (`pitfalls.md`, Universes:
diagnosis and sections).

**Split.**

- (d5d2x1) Lemmas 1-2 and F2: regular functors. Needs (a3x1). Butz
  p. 10, Lemma 2.10, p. 11, footnote 5, p. 17.
- (d5d2x2) Lemma 3: transport of models, `F_T`. Needs (c3c), x1. Butz
  p. 17, Lemma 3.5, p. 18.
- (d5d2x3) Lemma 4: Butz Lemma 2.8, p. 8.
- (d5d2x4) Lemma 5: `𝔐_C` and `𝔉_C`. Needs x2, x3. Butz p. 30.
- (d5d2x5) Lemma 6: Theorem 6.5, p. 31, for fixed `C`; far target.

**Checked against.** Butz, BRICS LS-98-2, pp. 8, 10, 17–18, 30–31 (rendered
pages), p. 11 (page text). Jacobs's printed pages are PDF − 19; Butz's
(BRICS LS-98-2) are PDF − 10. UniMath is cited at commit `5ed6c6b7` by file
and line. The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Subobjects and regular logic (e3b2)

Continues (e3b) (`Logic/HSetHeyting`) and (e3f)
(`Logic/LogosConverse`). Part (i) is present; `Fam(A)` (x1, x2) is
ready; `PER` (x3) is blocked on Kleene application; the topos part
(x4) is blocked on Elementary toposes (c2b).

**Statements.** Jacobs (1999), Example 4.5.6, pp. 268-270:

- F1. (i), p. 268: `Sets` is a logos. Present as `hset_heyting`.
- F2. (ii), pp. 268-269: `PER` is regular (monos are the maps injective
  on quotients; the image of `f : R → S` is the PER
  `Im(f) = {(n, n') ∈ |R| × |R| | f([n]_R) = f([n']_R)}` with
  `m(f) : Im(f) ↣ S`, `[n]_Im(f) ↦ f([n]_R)`), coherent (universal finite coproducts,
  with `0 = ∅` and `R + S` the tagged union, by Lemma 4.5.2, p. 266),
  and a logos (locally cartesian closed, Exercise 1.2.7 (ii), p. 39).
  `PER` is defined in Definition 1.2.5, p. 35, and the category on
  p. 36, with Kleene application `e · n` from p. 33.
- F3. (iii), pp. 269-270: for a frame `A`, the total category `Fam(A)`
  (objects `(x_i)_{i ∈ I}`; a morphism `u : I → J` with
  `x_i ≤ y_{u(i)}`, the poset case of `Fam(C)`, p. 31) is a logos:
  terminal `(⊤)_{* ∈ 1}`; pullbacks `(x_i ∧ y_j)` over `I ×_K J`;
  `u` monic iff injective; images `(⋁_{i ∈ u^{-1}(j)} x_i)_{j ∈ J'}`
  with `J' = {j | ∃i. u(i) = j}`; the empty family strict initial;
  joins of subfamilies; and `Π_u` with
  `∀_u(U) = {j ∈ J | ∀i ∈ I. u(i) = j ⇒ i ∈ U}`.
- F4. "every topos" (row): Jacobs Corollary 5.4.9, p. 345, with a topos
  as in Definition 5.3.5, p. 334: the subobject fibration of a topos is
  a higher order fibration; its proof gets `⊥`, `∨`, `∃` from `Ω`, `∀`
  and `⊃` as in Example 5.1.4, p. 315. Then (e3f) `heyting_of_fo`, or
  directly `coherent_of_fibred`, makes it a logos.

Departures. In F3 the joins are restated constructively. Jacobs splits
`U ∪ V` into `U\V`, `V\U` and `U ∩ V`, which needs decidable membership.
Instead index the join by `{i | ‖i ∈ U + i ∈ V‖}` and take
`⋁_{w : (i ∈ U) + (i ∈ V)} [y_i, z_i](w)`, a sup over a proposition
pair; it agrees with Jacobs's three cases where they are decided. The
pullback along `u` and `Π_u` are corrected (see Faults). F4 builds `∀`
along any `u` from the power object (`name_true`), not from
`Π_u` in a locally cartesian closed category as Jacobs does through
Proposition 5.4.7, p. 343; Quince has no slices of a topos.

**Route.**

1. `Fam(A)`: the category, with `A` a complete Heyting algebra
   (`IsHeytingAlgebra`, `IsCompleteLattice`); morphisms equal when their
   index maps are (the inequality part is a proposition).
2. Monos are the injective index maps: for the converse, test against
   two maps out of the one-point family `(⊥)`, which exist for any
   `i`, `i'` since `⊥ ≤ x_i`.
3. Images and stability: the formulas of F3, with `∃` truncated;
   stability is frame distributivity `z ∧ ⋁ x_i = ⋁ (z ∧ x_i)`, which
   holds in any Heyting algebra (meet is a left adjoint).
4. Coherent: the empty family is initial and strict (a map into it has
   empty domain); joins as in Departures, stable by distributivity;
   `coherent_of_fibred`.
5. `∀_u`: the corrected `Π_u` of Faults, right adjoint to the corrected
   pullback by the Heyting adjunction; `Build_IsHeytingCategory`.
6. Topos: `topos_regular` and `topos_bottoms` from Elementary toposes
   (c2b); joins classified by `∀p. (χ_S ⇒ p) ⇒ (χ_T ⇒ p) ⇒ p`;
   `∀_u S = {y | ∀x. u x = y ⇒ x ∈ S}` by `sc_forall`, `sc_imp` and
   `kronecker_delta`; each checked by Kripke-Joyal (`sc_holds_*_iff`).
7. `PER`: needs Kleene application `e · n` on codes, which Quince
   lacks. Not routed further.

**Lemmas in build order.** `Fam(A)` in a section
`` Context `{fe : Funext} {H : Type} `{Meet H, Join H, Top H, Bot H, Sup H} `{!IsHeytingAlgebra H, !IsCompleteLattice H}. ``
(name the `Funext` binder `fe`, since `H` is the carrier).

1. Objects and morphisms, and 2. the category.

```coq
Definition fam_ob : Type := {I : HSet & I -> H}.

Definition fam_hom (X Y : fam_ob) : Type
  := {u : X.1 -> Y.1 & forall i : X.1, X.2 i ≤ Y.2 (u i)}.

#[local] Instance hom_fam : Hom fam_ob := fam_hom.

#[local] Instance catid_fam : CatId fam_ob
  := fun X => (idmap; fun i => hpo_refl (A := H) (imp := himp) (X.2 i)).

#[local] Instance catcomp_fam : CatComp fam_ob
  := fun X Y Z u v => (fun i => v.1 (u.1 i);
                       fun i => hpo_trans (A := H) (imp := himp) (u.2 i) (v.2 (u.1 i))).

#[local] Instance isprecategory_fam : IsPreCategory fam_ob.

Definition fam_cat : PreCategory := Build_PreCategory fam_ob _ _ _ _.
```

3. Monos (Jacobs p. 269).

```coq
Lemma ismonic_fam_iff (X Y : fam_cat) (u : hom X Y)
  : IsMonic u <-> (forall i i' : X.1, u.1 i = u.1 i' -> i = i').
```

4. Regular (F3 up to images), and 5. a logos.

```coq
Definition fam_regular : IsRegular fam_cat.

Definition fam_heyting : IsHeytingCategory fam_cat.
```

Topos part, x4, in a section
`Context {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C} {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (PB : Pullbacks C).`,
over Elementary toposes (c2b)'s `topos_regular` and `topos_bottoms`.

6. Joins and `∀`, and 7. coherent and Heyting. The test is proved by
   `idpath`.

```coq
Definition topos_subjoins : SubJoins PB.

Definition topos_subforalls : SubForalls PB.

Definition topos_coherent : IsCoherentCategory C
  := coherent_of_fibred (topos_regular Pw PB) topos_subjoins (topos_bottoms Pw PB).

Definition topos_heyting : IsHeytingCategory C
  := Build_IsHeytingCategory topos_coherent topos_subforalls.

Example topos_coherent_initial {C : PreCategory} {z : C} {tz : IsTerminal z}
  {P : BinProducts C} {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (PB : Pullbacks C)
  : coh_initial (topos_coherent Pw PB) = topos_zero Pw PB := idpath.
```

**Already in Quince.** `Logic/HSetHeyting` (`hset_heyting`);
`Logic/HSetCoherent` (`hset_coherent`); `Logic/HeytingPreorder`
(`hpo_refl`, `hpo_trans`); `Logic/FamilyHyperdoctrine` (`fam_ex`,
`fam_all`, `fam_hyperdoctrine`: the fibration `Fam(A) → Sets` of
Jacobs's Example 4.2.5, p. 239, whose fibres a session reuses for the
subfamily order); `Logic/CoherentConverse` (`SubBottoms`,
`coherent_of_fibred`); `Logic/CoherentCategory` (`SubJoins`,
`IsCoherentCategory`); `Logic/HeytingCategory` (`SubForalls`,
`IsHeytingCategory`); `Logic/LogosConverse` (`heyting_of_fo`);
`Logic/CoproductJoins` (`coherent_of_coproducts`,
`UniversalBinCoproducts`, for Jacobs's coproduct route to coherence in
`PER`); `Logic/OmegaImplication` (`sc_imp`, `sc_holds_imp_iff`);
`Logic/SingletonMap` (`kronecker_delta`, `kronecker_delta_iff`). Quince
lacks `Fam(A)` as a category, Kleene application and `PER`.

**Obstacles.** `Fam(A)` is constructive with the restated joins.
`PER`'s logos structure (F2) is stated with codes only; Jacobs's
Proposition 4.5.7, p. 270, which follows it, is about regular
subobjects with classical logic and is not part of the row. `IsHeytingAlgebra H` and `IsCompleteLattice H` both bring orders;
pin `(A := H) (imp := himp)` as in lemma 1 (`pitfalls.md`, Instance
search: missing or wrong instances).

**Split.**

- (e3b2x1) Lemmas 1-4: `Fam(A)` regular. Jacobs pp. 31, 269-270.
- (e3b2x2) Lemma 5: `Fam(A)` coherent and a logos. Jacobs p. 270.
- (e3b2x3) `PER` regular, coherent, a logos. Blocked on Kleene
  application (a partial combinatory algebra of codes), which no row
  of this section has; Hyperdoctrines (f3) is the nearest. Jacobs
  pp. 33-36, 39, 268-269, 271.
- (e3b2x4) Lemmas 6-7: every topos a logos. Needs Elementary toposes
  (c2b). Jacobs pp. 315, 334, 345.

**Faults in the source.** Jacobs p. 270, `Fam(A)`: the pullback of a
subfamily `(w_j)_{j ∈ V}` of `(y_j)_{j ∈ J}` along `u : (x_i)_{i ∈ I} →
(y_j)_{j ∈ J}` is printed as `(w_{u(i)})_{i ∈ u^*(V)}`, which need not be
a subfamily of `(x_i)` (it can fail `w_{u(i)} ≤ x_i`). By Jacobs's own
pullback formula on p. 269 it is `(x_i ∧ w_{u(i)})_{i ∈ u^*(V)}`. The
printed `Π_u((y_i)_{i ∈ U}) = (⋀_{i ∈ u^{-1}(j)} y_i)_{j ∈ ∀_u(U)}` is
then not right adjoint to pullback; with `(c_j)_{j ∈ J}` the codomain
family, the right adjoint is
`(c_j ∧ ⋀_{i ∈ u^{-1}(j)} (x_i ⇒ y_i))_{j ∈ ∀_u(U)}`. Test by hand in the
two-element frame `{⊥ < ⊤}`: `I = ∅`, `J = 1`, `c_* = ⊥`, `U = ∅`; then
`∀_u(U) = {*}` and the printed `Π_u` is `(⊤)` at `*`, not below
`c_* = ⊥`. And with `I = J = 1`, `u = id`, `x_* = y_* = ⊥`, `c_* = ⊤`:
the subfamily `(⊤)` of `(c_j)` pulls back to `(⊥)`, which is below
`(y_i) = (⊥)`, so it must lie below `Π_u(y)`; the corrected formula
gives `⊤ ∧ (⊥ ⇒ ⊥) = ⊤`, the printed one `⊥`. Checked on the rendered
pages 269 and 270.

**Checked against.** Jacobs, *Categorical Logic and Type Theory*, pp. 36,
268–270, 315, 345 (rendered pages), pp. 31, 33, 35, 39, 239, 266, 271, 334,
343 (page text). Jacobs's printed pages are PDF − 19; Butz's (BRICS LS-98-2)
are PDF − 10. UniMath is cited at commit `5ed6c6b7` by file and line. The
Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Hyperdoctrines (a3)

**Row text fault.** The row says that reindexing preserves implication iff
`∀` satisfies "its dual". That part is false whenever reindexing preserves
binary meets, which it always does here. See F2 and "Faults in the
source". The rest of the row is sound.

**Statements.**

- F1. HJP, Remark 1.3 (i), p. 207 (PDF 3), and Remark 1.5 (i), p. 210
  (PDF 6). Take `f : I → J` with `∃f ⊣ 𝒫f` and Heyting fibres. Then `𝒫f`
  preserves implication, `𝒫f(φ) → 𝒫f(ψ) ⊢ 𝒫f(φ → ψ)` (Definition 1.2 (ii)(b),
  p. 207), iff Frobenius holds: `ψ ∧ ∃f(φ) ⊢ ∃f(𝒫f(ψ) ∧ φ)` for
  `φ ∈ 𝒫I`, `ψ ∈ 𝒫J`. Remark 1.5 (ii) gives the other half,
  `∃f(𝒫f(ψ) ∧ φ) ⊢ ψ ∧ ∃f(φ)`, from the adjunction alone. Remark 1.5 (i)
  writes the same equivalence with the letters `φ, ψ` exchanged.
- F2. This is the corrected form of HJP Remark 1.3 (i)'s `∀` condition,
  `∀f(𝒫f(ψ) → φ) ⊣⊢ ψ → ∀f(φ)`. With `𝒫f ⊣ ∀f` and `𝒫f` preserving binary
  meets, the condition holds both ways for every `f`. It does not need
  preservation of `→`. HJP's own Remark 1.5 (iii)-(iv), p. 210, agrees:
  (iv) gives one half from the adjunctions; (iii) shows the other half
  equivalent to `𝒫f(φ → ψ) ⊢ 𝒫f(φ) → 𝒫f(ψ)`, which holds once `𝒫f`
  preserves `∧`.
- F3. Jacobs, Exercise 3.4.2 (ii), p. 200 (PDF 219), announced in
  section 3.4, p. 191 (PDF 210). In a fibred CCC with equality, each
  contraction `δ(I, J)^*` has a right adjoint
  `∏_δ(X) = (Eq_{I,J}(1) ⇒ π^*(X))` for `X` over `I × J`. Here
  `δ = ⟨id, π'⟩ : I × J → (I × J) × J` (p. 190, PDF 209), and `π` is the
  projection `(I × J) × J → I × J`, which `δ` is a section of. Jacobs's
  bracket adds that `∏_δ` at `0` is inequality.
- Exercise 3.4.2 (i), p. 199 (PDF 218), says Frobenius for equality is
  automatic. Quince has it as `hd_eq_frobenius`. Frobenius for equality is
  Definition 3.4.1 (ii), p. 191 (PDF 210).

**Route.**

1. F1, forward: this is Quince's `hd_frobenius`, restated for one
   monotone map between Heyting preorders.
2. F1, backward: transpose `r x → r y ≤ r(x → y)` along `L ⊣ r` to
   `L(r x → r y) ≤ x → y`. Then use `x ⊓ L(z) ≤ L(r x ⊓ z)` with
   `z = r x → r y`, modus ponens in the fibre over `I`, and the counit
   `L(r y) ≤ y`.
3. F2: by Yoneda in the preorder. For any `χ`, `χ ≤ R(r y → x)` iff
   `r χ ⊓ r y ≤ x`, and `χ ≤ y → R x` iff `r(χ ⊓ y) ≤ x`. The two right
   sides agree because `r` preserves binary meets.
4. F3: `y ≤ Eq(⊤) ⇒ π^*x` iff `y ⊓ Eq(⊤) ≤ π^*x`. By `hd_eq_frobenius`,
   `y ⊓ Eq(⊤) ≤ Eq(δ^*y ⊓ ⊤)`, and the converse holds by the counit. By
   `hd_eq_adj`, `Eq(δ^*y) ≤ π^*x` iff `δ^*y ≤ δ^*π^*x`, and `δ^*π^*x`
   is `x` up to the order (`π ∘ δ = id`, `bp_pair_pr1`, `ipo_comp_le`,
   `ipo_id_le`).

**Lemmas in build order.**

L1 (F1). With `L ⊣ r` between Heyting preorders, `r` preserves `→` iff
`y ⊓ L x ≤ L(r y ⊓ x)`.

```coq
  Context {A B : Type} `{Le A, Meet A, Join A, Top A, Bot A}
    `{Le B, Meet B, Join B, Top B, Bot B}
    {impA : A -> A -> A} {impB : B -> B -> B}
    `{!IsHeytingPreorder A impA} `{!IsHeytingPreorder B impB}
    (r : B -> A).

  Lemma hpo_frobenius_iff_rx_imp (L : A -> B)
    (adj : forall (x : A) (y : B), L x ≤ y <-> x ≤ r y)
    : (forall x y : B, impA (r x) (r y) ≤ r (impB x y))
      <-> (forall (x : A) (y : B), y ⊓ L x ≤ L (r y ⊓ x)).
```

L2 (F2). With `r ⊣ R` and `r` preserving binary meets,
`R(r y → x) ⊣⊢ y → R x`.

```coq
  Lemma hpo_radj_imp (R : A -> B)
    (adj : forall (x : A) (y : B), y ≤ R x <-> r y ≤ x)
    (rmeet : forall x y : B, r x ⊓ r y ≤ r (x ⊓ y)) (x : A) (y : B)
    : (R (impA (r y) x) ≤ impB y (R x)) * (impB y (R x) ≤ R (impA (r y) x)).
```

L3, L4 (F3). In the context of `HyperdoctrineLaws`'s section `Derived`
(`D : IsFoHyperdoctrine BP P rx0 imp0 ex0 all0 eq0`):
`∏_δ x = Eq(⊤) ⇒ π^*x` and `y ≤ ∏_δ x ↔ δ^*y ≤ x`.

```coq
  Definition hd_diag_all {a b : C} (x : P (hd_prod BP a b)) : P (hd_prod BP (hd_prod BP a b) b)
    := imp0 _ (eq0 a b ⊤) (rx0 _ _ (@hd_pr1 C BP (hd_prod BP a b) b) x).

  Lemma hd_diag_all_adj {a b : C} (x : P (hd_prod BP a b))
    (y : P (hd_prod BP (hd_prod BP a b) b))
    : y ≤ hd_diag_all x <-> rx0 _ _ (hd_diag BP a b) y ≤ x.
```

Test, in a scratch file. In the constant hyperdoctrine on `Bool`, `Eq`
is the identity, so `∏_δ x = (⊤ ⇒ x) = x`:

```coq
Example hd_diag_all_const_bool {C : PreCategory} (BP : forall a b : C, BinProduct a b) (a b : C)
  (x : Bool)
  : hd_diag_all (C := C) (BP := BP) (P := fun _ => Bool) (rx0 := @const_rx C Bool)
      (imp0 := fun _ => himp) (eq0 := @const_quant C Bool) (a := a) (b := b) x = x.
Proof. destruct x; reflexivity. Qed.
```

I also tested by hand in the powerset hyperdoctrine of sets.
`Eq(⊤) = {(x, y, z) | y = z}`, so `∏_δ X = {(x, y, z) | y = z → (x, y) ∈ X}`,
and `δ^*Y ⊆ X ⟺ Y ⊆ ∏_δ X` holds both ways.

I tested F1 and F2 by exhaustive enumeration over every pair of finite
chains of sizes 1 to 4 and every monotone map `r` preserving top and
bottom; on finite chains such an `r` has both adjoints. The script is
`check_frobenius.py` in this scratch directory. F1 held for every `r`,
and so did F2. Maps that do not preserve `→` exist, the smallest being
the 3-chain onto the 2-chain with the middle sent to the bottom.

**Already in Quince.**

- `Logic/HyperdoctrineLaws.v`: `hd_frobenius` (any left adjoint is
  Frobenius when reindexing preserves `→`; F1's forward half),
  `hd_ex_frobenius`, `hd_eq_frobenius` (Exercise 3.4.2 (i)),
  `hd_rx_imp_le` (the half of preservation that always holds).
- `Logic/Hyperdoctrine.v`: `IsFoHyperdoctrine`, with `hd_eq_adj` and
  `hd_rx_imp`; also `hd_diag` and `hd_pr1`.
- `Logic/HeytingPreorder.v`: `IsHeytingPreorder`, `hpo_imp_adj`.
- `Logic/FirstOrderFibration.v`: `IsRegularFibration`, whose Frobenius
  fields are `regf_ex_frob` and `regf_eq_frob`.
- `Logic/SetIndexedTripos.v`: `IsSetTripos` (field `st_rx_imp`),
  `st_rx_meet`.

Quince lacks F1's backward half, F2 and F3. The row's "needs" clause,
"over (a)", is right: nothing else is needed.

**Obstacles.** None classical. The fibres' `≤` is not assumed
propositional; nothing here needs it. Two traps:

- Two Heyting preorders in one section: give `(imp := impA)` or
  `(imp := impB)` to every `hpo_*` lemma.
- `hd_pr1` at `(a × b) × b`: give its objects, as in L3.

From the pitfalls: "Other tactics: partial setoids and hyperdoctrines"
(`tactics-setoids.md`), the entry on `?imp0`.

**Split.** One session, one file, for example
`Logic/HyperdoctrineFrobenius.v` with L1 to L4. Optionally add the
corollary that `IsSetTripos`'s `st_rx_imp` can be replaced by Frobenius
for `∃f`, an instance of L1.

**Faults in the source.** HJP, Remark 1.3 (i), p. 207 (PDF 3), read on
the rendered page. The remark claims that preserving `→` is equivalent
to either `∃f(𝒫f(ψ) ∧ φ) ⊣⊢ ψ ∧ ∃f(φ)` or `∀f(𝒫f(ψ) → φ) ⊣⊢ ψ → ∀f(φ)`.
The second condition holds for every `f` whose `𝒫f` has a right adjoint
and preserves binary meets (F2, proved in Route step 3). In Definition 1.2
both hold. So the second condition is not equivalent to preservation.

- Counterexample: the order map from the 3-chain `0 < ½ < 1` onto
  `0 < 1` sending `½ ↦ 0`. It has both adjoints. It sends `½ → 0 = 0` to
  `0`, but `𝒫f(½) → 𝒫f(0) = 1`, so it does not preserve `→`. The `∀`
  condition still holds.
- How checked: by hand, and by the enumeration script.
- Correction: only the `∃` (Frobenius) condition is equivalent.
  HJP's later Remark 1.5 (i)-(iv), p. 210, is consistent with this
  correction.

**Checked against.** HJP, pp. 207, 210 (rendered pages); Jacobs,
*Categorical Logic and Type Theory*, pp. 190–191, 199–200 (rendered pages).
HJP is Hyland, Johnstone and Pitts, "Tripos theory" (1980); its printed
pages are PDF + 204. Jacobs's printed pages are PDF − 19. UniMath is cited
at commit `5ed6c6b7` by file and line. The Quince declarations named were
found by `git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`,
with their proofs `Admitted` unless a proof is shown, in a scratch file
outside the repository.

## Hyperdoctrines (b3)

**Statements.**

- F1. Jacobs, Example 4.2.4, p. 236 (PDF 255). `Alg(Σ, Π)` is the
  category of `(Σ, Π)`-algebras of Example 4.2.3 (p. 235). Its morphisms
  `H : ((A_σ), ⟦−⟧, ⟦−⟧) → ((B_σ), ⟦−⟧, ⟦−⟧)` are sort-indexed functions
  `H_σ : A_σ → B_σ`. They commute with each function symbol
  `F : σ₁, …, σₙ → σₙ₊₁`: `H_{σₙ₊₁} ∘ ⟦F⟧^A = ⟦F⟧^B ∘ (H_{σ₁} × ⋯ × H_{σₙ})`.
  They also carry `⟦P⟧^A` into `⟦P⟧^B` for each predicate symbol. The
  diagram's dashed arrow is a restriction: relations are preserved, not
  reflected.
- F2. Jacobs, p. 236 (PDF 255). A Kripke model is a poset `I` with a
  functor `K : I → Alg(Σ, Π)`.
- F3. Jacobs, p. 237 (PDF 256). The interpretations `⟦P⟧(i)` form a
  monotone collection: `i ≤ j` and `x ∈ ⟦P⟧(i)` imply `(x)^j ∈ ⟦P⟧(j)`.
  This holds because each `K(i ≤ j)` is a morphism of algebras.

Departures:

- Quince's `SetModel` (from (b2)) lists constants apart from function
  symbols, so a morphism must also keep them. Jacobs's constants are
  nullary function symbols, so the condition is the same.
- Jacobs's index is a poset `(I, ≤)`. Quince's `preorder_precategory`
  takes a `Preorder`, which covers it.
- The first-order fibration of a Kripke model (pp. 237-239) is outside
  this row.

**Route.**

1. Define `sm_car_map`, the action of sort-wise maps on
   `sm_car A l = A σ₁ × ⋯ × A σₙ × Unit`.
2. Define `IsSetModelHom` as F1's three conditions. It is a proposition:
   carriers are sets and relations are `HProp`-valued, using Funext. It
   holds of identities (`sm_car_map` of identities is the identity) and
   is closed under composites (`sm_car_map` of a composite is the
   composite).
3. `Alg(Σ, Π)` is the wide subcategory of morphisms satisfying
   `IsSetModelHom`, inside the precategory induced along `smod_car` from
   `power_precategory (ss_sort Sg) hset_precategory`.
4. A Kripke model is a `Functor (preorder_precategory I) alg_precategory`.
   F3 is the third component of the morphism `fmor K u`.

**Lemmas in build order.**

L1. The action of sort-wise maps on products of carriers; an Example
computes it.

```coq
Fixpoint sm_car_map {S : Type} {A B : S -> HSet} (h : forall s, A s -> B s) (l : list S)
  : sm_car A l -> sm_car B l
  := match l with
     | nil => fun _ => tt
     | s :: l => fun w => (h s (fst w), sm_car_map h l (snd w))
     end.

Example sm_car_map_two {S : Type} {A B : S -> HSet} (h : forall s, A s -> B s) (s t : S)
  (x : A s) (y : A t)
  : sm_car_map h (s :: t :: nil) (x, (y, tt)) = (h s x, (h t y, tt)) := idpath.
```

L2. Homomorphisms, F1. The laws are stated, not yet proved.

```coq
  Context `{Funext} {Sg : SortedSig}.

  Definition IsSetModelHom (M N : SetModel Sg) (h : forall s, smod_car M s -> smod_car N s)
    : Type
    := ((forall c : ss_const Sg, h _ (smod_const M c) = smod_const N c)
        * (forall (F : ss_func Sg) x,
              h _ (smod_func M F x) = smod_func N F (sm_car_map h _ x))
        * (forall (R : ss_rel Sg) x, smod_rel M R x -> smod_rel N R (sm_car_map h _ x)))%type.

  Global Instance ishprop_issetmodelhom (M N : SetModel Sg) h : IsHProp (IsSetModelHom M N h).

  Lemma issetmodelhom_id (M : SetModel Sg) : IsSetModelHom M M (fun s => idmap).

  Lemma issetmodelhom_comp {M N K : SetModel Sg} {h : forall s, smod_car M s -> smod_car N s}
    {k : forall s, smod_car N s -> smod_car K s}
    : IsSetModelHom M N h -> IsSetModelHom N K k -> IsSetModelHom M K (fun s => k s o h s).
```

L3. `Alg(Σ, Π)`. Composition computes, shown by an Example.

```coq
  Definition alg_precategory : PreCategory
    := wide_subcategory
         (induced_precategory (power_precategory (ss_sort Sg) hset_precategory)
            (fun M : SetModel Sg => smod_car M))
         (fun M N h => IsSetModelHom M N h)
         (fun M => issetmodelhom_id M)
         (fun M N K h k => issetmodelhom_comp).

  Example alg_precategory_comp (M N K : alg_precategory) (h : hom M N) (k : hom N K)
    (s : ss_sort Sg) (x : smod_car M s)
    : (cat_comp h k).1 s x = k.1 s (h.1 s x) := idpath.
```

L4, L5 (F2, F3). Kripke models, and monotonicity of relations. The
monotonicity proof is real.

```coq
  Definition KripkeAlgModel (I : Preorder) : Type
    := Functor (preorder_precategory I) alg_precategory.

  Lemma kripke_rel_mono {I : Preorder} (K : KripkeAlgModel I) {i j : I} (u : i ≤ j)
    (R : ss_rel Sg) (x : sm_car (smod_car (K i)) (fin_seq (ss_rel_dom R)))
    : smod_rel (K i) R x -> smod_rel (K j) R (sm_car_map (fmor K u).1 _ x).
  Proof. exact (snd (fmor K u).2 R x). Qed.
```

**Already in Quince.**

- `Logic/SetModelFibration.v`: `SetModel` and its fields, `sm_car`,
  `fin_seq`.
- `Logic/SortedRegularSyntax.v`: `SortedSig`.
- `Categories/ProductCategory.v`: `power_precategory`.
- `Categories/Category.v`: `induced_precategory`, `preorder_precategory`,
  `hset_precategory`.
- `Categories/SigmaCategory.v`: `wide_subcategory`.
- `Categories/Functor.v`: `Functor`.
- `Hierarchy/OrderStructures.v`: `Preorder`.
- `Categories/Structure.v`: `precategory_of_structures` is an alternative
  for L3. It would need `SetModel` split into a carrier and a structure
  on it, which (b2)'s record does not do.

The row needs only L1 to L5. It names "over (b)", but `SetModel` is
(b2)'s, so it needs (b2) as well; (b2) is present. Reported, not
reworded.

**Obstacles.** None classical. `sm_car A nil` is `Build_HSet Unit`, so
`tt` checks by conversion. Write the product of the three conditions with
`%type`: under `hierarchy_scope`, `*` is not the type product.

**Split.** One session, one file (for example `Logic/SetModelHom.v`):
L1 to L5 and the proofs of L2's three laws.

**Faults in the source.** None found.

**Checked against.** Jacobs, *Categorical Logic and Type Theory*, pp.
235–237 (rendered pages). HJP is Hyland, Johnstone and Pitts, "Tripos
theory" (1980); its printed pages are PDF + 204. Jacobs's printed pages are
PDF − 19. UniMath is cited at commit `5ed6c6b7` by file and line. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Hyperdoctrines (d3b)

**Statements.**

- F1. Jacobs, Example 4.2.2 (i)-(iii), pp. 234-235 (PDF 253-254). For a
  signature `(Σ, Π)` with axioms `A`, the classifying fibration
  `L(Σ, Π, A) → Cl(Σ)` is regular for regular logic (i), coherent for
  coherent logic (ii), and first order for full first-order logic (iii).
  Its fibre order is derivability. `∃` along the projection
  `(Γ, x : σ) → Γ` is `∃x : σ. (−)`, and `∀` is `∀x : σ. (−)`. In general
  `Γ'` is `x₁ : σ₁, …, xₙ : σₙ` and the quantifiers are iterated, p. 234.
  Equality comes from the rules for `=`, as in Example 3.4.4 (iv).
- F2. Jacobs, Lemma 4.3.4 (Completeness), p. 249 (PDF 268), stated with
  no proof. A `(Σ, Π)`-sequent is derivable from `A` iff it holds in the
  generic model, the identity morphism of `L(Σ, Π, A)`. Definition 4.3.2
  (a model) is on the same page; validity is defined on p. 247 (PDF 266).

Departures:

- Quince's signature is single-sorted (`FolSig`), as in (d3).
- `Cl(Σ)` is `tmcat`, objects scopes `n`.
- The product `a × b` is the scope `b + a`, so that the `b` new
  variables are the innermost de Bruijn indices and Jacobs's iterated
  `∃x₁ ⋯ ∃xₙ` is `foex` iterated.
- Equality over `I × J` is read as Example 4.2.3's
  `Eq(X) = {(x, y, z) | (x, y) ∈ X and y = z}` (p. 236), written in
  formulas.

**Route.**

1. Build binary products in `tmcat`. `pr1` and `pr2` are the variable
   tuples `tvar ∘ fin_r b a` and `tvar ∘ fin_l b a`; the pairing is
   `fin_app`. The laws are `fin_app_l`, `fin_app_r` and `fin_app_eta`
   under `subst`. `0` is terminal.
2. Define `lfib_ex a b` and `lfib_all a b` by recursion on `b`, as
   iterated `foex` and `foall`. Define `lfib_eq` as
   `φ[π] ∧ (y = z)` with `foeqs`.
3. Prove the Heyting fibres from the `fod_*` rules. Reindexing preserves
   the connectives because `fosubst` commutes with them by definition.
   Frobenius is not needed (derived in (a)).
4. Prove `∃ ⊣ π^*` and `π^* ⊣ ∀` by induction on `b`, from
   `fod_ex_elim`, `fod_ex_inv`, `fod_all_intro` and `fod_all_inv`. At
   `b = 1`, `π^*` is `foshift` (`tmcat_pr1_one`). Beck-Chevalley along
   `s × 1` is the substitution law for `foex` and `foall` under
   `lift_sub`.
5. For `Eq ⊣ δ^*`, prove a first-order replacement lemma (L5), the analogue
   of `RegularDerived`'s `rd_replace`. Then `Eq φ ≤ ψ` follows from
   `φ ≤ δ^*ψ`, and the converse is reflexivity of `=`. Beck-Chevalley
   for `Eq` holds by computation of `fosubst`.
6. Repeat 3 to 5 for regular (`rform`, `rderiv`) and coherent (`cform`,
   `cderiv`) logic. Their targets are `IsRegularFibration` and
   `IsCoherentFibration`, through `ipf_cleaving`, as (d3) did.
7. F2: the order of `lfib_form` is mere derivability, so the fibre form
   is immediate (L8). Jacobs's form, "holds in the generic model", needs
   an `FoFibModel` into `lfib` itself. `FoFibModel` and `HdStructure`
   both take `Pullbacks C`, and `tmcat` has none in general. So
   that form waits for the semantics over chosen finite products (see
   Obstacles).

**Lemmas in build order.**

L1, L2. Products and the terminal object in `tmcat`. The Examples are
real.

```coq
  Context `{Funext} (Sg : FolSig) `{IsHSet (fol_func Sg)}.

  Definition tmcat_pr1 (a b : nat) : @hom (tmcat Sg) _ (b + a)%nat a
    := fun j => tvar (fin_r b a j).

  Definition tmcat_pr2 (a b : nat) : @hom (tmcat Sg) _ (b + a)%nat b
    := fun i => tvar (fin_l b a i).

  Definition tmcat_pair {c a b : nat} (f : @hom (tmcat Sg) _ c a) (g : @hom (tmcat Sg) _ c b)
    : @hom (tmcat Sg) _ c (b + a)%nat
    := fin_app b a g f.

  Lemma tmcat_isbinproduct (a b : nat)
    : IsBinProduct (C := tmcat Sg) (tmcat_pr1 a b) (tmcat_pr2 a b).

  Definition tmcat_bp (a b : tmcat Sg) : BinProduct a b
    := Build_BinProduct (tmcat Sg) a b (b + a)%nat (tmcat_pr1 a b) (tmcat_pr2 a b)
         (tmcat_isbinproduct a b).

  Lemma tmcat_terminal : IsTerminal (C := tmcat Sg) 0%nat.

  Example tmcat_bp_ob (a b : nat) : hd_prod tmcat_bp a b = (b + a)%nat := idpath.

  Example tmcat_pr1_one (a : nat) (x : Fin a) : tmcat_pr1 a 1 x = tvar (fin_incl x) := idpath.
```

L3, L4. The quantifiers and equality. Local instances `lfib_meet` and
the others are `foand`, `foor`, `fotop` and `fobot`; `lfib_imp` is
`foimp`. The Examples are real.

```coq
  Fixpoint lfib_ex (a b : nat) : foform Sg (b + a)%nat -> foform Sg a
    := match b return foform Sg (b + a)%nat -> foform Sg a with
       | O => fun φ => φ
       | S b => fun φ => lfib_ex a b (@foex Sg (b + a)%nat φ)
       end.

  (* lfib_all: the same with foall. *)

  Definition lfib_eq (a b : nat) (φ : foform Sg (b + a)%nat)
    : foform Sg (b + (b + a))%nat
    := foand (fosubst φ (fun j => tvar (fin_r b (b + a) j)))
         (foeqs (fun i => tvar (fin_r b (b + a) (fin_l b a i)))
                (fun i => tvar (fin_l b (b + a) i))).

  Example lfib_eq_one (φ : foform Sg 1)
    : lfib_eq 0 1 φ
      = foand (fosubst φ (fun j => tvar (fin_incl (n := 1) j)))
          (foand fotop (foeq (tvar (fin_incl (n := 1) (inr tt) : Fin 2))
                             (tvar (inr tt : Fin 2))))
    := idpath.

  Example lfib_ex_one (a : nat) (φ : foform Sg (S a)) : lfib_ex a 1 φ = foex φ := idpath.
```

`lfib_eq_one` shows that over one variable, `Eq(φ)(y, z)` is
`φ(y) ∧ y = z`, with `y` the outer variable.

L5. Replacement. For every first-order `φ` in scope `k`,
`(σ = τ) ∧ φ[σ] ⊢ φ[τ]`: the first-order `rd_replace`, proved by
induction on `φ`. The `→` and `∀` cases use symmetry of the equations
and their shift under `lift_sub`. Name: `fod_replace`. Not typechecked:
it is the statement of `rd_replace` with `foderiv`, `foand`, `foeqs` and
`fosubst` in place of `rderiv`, `rand`, `reqs` and `rsubst`. A session
should typecheck it first.

L6 (F1, first-order case).

```coq
  Theorem lfib_hyperdoctrine
    : IsFoHyperdoctrine (tmcat_bp Sg) (lfib_form T) (fun m n σ φ => lfib_rx T σ φ)
        (@lfib_imp) (fun a b => lfib_ex a b) (fun a b => lfib_all a b) (fun a b => lfib_eq a b).
```

L7. The regular and coherent cases, as `IsRegularFibration` and
`IsCoherentFibration` over the analogous indexed preorders on `rform`
and `cform`. Not typechecked: those indexed preorders (the analogues of
`isindexedpreorder_lfib`) do not exist yet.

L8 (F2, fibre form). The proof is real.

```coq
  Lemma lfib_generic_complete {n : nat} (φ ψ : foform Sg n)
    : (φ : lfib_form T n) ≤ ψ <-> merely (foderiv T φ ψ).
  Proof. split; exact idmap. Qed.
```

**Already in Quince.**

- `Logic/ClassifyingFibration.v`: `tmcat`, `lfib_form`, `lfib_le`,
  `lfib_rx`, `isindexedpreorder_lfib`, `lfib_total`, `lfib_cleaving`.
  Its header says Example 4.2.2 is not proved there.
- `Logic/FibredModel.v`: `FoFibModel`, `fm_soundness`.
- `Hierarchy/FinBlocks.v`: `fin_app`, `fin_l`, `fin_r`, `fin_app_l`,
  `fin_app_r`, `fin_app_eta`.
- `Logic/FirstOrderCalculus.v`: `foderiv` and its rules (`fod_ex_elim`,
  `fod_ex_inv`, `fod_all_intro`, `fod_all_inv`, `fod_imp_intro`),
  `fod_frob`.
- `Logic/FirstOrderSyntax.v`: `foform`, `fosubst`, `foshift`, `foeqs`.
- `Logic/RegularDerived.v`: `rd_replace`, the model for L5.
- `Logic/FirstOrderFibration.v`: `IsRegularFibration`,
  `IsCoherentFibration`, `fo_fibration_of_hyperdoctrine`.
- `Logic/IndexedFibration.v`: `ipf_first_order`.

Missing:

- binary products and the terminal object of `tmcat`;
- the quantifiers over several variables;
- `fod_replace`;
- the indexed preorders of the regular and coherent calculi;
- a semantics (`HdStructure`, `FoFibModel`) over a base with chosen
  finite products instead of pullbacks, which Jacobs's form of F2 needs.

**Obstacles.** None classical; the fibre order is truncated derivability.

- The `+` in `b + a` must be `Nat.add`. Import `Spaces.Nat.Core` and
  write `%nat`, or the hierarchy's `plus` is found.
- In a `Fixpoint` over `lfib_form T`, Rocq met a universe mismatch. Write
  `foform Sg` in fixpoints.
- Annotate the `match` with its `return` clause.

From the pitfalls: "Universes: diagnosis and sections"
(`universes-diagnosis.md`), and "Other tactics: cbn, rewrite, change and
apply" (`tactics-rewriting.md`) for `fosubst` under `lift_sub`.

**Split.**

- (x1): L1, L2, products and terminal object of `tmcat`; Example 4.2.2
  needs them; one file.
- (x2): L5, `fod_replace`, after `rd_replace` (`RegularDerived.v`); one
  file.
- (x3): L3, L4, L6, the first-order case of F1, Example 4.2.2 (iii),
  pp. 234-235; needs (x1), (x2).
- (x4): L7, the regular and coherent cases, Example 4.2.2 (i)-(ii),
  p. 234; needs (x1) and the regular replacement already present.
- (x5): L8 and a remark; Jacobs's model form of Lemma 4.3.4, p. 249,
  only once a row generalizes (d1)-(d3)'s semantics from `Pullbacks` to
  chosen finite products. No row does at `f34319d0`.

**Faults in the source.** None found. Lemma 4.3.4 has no proof in the
source (it ends with `□`).

**Checked against.** Jacobs, *Categorical Logic and Type Theory*, pp.
234–236, 249 (rendered pages), p. 247 (page text). HJP is Hyland, Johnstone
and Pitts, "Tripos theory" (1980); its printed pages are PDF + 204. Jacobs's
printed pages are PDF − 19. UniMath is cited at commit `5ed6c6b7` by file
and line. The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Hyperdoctrines (f3)

**Statements.**

- F1. Jacobs, Example 4.2.6, pp. 240-241 (PDF 259-260).
  - Predicates on `I` are `X ∈ (PN)^I`, with
    `X ≤ Y ⟺ ⋂_{i∈I} (X(i) ⊃ Y(i)) ≠ ∅` and
    `(X ⊃ Y)(i) = {n | for each m ∈ X(i), n·m ∈ Y(i)}`.
  - `∧` is recursive pairs. `∨` is pairs tagged `0` or `1`.
    `⊥ = λi. ∅` and `⊤ = λi. N`.
  - Along `π : I × J → I`, `∐(X)(i) = ⋃_{j∈J} X(i, j)` and
    `∏(X)(i) = ⋂_{j∈J} X(i, j)`, with `⋂ = N` when `J` is empty.
    `Eq(X)(i, j, j') = X(i, j)` if `j = j'`, and `∅` otherwise.
  - Claim: `UFam(PN) → Sets` is a first-order fibration.
- F2. HJP, Example 1.7, pp. 211-212 (PDF 7-8).
  - A partial applicative structure is a set `A` with partial
    application and `e, k, s ∈ A` such that `e(a) ≍ a`, `k(a)(b) ≍ a`
    and `s(a)(b)(c) ≍ a(c)(b(c))`.
  - `p → q = {a | for all b ∈ p, a(b) is defined and a(b) ∈ q}`.
  - `𝒫I = PA^I`, with `φ ⊢_I ψ` iff some `a` lies in every
    `φ(i) → ψ(i)`. `𝒫f` is composition.
  - `∀f(φ)(j) = ⋂ {⟦f(i) = j⟧ → φ(i) | i ∈ I}`, where `⟦f(i) = j⟧` is
    `A` if `f(i) = j` and `∅` otherwise. The generic predicate is
    `id_{PA} ∈ 𝒫(PA)`.
  - Claim: this is a tripos, proved through Theorem 1.4.
- F3. HJP, Theorem 1.4, p. 208 (PDF 4), proof pp. 208-210.
  - Hypotheses: a structure with preorders, an implication satisfying
    (i)' (a)-(d), `𝒫f ⊣ ∀f` with 1.2 (ii) (a)-(d), condition (ii)' (e)
    `∀f(𝒫f(ψ) → φ) ⊣⊢ ψ → ∀f(φ)`, and a generic predicate (iii)'.
  - Definitions: `⊤ = ∀π(∈_I → ∈_I)`, `⊥ = ∀π(∈_I)`,
    `φ ∧ ψ = ∀π((𝒫πφ → (𝒫πψ → ∈_I)) → ∈_I)` and
    `φ ∨ ψ = ∀π(((𝒫πφ → ∈_I) ∧ (𝒫πψ → ∈_I)) → ∈_I)`, with
    `π : I × Σ^I → I`.
  - Also `∃f(φ) = ∀π'(∀(f × id)(𝒫πφ → 𝒫(f × id)(∈_J)) → ∈_J)`, with
    `π : I × Σ^J → I` and `π' : J × Σ^J → J`.
  - Claim: these give a tripos. `∈_I = 𝒫(ev_I)(σ)` is Remark 1.3 (ii),
    p. 207 (PDF 3).

Departures:

- (i) The PCA axioms are taken with `s(a)(b)` and `k(a)` defined; see
  "Faults in the source". Partial application is a single-valued
  relation `pas_app a b c` ("`a(b)` is defined and equals `c`").
- (ii) `e` is not a field; it is `s k k`.
- (iii) Jacobs's `Eq` "if `j = j'`" becomes the subset
  `{n ∈ X(i, j) | j = j'}`, which needs no decision of `j = j'`.
- (iv) Jacobs's `N` with Kleene application is the instance `A = N`, and
  it is blocked (Obstacles).

**Route.**

1. F3 first, in general. Follow HJP's proof (pp. 208-210) step by step:
   (i) top, (ii) bottom, (iii) meets, (iv) `∧ ⊣ →`, (v) joins, then
   `∃f ⊣ 𝒫f` both ways. The second way uses Beck for the square of `π`,
   `π'` and `f × id` (p. 210), and preservation of `→` by `𝒫(f × id)`.
   HJP leave the "valid purely implicational entailments" to the reader.
   Derive the few used (`φ ⊢ (φ → ∈) → ∈`, and the like) from (a)-(d)
   once, as lemmas.
2. The rest of `IsSetTripos` comes from the adjunctions: Beck for `∃` by
   `st_ex_bc`'s argument, and preservation of `⊤, ∧, ⊥, ∨` as in
   `SetIndexedTripos`'s section 2.
3. F2: check (i)' to (iii)' for the realizability structure. Each law
   needs one combinator term. HJP give `s(k(a))(b)` for transitivity and
   `k`, `s` for (a), (b); they note that `s(k(a))` realizes `∀f`'s
   functoriality (p. 212). (ii)' (e) and the adjunction `𝒫f ⊣ ∀f` use
   `k` to absorb the dummy argument from `⟦f(i) = j⟧`. The generic
   predicate is the identity, so (iii)' holds by reflexivity, with codes
   `{φ} = φ`.
4. F1 over a PCA: Jacobs's `∐`, `∏` and `Eq` are left and right adjoints
   by the same combinator arguments. Jacobs's direct `∧` and `∨` need
   pairing and case combinators built from `k` and `s` (from memory:
   `λxyz. z x y`). The tripos of step 3 already gives the structure, so
   prove F1 as the hyperdoctrine of the tripos (`st_hyperdoctrine`)
   rather than with Jacobs's encodings.

**Lemmas in build order.**

L1 to L3 (F3). The definability structure and Theorem 1.4.

```coq
  Context `{Funext} {P : HSet -> Type} `{forall I, Le (P I)}
    (imp0 : forall I : HSet, P I -> P I -> P I)
    (rx0 : forall I J : HSet, (I -> J) -> P J -> P I)
    (all0 : forall I J : HSet, (I -> J) -> P I -> P J)
    {S : HSet} (σ : P S).

  Definition dfn_pow (I : HSet) : HSet := Build_HSet (I -> S).
  Definition dfn_ext (I J : HSet) : HSet := Build_HSet (I * dfn_pow J).
  Definition dfn_pi (I : HSet) : dfn_ext I I -> I := fst.
  Definition dfn_ev (I : HSet) : dfn_ext I I -> S := fun p => snd p (fst p).
  Definition dfn_mem (I : HSet) : P (dfn_ext I I) := rx0 _ _ (dfn_ev I) σ.
```

`dfn_top`, `dfn_bot`, `dfn_meet`, `dfn_join` and `dfn_ex` are F3's
encodings; for example:

```coq
  Definition dfn_meet (I : HSet) (φ ψ : P I) : P I
    := all0 _ _ (dfn_pi I)
         (imp (imp (rx0 _ _ (dfn_pi I) φ) (imp (rx0 _ _ (dfn_pi I) ψ) (dfn_mem I))) (dfn_mem I)).
```

The record of conditions (i)', (ii)' and (iii)':

```coq
  Record IsImpStructure := {
    dfn_indexed : IsIndexedPreorder (C := hset_precategory) P rx0 ;
    dfn_imp_k : forall I (φ ψ : P I), φ ≤ imp ψ φ ;
    dfn_imp_s : forall I (θ φ ψ : P I), imp θ (imp φ ψ) ≤ imp (imp θ φ) (imp θ ψ) ;
    dfn_imp_mp : forall I (θ φ ψ : P I), θ ≤ imp φ ψ -> θ ≤ φ -> θ ≤ ψ ;
    dfn_imp_weak : forall I (θ φ ψ : P I), φ ≤ ψ -> θ ≤ imp φ ψ ;
    dfn_all_adj : forall {I J : HSet} (f : I -> J) (x : P I) (y : P J),
      y ≤ all f x <-> rx f y ≤ x ;
    dfn_rx_imp : forall {I J : HSet} (f : I -> J) (x y : P J),
      imp (rx f x) (rx f y) ≤ rx f (imp x y) ;
    dfn_all_bc : forall {I J K Q : HSet} (f : I -> K) (g : J -> K) (k : Q -> I) (h : Q -> J),
      IsSetPullback f g k h -> forall x : P J, all k (rx h x) ≤ rx f (all g x) ;
    dfn_all_imp : forall {I J : HSet} (f : I -> J) (φ : P I) (ψ : P J),
      imp ψ (all f φ) ≤ all f (imp (rx f ψ) φ) ;
    dfn_generic : GenericPredicate (C := hset_precategory) rx0 σ }.
```

With local instances `Meet (P I) := dfn_meet I` and likewise for join,
top and bottom:

```coq
  Theorem set_tripos_of_imp (D : IsImpStructure)
    : IsSetTripos imp0 rx0 (fun I J f => dfn_ex f) all0 σ.
```

Two notes on the record:

- `dfn_all_imp` is (ii)' (e) in the half that the adjunctions do not
  give (HJP Remark 1.5 (iv)).
- (ii)' "the relevant parts of 1.2 (ii)" are taken as `dfn_indexed`,
  `dfn_all_adj`, `dfn_rx_imp` and `dfn_all_bc`.

L4. Partial applicative structures: an operation class and a property
class.

```coq
Class PasApp (A : Type) := pas_app : A -> A -> A -> HProp.

Class IsPca (A : Type) `{PasApp A} (k s : A) := {
  pca_hset :: IsHSet A ;
  pca_single : forall a b c c', pas_app a b c -> pas_app a b c' -> c = c' ;
  pca_k : forall a, hexists (fun ka => (pas_app k a ka * forall b, pas_app ka b a)%type) ;
  pca_s : forall a b, hexists (fun sa => (pas_app s a sa * hexists (fun sab => (pas_app sa b sab
            * forall c d, pas_app sab c d
                <-> hexists (fun x => hexists (fun y => (pas_app a c x * pas_app b c y * pas_app x y d)%type)))%type))%type) }.
```

L5. The realizability structure. Under
`` `{Univalence} `{PropResizing} {A : HSet} `{PasApp A} {k s : A} `{!IsPca A k s} ``,
`rz_small Q` is `Q` resized, by `smalltype` and `issmall_hprop` as in
`HSetClassifier`'s `hset_char`:

```coq
  Definition rz_pred : Type := A -> HProp.

  Definition rz_arrow (p q : rz_pred) : rz_pred
    := fun a => rz_small (Build_HProp (forall b, p b -> hexists (fun c => (pas_app a b c * q c)%type))).

  Definition rz_P (I : HSet) : Type := I -> rz_pred.

  Global Instance rz_le (I : HSet) : Le (rz_P I)
    := fun φ ψ => hexists (fun a => forall i, rz_arrow (φ i) (ψ i) a).

  Definition rz_imp (I : HSet) (φ ψ : rz_P I) : rz_P I := fun i => rz_arrow (φ i) (ψ i).

  Definition rz_rx (I J : HSet) (f : I -> J) (φ : rz_P J) : rz_P I := fun i => φ (f i).

  Definition rz_all (I J : HSet) (f : I -> J) (φ : rz_P I) : rz_P J
    := fun j a => rz_small (Build_HProp (forall i, rz_arrow (fun _ => Build_HProp (f i = j)) (φ i) a)).

  Definition rz_sigma : HSet := Build_HSet (A -> HProp).

  Definition rz_generic_pred : rz_P rz_sigma := idmap.
```

L6, L7 (F2).

```coq
  Theorem rz_imp_structure : IsImpStructure rz_imp rz_rx rz_all rz_generic_pred.

  Definition rz_set_tripos
    := set_tripos_of_imp rz_imp rz_rx rz_all rz_generic_pred rz_imp_structure.
```

L8 (F1 over a PCA). The realizability hyperdoctrine is
`st_hyperdoctrine` applied to `rz_set_tripos`. Its `∃` and `∀` along
projections agree, up to the order, with Jacobs's `⋃_j` and `⋂_j`.
`rz_ex_proj` and `rz_all_proj` are proposed names for those two
comparisons. Not typechecked: these are mathematical statements, to be
written once L7 has fixed the instances.

**Already in Quince.**

- `Logic/SetIndexedTripos.v`: `IsSetTripos` and its laws `st_ex_bc`,
  `st_rx_meet`, `st_rx_join`, `st_rx_top`, `st_rx_bot`.
- `Logic/SetTriposHyperdoctrine.v`: `st_hyperdoctrine`.
- `Logic/GenericPredicate.v`: `GenericPredicate`.
- `Logic/SetPullback.v`: `IsSetPullback`.
- `Logic/HSetClassifier.v`: `hset_char`, the resizing pattern.
- `Logic/SetTripos.v`: `pow_generic`, the identity as generic predicate.
- `Logic/SyntheticComputability.v`: `pfun`, step-indexed partial
  functions.
- `Logic/Undecidability.v`: `EPF`, an enumeration of the partial
  functions.

Quince has no partial applicative structure or PCA, and no Theorem 1.4.
For Jacobs's `N` it has no Kleene application with codes for `k` and `s`.
`EPF` gives each partial function a code merely, one function at a time.
`k` and `s` need codes that depend on a parameter, an s-m-n property,
which no row provides.

**Obstacles.**

- Universes. `IsSetTripos` puts the index sets and `S` in one universe
  of `HSet`s. The generic predicate needs `S = A → HProp` there, so the
  predicates must live in a lower universe. `∀f` intersects over an
  index set `I` of the higher universe, and so does `∃f`. Their values
  must then be resized: `PropResizing` is a hypothesis of the tripos.
  - With `rz_small Q := Q`, that is without resizing, the statements
    fail at `rz_set_tripos` with a universe mismatch on
    `rz_generic_pred`. With resizing they typecheck.
  - Jacobs's F1 has no generic predicate, so as a fibration alone it
    needs no resizing.
- `Univalence`: `A → HProp` must be a set to be `S`.
- Classical steps: none needed once `s(a)(b)` is defined (Faults).
- Kleene's `N`: blocked on a Kleene PCA, as above.
- Pitfalls: "Universes: diagnosis and sections"
  (`universes-diagnosis.md`). Write products as `(… * …)%type` inside
  `hexists`; under `hierarchy_scope` the `*` was read as an `HProp`
  operation.

**Split.**

- (x1): L1 to L3, HJP Theorem 1.4, p. 208, following the proof on
  pp. 208-210; one file, perhaps two (encodings and their universal
  properties, then the adjunction `∃f ⊣ 𝒫f`).
- (x2): L4, PCAs: the classes, `s k k` as the identity, and the
  combinators for the laws of step 3; one file.
- (x3): L5 to L7, the realizability tripos, HJP Example 1.7,
  pp. 211-212; needs (x1), (x2).
- (x4): L8, Jacobs's Example 4.2.6, pp. 240-241, over a PCA; needs (x3).
- (x5), blocked: Kleene's first algebra `N`, which needs a PCA from
  partial recursive functions; no row defines one.

**Faults in the source.**

- HJP, Example 1.7, pp. 211-212 (PDF 7-8), read rendered. The axiom
  `s(a)(b)(c) ≍ a(c)(b(c))` does not make `s(a)(b)` defined when
  `a(c)(b(c))` is undefined for every `c`. The transitivity argument
  (p. 212) uses `s(k(a))(b)` as an element of `θ(i) → ψ(i)`. If `θ(i)`
  is empty for every `i`, then `s(k(a))(b)` need not be defined; any
  element realizes the entailment, but finding one needs the case split
  "`θ` empty everywhere or not", which is not constructive.
  - Correction: require `k(a)` and `s(a)(b)` defined, as `IsPca` does.
    From memory, this is the usual definition of a partial combinatory
    algebra (van Oosten); not checked, since the book is not stored.
  - How checked: by reading the axioms on p. 211 against the proof on
    p. 212.
- Jacobs, Example 4.2.6, p. 241 (PDF 260): `Eq(X)(i, j, j')` is defined
  by cases on `j = j'`. Constructively, read it as departure (iii). This
  is a constructive restatement, not an error.

**Checked against.** Jacobs, *Categorical Logic and Type Theory*, pp.
240–241 (rendered pages); HJP, pp. 207–208, 211–212 (rendered pages), pp.
208–210 (page text). HJP is Hyland, Johnstone and Pitts, "Tripos theory"
(1980); its printed pages are PDF + 204. Jacobs's printed pages are PDF −
19. UniMath is cited at commit `5ed6c6b7` by file and line. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Hyperdoctrines (f4)

**Statements.**

- F1. HJP, Example 1.6 (ii), p. 211 (PDF 7). For a filter `Φ` on a
  locale `A`, set `𝒫I = A^I` with `φ ⊢_I ψ` iff
  `⋀_A {φ(i) → ψ(i) | i ∈ I} ∈ Φ`, the rest as in (i). This is a tripos.
  More generally, a filter `Φ` on any tripos `𝒫` (a filter on the
  Heyting pre-algebra `𝒫1`), redefining each preorder in the same way,
  gives a new tripos `𝒫_Φ`.
  - HJP do not write the general order out. I read it as
    `φ ⊢_Φ ψ iff ∀_{I→1}(φ → ψ) ∈ Φ`. In the locale case this is HJP's
    formula, since there `∀_{I→1}` is the meet over `I` (`loc_all`).
- F2. HJP, Example 1.6 (iii), p. 211 (PDF 7). Let `A` be an infinite
  Heyting algebra, not necessarily complete, and let `𝒫I` be the maps
  `I → A` with finite image, with `𝒫f`, connectives and quantifiers as in
  (i). This is an indexed preorder satisfying (i) and (ii) of
  Definition 1.2. No generic predicate `σ ∈ 𝒫Σ` exists, because it would
  have to be a surjection `Σ → A`.

Departures:

- "Finite image" is read as "image contained in a finite list"
  (`BoundedImage`). Classically the two agree, and the list form is
  closed under precomposition constructively. K-finiteness
  (`IsKFinite`) is not, since its subtypes need not be K-finite.
- "Infinite" is read as "has an injection from `nat`".
- F2's impossibility needs only a partial order on `A`, not Heyting
  structure.

**Route.**

1. F1. Write `!_I : I → 1` and `[φ, ψ] = ∀_{!I}(φ → ψ)`. In the old
   order:
   - `[φ, φ] ⊣⊢ ⊤` (reflexivity), and `[φ, ψ] ∧ [ψ, χ] ⊢ [φ, χ]`
     (transitivity, via `∀` preserving `∧`).
   - The old order implies the new one (L2).
   - `∃f φ → ψ ⊣⊢ ∀f(φ → f^*ψ)` by Frobenius, and `∀_{!J} ∘ ∀_f ⊣⊢ ∀_{!I}`
     by pseudo-functoriality. Together they give both adjunctions in
     the new order.
   - The Heyting laws in the new order follow from those in the old,
     because `∀_{!}` preserves `∧` and commutes with currying.
   - The Beck condition, preservation of `→` and the generic predicate
     carry over through L2.
2. Locale case: instantiate F1 at `loc_set_tripos`. `filt_le` unfolds to
   `Φ (inf (fun i => fam_imp φ ψ i))`, HJP's formula.
3. F2's impossibility. Take a generic `σ` and any `a : A`. The constant
   family `Unit → A` at `a` has a code `c`. Antisymmetry gives
   `σ(c tt) = a`, so `a` lies in the list bounding `σ`'s image. Positions
   in that list map `Fin (n + 1)`, through `e`, into `Fin n`.
   `fin_pigeonhole` gives two distinct indices with one position, hence
   equal values of `e`, contradicting injectivity. The goal is `Empty`,
   so the truncated list can be unpacked.
4. F2's positive part. That finite-image maps carry the quantifiers of
   (i) needs, for each `a` in the bounding list, a decision whether
   `a = φ(i)` for some `i` in the fibre. That is classical; see
   Obstacles.

**Lemmas in build order.**

L1. A filter on a preorder with meets. This is a new property class;
`Topology/Filter`'s `IsFilter` is for filters of subsets and requires
them proper.

```coq
Class IsMeetFilter (A : Type) `{Le A, Meet A, Top A} (F : A -> HProp) := {
  mfilter_up : forall x y : A, x ≤ y -> F x -> F y ;
  mfilter_top : F ⊤ ;
  mfilter_meet : forall x y : A, F x -> F y -> F (x ⊓ y) }.
```

L2, L3 (F1). In a section with
`(T : IsSetTripos imp0 rx0 ex0 all0 σ)` and
`(Φ : P (Build_HSet Unit) -> HProp) `{!IsMeetFilter (P (Build_HSet Unit)) Φ}`:

```coq
  Definition filt_le (I : HSet) : Le (P I)
    := fun φ ψ => Φ (all0 I (Build_HSet Unit) (fun _ => tt) (imp0 I φ ψ)).

  Lemma filt_le_of_le {I : HSet} {φ ψ : P I} : φ ≤ ψ -> filt_le I φ ψ.

  Theorem filter_set_tripos
    : @IsSetTripos _ P filt_le _ _ _ _ imp0 rx0 ex0 all0 S σ.
```

I checked F1's general form by hand along Route step 1, field by field
of `IsSetTripos`. There is no `Example`: Quince has no small tripos with
a non-trivial filter to compute in.

L4, L5 (F2). Bounded images and reindexing; the Example is real.

```coq
  Context {A : Type} `{Le A} `{!IsPartialOrder A}.

  Definition BoundedImage {I : Type} (φ : I -> A) : HProp
    := Build_HProp (merely {l : list A & forall i, InList (φ i) l}).

  Definition finim_P (I : HSet) : Type := {φ : I -> A & BoundedImage φ}.

  Global Instance finim_le (I : HSet) : Le (finim_P I) := fun φ ψ => forall i, φ.1 i ≤ ψ.1 i.

  Definition finim_rx (I J : HSet) (f : I -> J) (φ : finim_P J) : finim_P I
    := (fun i => φ.1 (f i); Trunc_functor (-1) (fun w : {l : list A & forall j, InList (φ.1 j) l} => (w.1; fun i => w.2 (f i))) φ.2).

  Example finim_rx_val (I J : HSet) (f : I -> J) (φ : finim_P J) (i : I)
    : (finim_rx I J f φ).1 i = φ.1 (f i) := idpath.
```

L6 (F2, no generic predicate).

```coq
  Theorem finim_no_generic `{Funext} (e : nat -> A) (he : forall m n, e m = e n -> m = n)
    (S : HSet) (σ : finim_P S) (G : GenericPredicate (C := hset_precategory) finim_rx σ)
    : Empty.
```

A small test, in a scratch file: for a finite `A`, here `Bool`, the
identity has a bounded image, so `σ = id` is generic and L6's hypothesis
`e` is what fails.

```coq
Example bool_bounded_image : BoundedImage (A := Bool) (idmap : Bool -> Bool).
Proof. exact (tr ((true :: false :: nil); fun b => match b with
                                                   | true => inl idpath
                                                   | false => inr (inl idpath) end)). Qed.
```

L7 (F2, positive part). Under `ExcludedMiddle`, for a Heyting algebra
`A`, the finite-image maps with `𝒫f`, pointwise connectives, and `∃f`,
`∀f` as the finite joins and meets over fibres satisfy Definition 1.2
(i) and (ii). Not typechecked: Quince has no record of 1.2 (i)-(ii)
without (iii), since `IsSetTripos` includes `st_generic`. A session
should either factor `IsSetTripos` into a hyperdoctrine part and
`st_generic`, or state L7 field by field.

**Already in Quince.**

- `Logic/SetIndexedTripos.v`: `IsSetTripos` and its laws
  (`st_all_adj`, `st_ex_adj`, `st_all_bc`, `st_rx_imp`).
- `Logic/LocaleSetTripos.v`: `loc_set_tripos`, `loc_all`.
- `Logic/GenericPredicate.v`: `GenericPredicate`.
- `Hierarchy/List.v`: `InList`.
- `NumberTheory/Thue.v`: `fin_pigeonhole`.
- `Combinatorics/KFiniteTypes.v`: `IsKFinite`, not used, for the reason
  given above.

Quince lacks a filter on a preorder with meets, the filtered tripos, and
the finite-image structure.

**Obstacles.**

- L7 is classical. The meet over `{φ(i) | f(i) = j}` is a meet over the
  sublist of the bounding list whose members occur in the fibre, and
  choosing that sublist needs `ExcludedMiddle` for an arbitrary `I`.
  State L7 with `` `{ExcludedMiddle} ``.
- L6 is constructive.
- F1 is constructive.
- `filt_le` is a second `Le` instance on `P I`. Pass it positionally, as
  in L3, and do not declare it `Global`. No pitfalls entry covers a second
  instance of one class; this is from a scratch file.

**Split.**

- (x1): L1 to L3, HJP Example 1.6 (ii), p. 211, general form and the
  locale instance; one file.
- (x2): L4 to L6, HJP Example 1.6 (iii), p. 211, the impossibility; one
  file.
- (x3), optional: L7 under `ExcludedMiddle`, after factoring
  `IsSetTripos`. The row asks only that there is no tripos, which (x2)
  gives.

**Faults in the source.** None found. The general filtered tripos is
described only as "the preorder redefined as above", so F1's form is my
reading, marked as such above.

**Checked against.** HJP, pp. 210–211 (rendered pages). HJP is Hyland,
Johnstone and Pitts, "Tripos theory" (1980); its printed pages are PDF +
204. Jacobs's printed pages are PDF − 19. UniMath is cited at commit
`5ed6c6b7` by file and line. The Quince declarations named were found by
`git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Hyperdoctrines (g2e3c)

**Statements.**

- F1. UniMath `5ed6c6b7`, `PartialEqRels/PERMonomorphisms.v`, lines
  24-29. The functor from formulas to monomorphisms into constant
  partial setoids is split essentially surjective (section 5) and fully
  faithful (section 4). It therefore gives an equivalence of fibre
  categories.
  - In Quince: for each `A`, `φ ↦ [incl φ]` is an equivalence of
    preorders between `P A` (with `≤` truncated) and the subobjects of
    the constant partial setoid `E A` in `partial_setoid_precategory`.
- F2. Same lines. The equivalence "preserves all structure, and it is a
  morphism of first-order hyperdoctrines".
  - In Quince the parts are three. Order: F1. Reindexing: the pullback
    of `incl φ` along the constant morphism `E(s)` is `incl (s^*φ)`.
    The connectives and quantifiers: they correspond to the subobject
    hyperdoctrine of partial setoids, which does not exist yet.
- F3. Lines 19-23. For constant partial setoids, Pitts's extra conditions
  (his Formulas (7) and (8)) are vacuous, so subobjects of `X` are
  formulas on `X`. For an arbitrary partial setoid the comparison is
  Pitts's Lemma 3.3.
  - Not checked: Pitts (2002) is not stored, so neither Formulas (7)
    and (8) nor Lemma 3.3 can be stated here.

Departures:

- UniMath states F1 and F2 in its header only; it proves neither.
  UniMath's displayed functor becomes `ps_formula_sub` here.
- The subobjects are Quince's `Subobject` in `partial_setoid_precategory`.

**Route.**

1. `ps_formula_sub φ` is the subobject `(F φ, cls (incl φ))`, monic by
   `ismonic_ps_formula_incl`.
2. F1's order part: `ps_formula_ff` at `s = id` gives
   `merely (φ ≤ id^*ψ) <~> PsFormulaOver`. Compose with `ipo_id_le` and
   `ipo_le_id`, and with the class identity
   `incl φ ; E(id) = incl φ` (`constant_functor`'s `fmor_id`). That
   matches `PsFormulaOver` with `sub_le`.
3. F1's surjectivity: a subobject's monic is a class. Choose a
   representative under `merely` (HoTT's `Quotient_ind_hprop`), apply
   `ps_formula_ess_split_surj`, and read both factorizations off the
   isomorphism and its triangle. The witness `ψ` is the image formula,
   which depends on the representative only up to `⊣⊢`. So the
   statement is `merely`.
4. Reindexing: check the universal property in `IsPullback` directly.
   Given `h : W → F φ` and `k : W → E Γ1` with `h ; incl φ = k ; E s`,
   the mediating morphism is `k` restricted to `F(s^*φ)`. It is total
   because `h` lands in `φ`. Uniqueness is the monic `incl (s^*φ)`.
   Work with representatives under `merely`, as in
   `PartialSetoidPullback`.
5. The hyperdoctrine-morphism part needs the subobject hyperdoctrine of
   partial setoids: images, `∀`, implication, a Heyting category. That
   comes after (g2h2), so this part is blocked. Once that exists,
   preservation of each operation follows from F1 and the reindexing
   square, since each is given by a universal property in the
   subobject preorder.

**Lemmas in build order.** In the context of `PartialSetoidPoint` (base
`C` with `tz`, `PB`, hyperdoctrine `D`), with `` `{Univalence} ``:

L1. The subobject of a formula.

```coq
  Definition ps_formula_sub {A : C} (φ : P A) : Subobject (C := PSC) (E A)
    := @Build_Subobject PSC (E A) (F φ) (cls (incl φ)) (ismonic_ps_formula_incl tz PB D φ).
```

L2 (F1, order).

```coq
  Theorem ps_formula_sub_le_iff {A : C} (φ ψ : P A)
    : merely (φ ≤ ψ) <-> ps_formula_sub φ ≤ ps_formula_sub ψ.
```

L3 (F1, surjectivity).

```coq
  Theorem ps_formula_sub_surj (hle : forall (c : C) (x y : P c), IsHProp (x ≤ y))
    {A : C} (S : Subobject (C := PSC) (E A))
    : merely {ψ : P A & ((ps_formula_sub ψ ≤ S) * (S ≤ ps_formula_sub ψ))%type}.
```

L4 (F2, reindexing).

```coq
  Theorem ispullback_ps_formula {Γ1 Γ2 : C} (φ : P Γ2) (s : hom Γ1 Γ2)
    : IsPullback (C := PSC) (cls (incl φ)) (cls (ps_term tz PB D s))
        (cls (ps_entail_mor tz PB D (hpo_refl (imp := imp0 _) (rx s φ))))
        (cls (incl (rx s φ))).
```

Here `PSC`, `cls`, `E`, `F` and `incl` are the local notations of
`PartialSetoidPoint`. The scratch file declares a local
`IsHeytingPreorder` instance on each fibre, as that file does.

L5 (F2, structure). Not typechecked: blocked on (g2h2) and a subobject
hyperdoctrine of partial setoids.

There is no `Example`: the constant hyperdoctrine on `Bool` is the only
small one in these files, and its subobject preorder is not computable,
since morphisms are quotient classes.

**Already in Quince.**

- `Logic/PartialSetoidFormula.v`: `ps_formula`, `ps_formula_incl`,
  `ismonic_ps_formula_incl`, `ps_entail_mor`, `ps_entail_comm`.
- `Logic/PartialSetoidPoint.v`: `ps_formula_ff`, `PsFormulaOver`,
  `ps_formula_mor_unique`, `ps_formula_entail_of_le`.
- `Logic/PartialSetoidMonoFormula.v`: `ps_formula_ess_split_surj`,
  `ps_image_form`.
- `Logic/PartialSetoidConstant.v`: `ps_term`, `constant_functor`.
- `Logic/PartialSetoidPullback.v`: `ispullback_ps`, `ps_pullback`.
- `Logic/PartialSetoidCategory.v`: `partial_setoid_precategory`,
  `ps_class`.
- `Logic/Subobject.v`: `Subobject`, `sub_le`.
- `Categories/Equalizer.v`: `IsPullback`.

The row's "needs" clause is right for F1 and L4. F2's structure part
also needs (g2h2). F3 needs the Pitts paper.

**Obstacles.**

- `Univalence`, as in (g2e3a)-(g2e3b): reading an inclusion off an
  equation of classes.
- `hle`, propositional fibre order, for surjectivity, as in
  `ps_image_mor`.
- No classical step.
- `Subobject (C := PSC)` and `Build_Subobject` need the category named
  (`@Build_Subobject PSC (E A) …`). Otherwise `F φ` is not seen as an
  object.
- Pitfalls: "Other tactics: partial setoids and hyperdoctrines"
  (`tactics-setoids.md`), the entries on `Trunc_rec` with `hle` and on
  composing with `ps_hom_comp`.

**Split.**

- (x1): L1 to L3, the equivalence of fibres, UniMath lines 24-29; one
  file.
- (x2): L4, reindexing as pullback; one file.
- (x3), blocked: L5, the morphism of first-order hyperdoctrines, after
  (g2h2) and a subobject hyperdoctrine of partial setoids.
- (x4), blocked: F3 for arbitrary partial setoids, once Pitts (2002) is
  stored.

**Faults in the source.** None found in what was read. The header claims
F2 without proof, and the claim needs structure on the subobjects that
UniMath's file does not construct.

**Checked against.** UniMath, `PERMonomorphisms.v`. Not read: Pitts, Tripos
theory in retrospect (2002), Lemma 3.3; Formulas (7), (8). HJP is Hyland,
Johnstone and Pitts, "Tripos theory" (1980); its printed pages are PDF +
204. Jacobs's printed pages are PDF − 19. UniMath is cited at commit
`5ed6c6b7` by file and line. The Quince declarations named were found by
`git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Hyperdoctrines (g2h3)

Far target.

**Statements.**

- F1. UniMath `5ed6c6b7`, `Hyperdoctrines/TriposToTopos.v`, lines 42-45.
  There is a pseudofunctor from toposes to first-order hyperdoctrines,
  sending a topos to its hyperdoctrine of subobjects. The
  tripos-to-topos construction is a left biadjoint to it. The header
  credits this to Pitts (2002), Theorem 3.6. Not checked against Pitts:
  the paper is not stored.
- F2. Same file, lines 47-50, with the parenthesis on line 49. The `H`-valued sets are an instance; the
  header says `H` is a Heyting algebra (see "Faults in the source").
- F3. Same file, lines 51-52. Realizability toposes are an instance; the
  header cites van Oosten for them, and that book is not stored.

**Missing prerequisites.**

- (g2h2), the topos of partial setoids, is absent. Its own row records
  the block: `Pullbacks` for every cospan of classes needs a choice of
  representatives.
- The subobject hyperdoctrine of a topos needs the topos to be a Heyting
  category. Elementary toposes (c2) and Subobjects and regular logic
  (e3b2) ("every topos") are absent.
- Bicategorical notions: `Categories/Pseudofunctor.v` has
  `Pseudofunctor` (into `Cat`) and `PseudonaturalTransformation.v`.
  Quince has no 2-category of toposes, no 2-category of hyperdoctrines,
  and no biadjunction.
- F2's instance needs `LocaleSetTripos` (present). F3's needs (f3)'s
  realizability tripos (absent).
- Pitts (2002) and van Oosten are needed for F1 and F3 and are not
  stored.

**Split.**

- (x1), after (g2h2): the topos of a set tripos. `st_hyperdoctrine` gives
  the hyperdoctrine, and (g2h2) the topos.
- (x2), after (x1) and (f3): the instances F2 (`loc_set_tripos`) and F3
  (`rz_set_tripos`) as toposes.
- (x3), after (e3b2) or Elementary toposes (c2): the subobject
  hyperdoctrine of a topos, as a first-order hyperdoctrine.
- (x4), after (x3), and after a row for morphisms of first-order
  hyperdoctrines and the bicategorical notions: the biadjunction F1.
  This is several sessions; split it once Pitts's proof is read.

**Faults in the source.** UniMath `TriposToTopos.v`, lines 47-50: the
instance is stated for a Heyting algebra `H` (line 49), and the row
repeats "`H`-valued sets for a Heyting algebra `H`". The canonical
tripos needs `H` complete. The row is reported, not reworded.

- Evidence: HJP Example 1.6 (i), p. 210 (PDF 6), builds the tripos from
  a locale, with `∀f` the meet over the fibres of `f`. Example 1.6 (iii),
  p. 211 (PDF 7), shows that dropping completeness needs a different
  `𝒫I`, which then has no generic predicate. Quince's `loc_set_tripos`
  assumes `IsCompleteLattice`.
- Correction to the source: "here [H] is a complete Heyting algebra".
- How checked: rendered pages 210-211, and the declaration in
  `Logic/LocaleSetTripos.v`.

**Checked against.** UniMath, `TriposToTopos.v`. Not read: Pitts, Tripos
theory in retrospect (2002), Theorem 3.6; van Oosten, Realizability: an
introduction to its categorical side. HJP is Hyland, Johnstone and Pitts,
"Tripos theory" (1980); its printed pages are PDF + 204. Jacobs's printed
pages are PDF − 19. UniMath is cited at commit `5ed6c6b7` by file and line.
The Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Elementary toposes (c2b)

Starts the section; nothing in `docs/hints/19-logic.md` covers
Elementary toposes. Continues the rows (a)-(c1) (`Logic/SubobjectClassifier`,
`PowerObject`, `ToposExponential`, `OmegaConjunction`,
`OmegaImplication`) and (e1d) (`Logic/CoherentConverse`). Ready for the
strict initial object and regularity; the coproduct `Ω + Ω` is blocked.

**Statements.** UniMath at `5ed6c6b7`,
`CategoryTheory/SubobjectClassifier/Operations.v`, header comment:

- F1. Lines 14-15: every topos has a strict initial object, because
  toposes have finite colimits and initial objects in a cartesian
  closed category are strict.
- F2. Line 15 (the second reason alone): an initial object of a
  cartesian closed category is strict.
- F3. Line 25: every topos is regular, so the map `Ω + Ω → Ω × Ω` of
  lines 22-23 has an epi-mono factorisation, whose image's
  characteristic map is disjunction.

The comment cites Goldblatt, p. 139 (line 9), for the constructions;
that work is not stored. Jacobs (1999) gives a second source: Corollary
5.4.9, p. 345, whose proof defines `⊥` and `∃` from `Ω`, `∀` and `⊃`
"as in Example 5.1.4" (p. 315: `⊥ = ∀α:Prop. α`,
`∃x:σ. φ = ∀α:Prop. (∀x:σ. (φ ⊃ α)) ⊃ α`).

Departures. The route proves F1 without finite colimits, following
Jacobs's Corollary 5.4.9: `⊥` from `∀`, then (e1d). F3's regularity is
proved by impredicative `∃`, not by colimits. F2 is stated on its own,
as UniMath has it. The `Ω + Ω` part of F3 needs binary coproducts in a
topos, which Quince's `Topos` record does not provide; Paré's theorem
(finite colimits in a topos) is the usual source and is not stored. The
disjunction on `Ω` can instead be defined impredicatively, as
`∀p. (φ ⇒ p) ⇒ (ψ ⇒ p) ⇒ p` (Jacobs p. 315); that belongs to (c2).

**Route.**

1. `∀` over the last factor: `∀_a : P a → Ω` is the characteristic
   map of the point `name_true a : 1 → P a` (monic, as every map out
   of `1`), and `∀φ := Λφ · ∀_a`. Kripke-Joyal: `∀φ` holds at `x` iff
   `φ` holds at every `(x · y, w)`, by `cp_lam_inj` and
   `bang_name_true`.
2. `false := ∀p:Ω. p`. If `false` holds at some `x : d → 1`, then
   every `φ` holds at every `y : d → c` (instantiate `p := φ · y`).
3. `⊥_c := sc_sub (! · false)`. It is least: its mono `m` satisfies
   `false` at `!`, so `χ_S` holds at `m`, so `m` factors through `S`
   (`sc_holds_char_iff`). It is stable: the pullback along `h` is
   classified by `h · ! · false = ! · false`. This is `SubBottoms`.
4. (e1d) turns `SubBottoms` into a strict initial object
   (`bottom_zero`, `bottom_strict`, `bottom_initial`); no regularity
   is used.
5. `∃` over the last factor: `∃φ := ∀p. (∀x. (φ ⇒ p)) ⇒ p`, with
   `sc_imp` and step 1. Its Kripke-Joyal elimination: if `∃φ` holds at
   `y` and `∀x. φ ⇒ ψ` holds at `y` for a `ψ` not depending on `x`,
   then `ψ` holds at `y`.
6. Images: `Im u := sc_sub (y ↦ ∃x. δ(u x, y))`. `u` factors through
   it (witness `x := id`), and it is least: if `u` factors through `S`,
   eliminate with `ψ := χ_S`. Stability: for `w : l → c`, eliminate
   `∃x. u x = w z` into `χ` of the image of the pulled-back map, using
   the pullback's universal property at generalised elements.
7. `topos_regular := Build_IsRegular z tz PB topos_images topos_stable_images`.
8. F2 separately: in a cartesian closed category `0 × a` is initial,
   since `Hom(0 × a, b) ≅ Hom(0, b^a)` is a singleton, and so is
   `a × 0`. For `f : a → 0`, `⟨id, f⟩ : a → a × 0` followed by `π_1` is
   the identity, and `π_1` followed by `⟨id, f⟩` is the identity because
   `a × 0` is initial. So `a` is initial, and `f`, a map between initial
   objects, is an iso.

**Lemmas in build order.**

1. F2.

```coq
Lemma ccc_initial_strict {C : PreCategory} (X : CartesianClosed C) {i : C} (I : IsInitial i)
  {a : C} (f : hom a i) : IsIso f.
```

Lemmas 2-12 are in a section
`Context {C : PreCategory} {z : C} {tz : IsTerminal z} {P : BinProducts C} {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (PB : Pullbacks C).`
with `Ω := sc_ob O`, `holds := sc_holds O`.

2. Points are monic, and the name of `true` as a subobject.

```coq
Lemma ismonic_point {a : C} (x : hom z a) : IsMonic x.

Definition name_true_sub (a : C) : Subobject (cp_ob Pw a)
  := Build_Subobject z (name_true Pw a) (ismonic_point _).
```

3. `∀`, and 4. its Kripke-Joyal clause.

```coq
Definition omega_forall (a : C) : hom (cp_ob Pw a) Ω := sc_char O (name_true_sub a).

Definition sc_forall {c a : C} (φ : hom (prod_ob P c a) Ω) : hom c Ω
  := cat_comp (cp_lam Pw φ) (omega_forall a).

Theorem sc_holds_forall_iff {c a d : C} (φ : hom (prod_ob P c a) Ω) (x : hom d c)
  : holds (sc_forall φ) x
    <-> forall (e : C) (y : hom e d) (w : hom e a),
          holds φ (bp_pair (P c a) (cat_comp y x) w).
```

5. `false`, and 6. ex falso.

```coq
Definition omega_false : hom z Ω
  := sc_forall (cat_comp (bp_pr2 (P z Ω)) (cat_id Ω)).

Lemma sc_holds_false {d : C} (x : hom d z) (c : C) (φ : hom c Ω) (y : hom d c)
  : holds omega_false x -> holds φ y.
```

7. Bottoms, and 8. the strict initial object (F1), by (e1d).

```coq
Definition topos_bottoms : SubBottoms PB.

Definition topos_zero : C := bottom_zero PB (one := z) topos_bottoms.

Definition topos_strict (a : C) (f : hom a topos_zero) : IsIso f
  := bottom_strict PB tz topos_bottoms a f.

Definition topos_initial : IsInitial topos_zero := bottom_initial PB tz topos_bottoms.
```

9. `∃`, 10. images, 11. stability, and 12. regularity (F3's first
   half). The test is proved by `idpath`.

```coq
Definition sc_exists {c a : C} (φ : hom (prod_ob P c a) Ω) : hom c Ω.

Definition topos_image {a c : C} (u : hom a c) : ImageOf u.

Definition topos_images : Images C := fun a c u => topos_image u.

Lemma topos_stable_images : StableImages PB topos_images.

Definition topos_regular : IsRegular C
  := Build_IsRegular z tz PB topos_images topos_stable_images.

Example topos_regular_terminal {C : PreCategory} {z : C} {tz : IsTerminal z}
  {P : BinProducts C} {O : SubobjectClassifier tz} (Pw : ClassifierPowers P O) (PB : Pullbacks C)
  : reg_terminal (topos_regular Pw PB) = z := idpath.
```

The `Ω + Ω` factorisation is not stated: Quince has no binary
coproducts in a topos to state it over.

**Already in Quince.** `Logic/ElementaryTopos` (`Topos`, `make_topos`,
`hset_topos` for tests); `Logic/SubobjectClassifier`
(`SubobjectClassifier`, `sc_char`, `sc_sub`, `sc_char_sub`,
`sc_true_sub`); `Logic/OmegaConjunction` (`sc_holds`,
`sc_holds_comp`, `sc_holds_char_iff`, `sc_holds_sub_iff`,
`sc_holds_ext`); `Logic/OmegaImplication` (`sc_imp`,
`sc_holds_imp_iff`); `Logic/PowerObject` (`ClassifierPowers`,
`cp_ob`, `cp_lam`, `cp_name`); `Logic/ToposExponential`
(`name_true`, `bang_name_true`, `topos_cartesian_closed`, for applying
F2 to a topos); `Logic/SingletonMap` (`cp_lam_inj`,
`kronecker_delta`, `kronecker_delta_iff`); `Logic/CoherentConverse`
(`SubBottoms`, `bottom_zero`, `bottom_strict`, `bottom_initial`);
`Logic/RegularCategory` (`IsRegular`); `Logic/SubobjectImage`
(`ImageOf`, `Images`); `Logic/SubobjectStable` (`StableImages`);
`Categories/Terminal` (`IsInitial`); `Categories/CartesianClosed`
(`CartesianClosed`). Quince lacks `∀`, `∃` and `false` on `Ω`, and
finite colimits in a topos.

**Obstacles.** None classical: the impredicativity is internal to `Ω`,
so no `PropResizing` enters beyond what a topos instance such as
`hset_topos` already assumes. `bottom_zero` takes the terminal object
as the implicit `one`, so pass `(one := z)`. The (c2) row says it needs
"an initial object and images in a topos, which no row holds"; this
row provides both, yet its Sources cell says "over (c2)". Build this
row before (c2).

**Split.**

- (c2bx1) Lemmas 2-8: `∀`, `false`, bottoms, the strict initial object.
  Jacobs Corollary 5.4.9, p. 345, Example 5.1.4, p. 315; UniMath
  `Operations.v`, lines 12-15.
- (c2bx2) Lemmas 9-12: `∃`, images, regular. Jacobs p. 315; UniMath
  `Operations.v`, line 25.
- (c2bx3) Lemma 1: F2, UniMath `Operations.v`, line 15. Independent.

**Checked against.** UniMath, `Operations.v`; Jacobs, *Categorical Logic and
Type Theory*, pp. 315, 345 (rendered pages). Not read: UniMath,
`Operations.v`, header comment, line 9. Jacobs's printed pages are PDF − 19;
Butz's (BRICS LS-98-2) are PDF − 10. UniMath is cited at commit `5ed6c6b7`
by file and line. The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Incompleteness and ordinal analysis

**Statements.** Kirst and Peters, "Gödel's theorem without tears:
essential incompleteness in synthetic computability", CSL 2023, LIPIcs
252, 30:1–30:18 (CC-BY), read in the LIPIcs PDF:

- Definitions 1, 3, 4, pp. 30:4–30:5: decidable, semi-decidable and
  enumerable predicates; partial functions as step-indexed
  `X → ℕ → option Y`, deterministic; many-one reductions. Section 2.3,
  p. 30:5: PA is the defining equations of `⊕`, `⊗`, injectivity of
  `S`, `S x ≠ 0`, and induction; Q replaces induction by case
  distinction. The same page warns that synthetic notions are
  meaningful only while no classical axiom is assumed.
- Definition 7, p. 30:6: a formal system is sentences, a negation, and
  a semi-decidable, consistent provability. Lemma 9 (partial decider)
  and Fact 10 (a complete system is decidable), p. 30:6. Theorem 12
  (weak incompleteness), p. 30:7.
- Axiom 13 (EPF), p. 30:7: a universal partial function. Fact 15,
  p. 30:7: every partial decider of the self-halting problem diverges
  on an explicit input. Theorem 16, p. 30:8.
- Definition 17 and Fact 19, p. 30:8: strong separability, and the
  recursive inseparability of `K⁰`, `K¹`. Theorem 20 (Gödel–Rosser)
  and Theorem 21 (essential undecidability), p. 30:9.
- Definition 23 and Axiom 24 (CTQ), p. 30:10: for every partial
  `f : ℕ ⇀ ℕ` there is a `Σ₁` formula `φ(x, y)` with
  `f x ↓ y ↔ Q ⊢ ∀y'. φ(x, y') ↔ y' ≡ y`. `Σ₁` there is semantic: an
  existential prefix over a formula all of whose closed instances Q
  proves or refutes. Theorem 28, p. 30:11: representability; its part
  (2) makes disjoint enumerable predicates strongly `Σ₁`-separable.
  Theorem 29: every consistent
  axiomatisation `A ⊇ Q` has an independent sentence; Theorem 30: it is
  undecidable (p. 30:11, rendered). Section 6, pp. 30:11–30:12: CTQ from
  EPF for µ-recursive functions through the DPRM theorem.

O'Connor, "Essential incompleteness of arithmetic verified by Coq",
TPHOLs 2005, arXiv cs/0505034v2 (LaTeX source), section "The Statement
of Incompleteness": for `T ⊇ NN` that expresses its own axioms and is a
decidable set, there is a sentence `f` with `T ⊢ f ∨ T ⊢ ¬f` implying
`T` inconsistent. The nine axioms of NN are in the section "Languages
and Theories of Number Theory". In "Definition of Formula" he reports
that named variables cost constant renaming work and that de Bruijn
indices might have been better.

Castéran et al., *Hydras & Co.* (the `coq-hydra-battles`
documentation, version of 19 February 2024), chapter 4: `T1` with
`cons a n b` for `ω^a·(n+1)+b`, p. 74; `nf` by a Boolean `nf_b`, p. 80;
`lt` by a comparison function; Exercise 4.4, p. 87, `lt` is not
well-founded on all terms; Theorem `nf_Acc`, p. 89, every term in
normal form is accessible for `LT` (rendered); Corollary `T1_wf`,
p. 89.

Bryce and Goré, "A formally verified constructive proof of the
consistency of Peano arithmetic using ordinal assignments", arXiv
2603.00487v1 (2026, marked a draft; LaTeX source): Gentzen's proof in
Gödel's reformulation, verified in Coq. Its sections are the Hilbert
system for PA, ordinals in normal form with transfinite induction
(taken from Castéran and Contejean), the infinitary sequent calculus
`PA_ω`, cut elimination with ordinal bounds (`cut_elim`), consistency
of `PA_ω`, and the embedding of PA (`PA_Consistent`).

**Route.**

1. Synthetic computability with HProp-valued predicates: semi-deciders
   `X → ℕ → Bool` with `hexists`, partial functions step-indexed,
   `pf_returns` truncated. `minimal_n` turns a `hexists` of a decidable
   stage into a witness, which the partial decider's totalisation in
   Fact 10 needs.
2. The abstract theorems (Lemma 9, Fact 10, Theorem 12) for any
   `IsFormalSystem`. No Church's thesis yet.
3. Under the hypothesis `EPF`: the self-halting problems, Fact 15 and
   Fact 19 by diagonalisation, then Theorems 20 and 21. All abstract.
4. First-order arithmetic: `pa_sig` over the first node's syntax.
   Equality is a predicate, so the theory carries the equality axioms.
   A theory is an HProp predicate on closed formulas, and `tprv`
   derivability from finitely many of its members. Q's axioms, numerals,
   `Σ₁` formulas.
5. Under the hypothesis `CTQ`, Theorem 28 (2) and then Theorems 29 and
   30, by instantiating step 3 at the formal system of a consistent,
   enumerable `T ⊇ Q`. Deriving CTQ (Kirst and Peters, section 6) needs
   µ-recursive functions and the DPRM theorem; it is a far target, and
   the only place section 18's machine model enters.
6. Ordinal notations: `cnf`, `cnf_ltb`, `cnf_nf`, and `cnf_LT` the order
   restricted to normal forms. Accessibility of normal forms
   (`cnf_LT_accessible`) goes by Castéran's strengthened predicate
   (p. 88: accessibility of `cons a n b` for all `n` and `b`, by
   induction on accessibility of `a`), then `iswellfounded_cnf_LT`.
   Constructive.
7. Far target: Gentzen's consistency proof along Bryce and Goré.

**Lemmas in build order.**

```coq
(* landed 2026-10-31 as Logic/SyntheticComputability and
   Logic/FormalSystem, row (a); the Theorem 12 there also takes an
   extension prv' sound for P *)
Definition semi_decider {X : Type} (P : X -> Type) (f : X -> nat -> Bool) : Type
  := forall x, P x <-> hexists (fun k => f x k = true).
Definition decider {X : Type} (P : X -> Type) (d : X -> Bool) : Type := forall x, P x <-> d x = true.
Definition pfun (X Y : Type) : Type := X -> nat -> option Y.
Definition pf_deterministic {X Y : Type} (f : pfun X Y) : Type
  := forall x k k' y y', f x k = Some y -> f x k' = Some y' -> y = y'.
Definition pf_returns {X Y : Type} (f : pfun X Y) (x : X) (y : Y) : HProp
  := hexists (fun k => f x k = Some y).
Class EPF := {
  epf_theta : nat -> pfun nat nat ;
  epf_theta_det : forall c, pf_deterministic (epf_theta c) ;
  epf_universal : forall f : pfun nat nat, pf_deterministic f ->
      hexists (fun c => forall x y, pf_returns (epf_theta c) x y <-> pf_returns f x y) }.
Class IsFormalSystem (S : Type) (neg : S -> S) (prv : S -> HProp) := {
  fs_semidec : {f : S -> nat -> Bool & semi_decider prv f} ;
  fs_consistent : forall φ, prv φ -> prv (neg φ) -> Empty }.
(* in a section over S neg prv `{!IsFormalSystem S neg prv} *)
Definition fs_complete : Type := forall φ, prv φ + prv (neg φ).
Definition fs_independent (φ : S) : Type := (prv φ -> Empty) * (prv (neg φ) -> Empty).
Lemma partial_decider
  : {d : pfun S Bool & pf_deterministic d
      * forall φ, (prv φ <-> pf_returns d φ true) * (prv (neg φ) <-> pf_returns d φ false)}.
Theorem complete_decidable : fs_complete -> {d : S -> Bool & decider prv d}.
Theorem weak_incompleteness {X : Type} (P : X -> HProp) (r : X -> S)
  (hr : forall x, P x <-> prv (r x)) : fs_complete -> {d : X -> Bool & decider P d}.
(* landed 2026-10-31 as Logic/Undecidability, row (b): self_halt and
   self_halt_val take the enumeration theta as an argument; Facts 15
   and 19 and Theorems 16 and 20 conclude hexists, since EPF's code is
   hexists, and the *_at lemmas give the point at a given code; Theorems
   20 and 21 take strongly_separates neg prv P Q r generically *)
(* in a section with `{EPF} *)
Definition self_halt (x : nat) : HProp := hexists (fun y => pf_returns (epf_theta x) x y).
Definition self_halt_val (b : nat) (x : nat) : HProp := pf_returns (epf_theta x) x b.
Theorem self_halt_undecidable (d : pfun nat Bool) (hd : pf_deterministic d)
  (h : forall x, self_halt x <-> pf_returns d x true)
  : {x : nat & (self_halt x -> Empty) * forall b, pf_returns d x b -> Empty}.
Theorem self_halt_inseparable (s : pfun nat Bool) (hs : pf_deterministic s)
  (h : forall x, (self_halt_val 1%nat x -> pf_returns s x true)
                 * (self_halt_val 0%nat x -> pf_returns s x false))
  : {x : nat & (self_halt_val 1%nat x -> Empty) * (self_halt_val 0%nat x -> Empty)
               * forall b, pf_returns s x b -> Empty}.
Definition strongly_separates (r : nat -> S) : Type
  := forall x, (self_halt_val 1%nat x -> prv (r x)) * (self_halt_val 0%nat x -> prv (neg (r x))).
Theorem goedel_rosser (r : nat -> S) (hr : strongly_separates r)
  (prv' : S -> HProp) `{!IsFormalSystem S neg prv'} (ext : forall φ, prv φ -> prv' φ)
  : {φ : S & fs_independent neg prv' φ}.
Theorem essential_undecidability (r : nat -> S) (hr : strongly_separates r)
  (prv' : S -> HProp) `{!IsFormalSystem S neg prv'} (ext : forall φ, prv φ -> prv' φ)
  (d : S -> Bool) : decider prv' d -> Empty.

(* landed 2026-10-31 as Logic/Robinson and Logic/RobinsonIncompleteness,
   row (c1): numerals num are polymorphic in the scope, so wk0 is not
   needed; tprv is merely NdcTheory of Logic/TarskiSound; CTQ drops
   sigma1 (unused, so the hypothesis is weaker) and EPF is assumed
   beside it; Theorem 29 takes a semi-decidable tprv T, where the
   statement below takes an enumerable T, which is row (c2); Theorem 30
   needs neither. Robinson.v's Q axioms recur on the first argument *)
(* proposed: Logic/Robinson, over the first node's syntax *)
Inductive pa_func := pa_zero | pa_succ | pa_plus | pa_mult.
Inductive pa_pred := pa_eq.
Definition pa_sig : FolSig
  := Build_FolSig pa_func (fun f => match f with pa_zero => 0%nat | pa_succ => 1%nat | _ => 2%nat end)
       pa_pred (fun _ => 2%nat).
Definition theory : Type := form pa_sig 0 -> HProp.
Definition tprv (T : theory) (φ : form pa_sig 0) : HProp
  := hexists (fun Γ : list (form pa_sig 0) => (forall ψ, InList ψ Γ -> T ψ) * nd clas Γ φ).
(* in a section over (robinson : theory) *)
Definition sigma1 {n : nat} (φ : form pa_sig n) : Type.
Definition numeral (k : nat) : term pa_sig 0.
Definition sub2 {n : nat} (a b : term pa_sig n) : Fin 2 -> term pa_sig n
  := fun i => match i with inl _ => a | inr _ => b end.
Definition feq {n : nat} (a b : term pa_sig n) : form pa_sig n := fatom (Sg := pa_sig) pa_eq (sub2 a b).
Definition fiff {n : nat} (φ ψ : form pa_sig n) : form pa_sig n := fand (fimp φ ψ) (fimp ψ φ).
Definition wk0 (t : term pa_sig 0) : term pa_sig 1 := rename t fin_incl.
Definition v0 : term pa_sig 1 := tvar (var0 (n := 0)).
Definition CTQ : Type
  := forall f : pfun nat nat, pf_deterministic f ->
     hexists (fun φ : form pa_sig 2 => sigma1 φ *
       forall x y, pf_returns f x y <->
         tprv robinson (fall (fiff (fsubst φ (sub2 (wk0 (numeral x)) v0)) (feq v0 (wk0 (numeral y)))))).
Theorem robinson_essentially_incomplete (ct : CTQ) (T : theory)
  (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
  (henum : {f : form pa_sig 0 -> nat -> Bool & semi_decider T f})
  : {φ : form pa_sig 0 & (tprv T φ -> Empty) * (tprv T (fneg φ) -> Empty)}.
Theorem robinson_essentially_undecidable (ct : CTQ) (T : theory)
  (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
  (d : form pa_sig 0 -> Bool) : decider (tprv T) d -> Empty.

(* landed 2026-10-31 as Logic/FormDec, Logic/NdCheck, Logic/NdEnum
   and Logic/RobinsonEnum, row (c2): chk d c Γ φ is a fuelled checker whose
   code names a rule, the codes of the derivations above it and
   FormEnum codes of the formulas and term the rule leaves open;
   semi_decider_ndctheory takes as hypotheses the first N outputs of
   the theory's enumerator. Row (c3) needs Q consistent: nd is
   classical, so soundness in nat needs tarski_sound's exploding
   structures or a negative translation, not plain truth in nat. *)
Theorem semi_decider_ndctheory (T : form Sg n -> Type) (e : nat -> option (form Sg n))
  (he : enumerator T e) : semi_decider (fun φ => merely (NdcTheory T φ)) (ndc_semi fe pe T e).
Theorem robinson_essentially_incomplete_enum (T : theory)
  (hQ : forall φ, robinson φ -> T φ) (hcons : tprv T fbot -> Empty)
  (e : nat -> option (form pa_sig 0)) (he : enumerator (fun φ => T φ) e)
  : hexists (fun φ => fs_independent fneg (tprv T) φ).

(* landed 2026-10-31 as Logic/RobinsonModel and Logic/RobinsonChurch,
   row (c3): Q consistent by ggn and tarski_sound_intu in nat_model;
   ctq_theta deterministic by robinson_num_eq; sigma1 is data
   (quantifier count, Delta1 matrix); CTQ_sigma1 gives CTQ. *)
Definition epf_of_ctq (ct : CTQ) : EPF.
Theorem robinson_consistent : tprv robinson fbot -> Empty.

(* landed 2026-10-31 as Logic/CantorNormalForm and
   Logic/CantorWellFounded, row (d): cnf_lt is cnf_ltb a b = true;
   cnf_LT_accessible needs no normal-form hypothesis, since a term out
   of normal form has nothing below it; also not_iswellfounded_cnf_lt
   and the transfinite induction cnf_nf_ind *)
Inductive cnf : Type :=
| cnf_zero : cnf
| cnf_cons : cnf -> nat -> cnf -> cnf.   (* ω^a · (n+1) + b *)
Definition cnf_ltb : cnf -> cnf -> Bool.
Definition cnf_lt (a b : cnf) : Type := cnf_ltb a b = true.
Definition cnf_nf : cnf -> Bool.
Definition cnf_LT (a b : cnf) : Type := (cnf_nf a = true) * cnf_lt a b * (cnf_nf b = true).
Global Instance ishset_cnf : IsHSet cnf.
Lemma cnf_lt_trans (a b c : cnf) : cnf_lt a b -> cnf_lt b c -> cnf_lt a c.
Lemma cnf_lt_not_wf : {f : nat -> cnf & forall k, cnf_lt (f (S k)) (f k)}.
Theorem cnf_LT_accessible (a : cnf) : Accessible cnf_LT a.
Global Instance iswellfounded_cnf_LT : IsWellFounded cnf_LT.

(* far target; (peano : theory) holds Q's axioms and the induction schema *)
Theorem pa_consistent : tprv peano fbot -> Empty.
```

**Already in Quince.**

- The first node's syntax, `nd clas`, `sfsubst`; the cut node is not
  needed until Gentzen's proof, and there `PA_ω` has its own cut
  elimination.
- `OrderTheory/WellFounded`: `Accessible`, `IsWellFounded`, `wf_ind`,
  `accessible_subrelation`, `iswellfounded_pullback`.
  `OrderTheory/Ordinal` (`IsOrdinal`) and `OrdinalOfOrdinals`: a later
  lemma could show that `cnf` in normal form with `cnf_LT` is an
  ordinal in the HoTT Book sense, linking the notation to Quince's
  ordinals.
- `Combinatorics/BoundedSearch`: `minimal_n`; the kernel's `Truncations.Core`
  (`hexists`, `merely`).

**Obstacles.**

- Never with `ExcludedMiddle`. In Coq-HoTT, `ExcludedMiddle` gives
  `P + ¬P` as data for every HProp `P`, so it turns `self_halt` into a
  function `ℕ → Bool` deciding it, against Fact 15. `EPF` or `CTQ`
  together with `ExcludedMiddle` is therefore inconsistent in Quince's
  foundation. (In Coq's `Prop`, excluded middle produces no functions.)
  Kirst and Peters warn of this in general terms on p. 30:5; the HoTT
  form is this hint's observation. Files assuming `EPF` or `CTQ` must
  not import classical sections, and this node cannot share a section
  with the Kripke node's classical completeness.
- `EPF` and `CTQ` are section hypotheses (classes or arguments), never
  axioms (`proofs.md`). Church's thesis is consistent with univalent
  type theory: Swan and Uemura, "On Church's thesis in cubical
  assemblies", arXiv 1905.03014, abstract (read).
- Equality: the first node's syntax has no equality rules. `robinson`
  and `peano` must include reflexivity, symmetry, transitivity and
  congruence for `S`, `⊕`, `⊗`, `=`. Kirst and Peters use a syntax with
  built-in `≡` (p. 30:5); O'Connor works in a language with `<` (NN).
  Q's exact axiom list was not read in either text and is from memory.
- The CTQ statement above was typechecked as a shape; the batch should
  check its substitution indices with an `Example` on a concrete
  formula (`proofs.md`, Test before proving).
- Scope: the node says "Robinson arithmetic essentially incomplete and
  undecidable"; with CTQ as a hypothesis that is two batches. Deriving
  CTQ needs µ-recursive functions and DPRM (Kirst and Peters, section
  6). That is a far target of its own, and the only use of section 18's
  machine-model row; the row's prerequisite was narrowed to say so.
- `cnf_lt` is not well-founded on all terms (Castéran's Exercise 4.4),
  so well-foundedness is stated for `cnf_LT`, the order restricted to
  normal forms, as Castéran's `LT`.
- Gentzen's proof is a far target. Bryce and Goré's development is a
  2026 draft, and their `PA_ω` derivations are infinitely branching
  trees (an ω-rule). In Quince these are functions `nat → ptree`, and
  equality of derivations then needs Funext.

**Split.** (a) synthetic computability and the abstract theorems
without Church's thesis (Lemma 9 to Theorem 12); (b) under `EPF`,
Facts 15 and 19, Theorems 20 and 21; (c) Robinson arithmetic and its
essential incompleteness and undecidability under `CTQ`, split on
2026-10-31 into (c1), for theories with semi-decidable derivability,
and (c2), enumerating derivations, `Σ₁` and Fact 25; (d) ordinal
notations below ε₀, well-founded; (e) far: CTQ from µ-recursive
functions; (f) far: Gentzen's consistency proof. (d) is independent of
the rest and can go first.

**Landed** (2026-10-31): (d), as `Logic/CantorNormalForm` (`cnf`,
`decpaths_cnf`, `cnf_ltb`, `cnf_nf`, `cnf_LT`) and `CantorWellFounded`
(`cnf_lt_trans`, `cnf_lt_not_wf`, `cnf_cons_accessible`,
`cnf_LT_accessible`, `iswellfounded_cnf_LT`, `cnf_nf_ind`). Not yet:
ordinal arithmetic on notations, and `cnf` in normal form as an
`IsOrdinal`; (f) needs at least the first.

**Split again** (2026-10-31): (e) into (e1) µ-recursive algorithms and
`EPFµ` with algorithms as codes; (e2) an enumeration of algorithms, so
`Θµ` indexed by numbers and `EPF` from `EPFµ`; (e3) Lemma 32 and
Fact 33; (e4) far: DPRM and the Diophantine-to-Q reduction; (e5)
Fact 34. Kirst and Peters, section 6, pp. 30:11-30:13, read in text.
Fact 33's proof (p. 30:12) derives a contradiction from `Q ⊢ ¬ψ(n)` and
`ℕ ⊨ ψ(n)` by soundness. Quince's `tprv` is classical and reaches the
model only through `ggn` (`robinson_sound_ggn`), and `ℕ ⊨ ψ` does not
give `ℕ ⊨ ggn ψ` constructively for every `ψ`. So (e3) needs the
matrix's truth stable, which holds for formulas built from equations
with bounded quantifiers. The iterated form needs no Lemma 32: take the
witnesses one quantifier at a time.

**Landed** (2026-10-31): (e1), as `Logic/MuRecursive` (`mualg`,
`mu_rel`, `mu_eval`, `mu_add`), `MuRecursiveSteps` (`mu_seq_some`,
`mu_search_sound`, `mu_search_complete`, `mu_fuel_below`) and
`MuRecursiveEval` (`mu_eval_mono`, `mu_eval_sound`, `mu_eval_complete`,
`mu_rel_functional`, `mu_theta`, `mu_theta_returns`, `EPF_mu`), after
Larchey-Wendling and Forster, arXiv 2003.04604v5, Figure 2, p. 35:24
(rendered). Arguments are `Fin k -> nat`, a new one last; the
evaluator spends one unit of fuel per constructor and searches the
first `c` candidates when minimising. Completeness uses Funext through
`mu_seq_all`. For (e2): `mualg` is an indexed inductive with a
function argument in `mu_comp`, so its enumeration goes by an encoding
into `nat` (or a list of tokens) and a decoder that may fail, not by
an equivalence.

**Landed** (2026-10-31): (e2), as `Logic/MuRecursiveEnum` (`mudec`,
`muenum`, `mudec_hits`, `muenum_hits`, `mu_Theta`, `mu_Theta_det`,
`EPF_mu_nat`, `EPF_mu_nat_iff`, `epf_of_epf_mu`). The decoder reuses
`FormEnum`'s `fin_dec`, `vec_dec`, `node_code` and `fin_common_depth`;
a code decoding to no unary algorithm returns nothing, as does
`mu_loop`, the minimisation of a successor, which stands for such a
code in `EPF_mu_nat_iff`. Definition 31
rendered (p. 30:12).

**Split again** (2026-10-31): (e3) into (e3a), Fact 33 in iterated
form for stable matrices, and (e3b), Lemma 32. Fact 33 rendered
(p. 30:12).

**Landed** (2026-10-31): (e3a), as `Logic/SigmaCompleteness` (`nsat`,
`nsat_fsubst`, `nat_stable`, `fpositive`, `nat_stable_positive`,
`nsat_fexs`, `tprv_exI`, `tprv_fexs`, `sigma1_complete`,
`sigma1_complete_positive`). `nat_stable ψ` says that truth of `ψ` in
ℕ implies truth of `ggn ψ`; formulas built from ⊥, atoms, ∧, ∨ and ∃
are stable, so a Diophantine matrix (an equation) is. `nsat_fsubst`
comes from `tsat_kforce` and `kforce_fsubst`. For (e5): the matrix
must also be `Δ₁`, which for an equation of closed terms needs Q to
evaluate closed terms to numerals and refute distinct numerals; that
is not yet in the library (only `q_refl` and `q_succ_neq_zero`).

**Landed** (2026-11-17): (e3a2), as `Logic/SigmaCompletenessFull`
(`iprv`, `nsat_q_axiom`, `robinson_sound_intu`, `delta1i`, `sigma1i`,
`delta1_of_delta1i`, `sigma1i_complete`, `sigma1i_complete_closed`,
`sigma1_complete_delta1i`, `nat_stable_lem`, `sigma1_complete_lem`).
Definition 23 is read per flavour: with `⊢` intuitionistic, Q's
derivations hold in ℕ untranslated, and the paper's proof goes through
with no hypothesis. With `⊢` classical, Fact 33 is proved for every
closed `sigma1` formula under `ExcludedMiddle`, through `tsat_ggn`. Not
attempted: the classical flavour with no hypothesis at all; it asks
truth in ℕ to give truth of `ggn ψ` for the matrix, which for a matrix
with `→` or `∀` is a double-negation shift. Pages 30:10 and 30:12
rendered.

**Split again** (2026-10-31): (e3b) into (e3b1), Q on open formulas
and closed equations `Δ₁`, and (e3b2), Lemma 32 itself.

**Landed** (2026-10-31): (e3b1), as `Logic/RobinsonOpen` (`qctx`,
`qin`, `qin_shift`, `tprv_of_nd`, `qd_sym` to `qd_cases`) and
`RobinsonLeibniz` (`qd_term_cong`, `qd_fsubst_imp`, `qd_finst`,
`qd_num_plus`, `qd_num_mult`, `qd_teval_closed`, `qd_num_neq`,
`q_decide_feq`, `delta1_feq`, `delta1_fand` and the other
connectives). Derivations are `nd clas Γ φ` at any scope from a
context `Γ` with `qin Γ`, so hypotheses and binders need no closure;
`qin_cons` and `qin_shift` carry `qin` under them, and `nd_shift_feq`
shifts an equation. For (e3b2): addition recurs on its first argument,
so `∃k. n̄ = k + y` gives `y ≤ n` by cases on `k` (`qd_cases`), and
`∃k. n̄ = x + k` by cases on `x`; an equation `n̄ = t` comes from
`qd_teval_closed`, and a bound `x = ī` is substituted with `qd_finst`.

**Split again** (2026-10-31): (e3b2) into (e3b2a), bounded
existentials `Δ₁`, and (e3b2b), the merge of two existentials and
Lemma 32 over a whole prefix.

**Landed** (2026-10-31): (e3b2a), as `Logic/RobinsonBounded`
(`nd_of_tprv`, `qd_closed`, `qd_bound_l`, `qd_bound_r`,
`hor_bounded_search`, `delta1_fsubst`, `fbex_l`, `fbex_r`,
`delta1_fbex_l`, `delta1_fbex_r`). `fbex_l t χ` is
`∃x. (∃k. t = x + k) ∧ χ(x)` and `fbex_r t χ` the same with `k + x`;
`t` sits under both binders as `tsh2 t`, and `fsubst_fbex_l` pushes a
substitution inside. No disjunction is built: `qd_bound_l` takes a
goal `C` and a derivation of `x = ī ⇒ C` for each `i ≤ n`. For
(e3b2b): Kirst and Peters' `ψ(z)` is `fbex_l v0 (fbex_r v1 φ')`, with
`φ'` the matrix renamed past `z` (`delta1_fsubst` keeps it `Δ₁`); the
merge needs `Q ⊢ (∃x∃y φ) ↔ ∃z ψ(z)` at open scope, with `z := x + y`
and the witnesses `k := y`, then `k := x`, both by `qd_refl`.

**Landed** (2026-10-31): (e3b2b), as `Logic/RobinsonMerge`
(`merge_sub`, `fmerge`, `sub_xy`, `delta1_fmerge`, `qd_fbex_l_intro`,
`qd_fbex_r_intro`, `qd_fmerge_intro`, `qd_fmerge_fwd`, `qd_fmerge_bwd`)
and `SigmaPrefix` (`qequiv`, `qd_fex_mono`, `qequiv_fexs`,
`sigma1_prefix`, `sigma1_fex`, `tprv_sigma1_fex`). `qd_fmerge_intro`
states the forward direction for any substitution `τ` and witnesses
`a`, `b`, which keeps the shifts of the two `nd_exE` steps out of the
proof. For (e5): `fbex_l` and `fbex_r` add only `∃`, `∧` and
equations, so `fmerge φ` is `fpositive` when `φ` is, and
`sigma1_complete_positive` then applies to `fex (fmerge φ)`; that
lemma is not yet stated.

**Split again** (2026-10-31): (e4) into (e4a), Diophantine equations
weakly Σ₁-representable in Q (Kirst and Hermes, J. Autom. Reason.
67:13 (2023), sections 4 and 5); (e4b), Diophantine relations and
functions and their closure (Larchey-Wendling and Forster, LMCS 18:1
(2022), Propositions 2.2 to 2.6, section 4); (e4c), exponentiation
Diophantine (Theorem 2.7, section 5.1); (e4d), bounded universal
quantification (Theorem 2.8, section 5.2); (e4e), DPRM for Minsky
machines through FRACTRAN (sections 6 to 8, Theorem 8.3); (e4f),
µ-recursive algorithms compiled to Minsky machines (section 10). (e5)
needs (e4a) and (e4f). Read in text: Larchey-Wendling and Forster,
the abstract, section headings and section 8 (pp. 35:20-35:21);
Kirst and Hermes, pp. 9-13, p. 12 rendered.

**Landed** (2026-10-31): (e4a), as `Logic/RobinsonFriedman`
(`nat_fmodel`, `fmodel_texploding`, `fdn`, `tsat_fggn_q_axiom`,
`robinson_sound_friedman`, `fggn_positive`, `sigma1_sound_positive`)
and `Diophantine` (`dpoly`, `dp_eval`, `dp_term`, `teval_dp_term`,
`dio_solvable`, `dio_form`, `nums`, `fpositive_fsubst`,
`fpositive_fexs`, `fin_app_compose`, `dio_weak_repr`,
`IsDiophantine`, `diophantine_weak_repr`). The Friedman translation
needs no new syntax: `tsat`'s second argument reads `⊥` as `A`, and
reading equations as `x = y ∨ A` makes the model exploding, so
`tarski_sound_intu` and `ggn_correct` apply unchanged. So a positive
sentence Q derives is true in ℕ, the converse of
`sigma1_complete_positive`. For (e5): the last step of Fact 34 is
`sigma1_sound_positive` applied to `fex (fmerge φ)`, once `fmerge`
keeps `fpositive`. For (e4b): `IsDiophantine` takes one equation of
`dpoly`s; Larchey-Wendling and Forster's `Drel` is closed under `∧`,
`∨` and `∃` by Diophantine logic formulas first (section 4 turns a
formula into one equation), so (e4b) may define its own formulas and
reach `IsDiophantine` at the end.

**Split and landed** (2026-11-17): (e4a2) into (e4a2a) and (e4a2b);
(e4a2a) as `Logic/RobinsonQPrime` (`qp_ax`, `qprime`, `qpctx`,
`qpd_inst`, `qpd_refl` to `qpd_mult_succ`, `qpd_num_plus`,
`qpd_num_mult`, `qpd_teval`, `iprv_of_qpd`) and `QPrimeH10`
(`qprime_dio_iprv`,
`qprime_dio_tprv`, `qprime_dio_model`, `FriedmanSound`, `h10`,
`h10_form`, `theory_sound_friedman`, `theory_sound_positive`,
`theory_consistent`, `h10_theory_iff`, `h10_reduction`,
`complete_decides_h10`). `Q′` keeps Q's equality axioms; derivations
are `nd intu qpctx` at scope 0, which suffices since every term is
closed once the numerals are substituted, and `iprv_tprv` gives the
classical flavour. `RobinsonFriedman`'s argument runs for any theory
whose axioms hold translated in `nat_fmodel A` for every `A`; with
`A := Empty` it gives consistency, so `isformalsystem_theory` needs
only the semi-decider. For (e4a2b): compose `complete_decides_h10`
with (e4e6)'s reduction of the halting problem to `h10` through
`decider_reduction`; (e4e6) may state `H10` over `dpoly` with
parameters, and `h10` is the instance with none. Read: the ITP 2021
version, pp. 23:7-23:9; the journal version could not be downloaded
(backlog). The row cites the ITP version's pages; its Facts 19, 24
and Theorems 25, 26 are the journal version's Facts 20, 25 and
Theorem 34 by the row as split.

**Split again** (2026-10-31): (e4b) into (e4b1), Diophantine logic
with Propositions 2.2, 2.4 and 2.5, and (e4b2), the reduction to one
equation (sections 3 and 4) and Proposition 2.6.

**Landed** (2026-10-31): (e4b1), as `Logic/DioLogic` (`dform`,
`vcons`, `df_sem`, `df_sem_ext`, `vlift`, `df_ren`, `df_sem_ren`,
`Drel`, `drel_and`, `drel_or`, `drel_ex`, `drel_equiv`, `drel_ren`)
and `DioFun` (`Dfun`, `dfun_var`, `dfun_cst`, `dfun_ren`, `dfun_bin`,
`dfun_add`, `dfun_mul`, `drel_feq`, `drel_true`, `drel_false`,
`drel_le`, `drel_lt`, `drel_neq`). Valuations are `nat -> nat`, as in
the source, not `Fin n -> nat` as in `Diophantine`. A new shape goes
through `drel_equiv` to a relation built from the maps; `drel_ex`'s
`T` must be given explicitly, as in `drel_le`. The closures are
`Defined`, so `.1` computes the formula. `Logic/` may not use the
`ring` tactic (no Stdlib import, no `Numbers/`), so (e4b2)'s
sums-of-squares identities need hand proofs over `Spaces.Nat.Core`;
`equiv_leq_add` and `neq_iff_lt_or_gt` are there. For (e4b2):
`IsDiophantine` fixes `n` parameters, so a `dform` whose free
variables are below `n` gives an `IsDiophantine` relation on
`Fin n -> nat` by extending a valuation by zero.

**Landed** (2026-10-31): (e4b2), as `Logic/DioConvex` (`nat_sq_gap`,
`nat_sq_split`, `nat_sq_and`, `nat_prod_or`), `DioSingle` (`upoly`,
`up_eval`, `up_subst`, `up_l`, `up_r`, `dsingle`, `ds_sem`, `dsingle_and`,
`dsingle_or`, `dsingle_ex`, `df_single`, `df_single_spec`, `drel_single`),
`DioFinite` (`fin_of_nat_opt`, `vext`, `up_to_dp`, `ds_isdiophantine`,
`drel_isdiophantine`) and, in `DioFun`, `nat_ndivides_iff` and
`drel_ndivides`. The reduction skips section 3's elementary
constraints: unknowns are `Fin m`, and `∧`, `∨` put the two halves'
unknowns in the blocks of `Fin (m₁ + m₂)` (`fin_app`), so no renaming
is needed. To get `IsDiophantine R` for `R` on `Fin n -> nat`, prove
`Drel (fun ν => R (fun i => ν (fin_to_nat i)))` with the closures and
apply `drel_isdiophantine` (it needs `Funext`); `fin_to_nat` numbers
`inr tt : Fin (S n)` as `n`, so in `Fin 2` the parameter `inl (inr tt)`
is variable `0` (example `isdiophantine_ndivides`). Non-divisibility
is `~ NatDivides u v`, from `Combinatorics/NatDivides`.

**Landed** (2026-11-17): (e4b3), as `Logic/DioSingleList` (`sum_dbl`,
`sum_sq`, `pairs_eq`, `nat_sq_list`, `npoly`, `np_eval`, `npoly_size`,
`nsingle`, `ns_sem`, `dc_pair`, `dcs_single`, `dcs_single_spec`,
`dcs_single_size`, `drel_nsingle`) and `Logic/DioSingleFin`
(`np_ubound`, `np_fin`, `ns_fin`, `ns_fin_spec`, `drel_single_elem`).
`npoly` has unknowns and
parameters in ℕ; `np_fin n` sends an unknown not below `n` to `0`, so
`up_eval (np_fin n p) w ν = np_eval p (vext w) ν` holds with no bound
(`up_eval_np_fin`). An index below `n` reaches `Fin n` by
`finnat_to_fin` (`Hierarchy/FinNat`), whose `fin_to_nat` is the index
by `path_finnat_to_fin_to_finnat` (`vext_below`). HoTT's `Types` is
needed though the file compiles without it: without it a definition's
body prints `(fun _ : Unit => 1) u0` for `unit_name 1 u0`.

For (e4c) to (e4e5): `Combinatorics/NatNormalize`'s tactic `nat_norm`
(landed 2026-10-31) proves any commutative-semiring identity `a = b`
in `nat`, treating every other subterm (`-`, `/`, `^`, function
applications) as an atom; it fails with "the sides differ as
polynomials" otherwise. Mathlib's `NumberTheory/PellMatiyasevic.lean`
(Apache-2.0; 931 lines) is the closest formal source for (e4c): the
Pell sequences `xn`, `yn` for `a > 1`, `d = a² - 1`, their addition
laws, `y_dvd_iff`, the congruences, `matiyasevic` and
`eq_pow_of_pell`. It works in `ℤ√d`; over `nat` the Pell equation reads
`x·x = d·y·y + 1`.

**Split again** (2026-10-31): (e4c) into (e4c1), the Pell sequences,
their equation, addition laws, recurrences and growth, and every
solution a Pell pair; (e4c2), divisibility (`y_dvd_iff`,
`dvd_of_ysq_dvd`, `xy_coprime`, `yn_modEq_a_sub_one`, `yn_modEq_two`);
(e4c3), the congruences (`xn_modEq_x4n_add`, `eq_of_xn_modEq`,
`x_sub_y_dvd_pow`, `xy_modEq_of_modEq`); (e4c4), `matiyasevic` as a
`Drel`; (e4c5), `eq_pow_of_pell` and Theorem 2.7. Each follows
Mathlib's statements with fresh proofs over ℕ, so the files are
original. Read: the Lean statements of `PellMatiyasevic.lean`; the
rendered p. 35:15 of Larchey-Wendling and Forster, whose own route
(`x² − bxy + y² = 1`, the sequence `α_b`) is not followed.

**Landed** (2026-10-31): (e4c1), as `Logic/Pell` (`pell_d`, `pell`,
`pell_x`, `pell_y`, `pell_d_succ`, `pell_step_norm`, `pell_eq`,
`pell_add`, `pell_x_rec`, `pell_y_rec`, `pell_x_pos`, `pell_pow_le`,
`pell_y_strict`, `pell_x_strict`, `pell_y_ge`, `pell_x_gt`) and
`PellSolutions` (`nat_sq_le`, `nat_sq_lt`, `pell_solution`,
`pell_solution_iff`). The method: destruct `a` as `S b` and rewrite
`pell_d_succ` (`pell_d (S b) = b + b * S b`), so `a² = d + 1` is a
polynomial identity and `nat_norm` proves every step; an identity
with `x² − d·y²` is stated with both sides added, then cancelled by
`isinj_nat_add_r`. Truncated subtraction appears only in `pell_d`;
the descent takes each difference as an `equiv_leq_add` witness.
`rewrite (_ : P) by tac` does not work here: `assert (E : P) by tac;
rewrite E`. Inside a `set` variable, `nat_norm` sees an atom, so
unfold it first. For (e4c2): divisibility is `NatDivides` from
`Combinatorics/NatDivides`; Mathlib's `y_dvd_iff` needs
`pell_add` and the strict growth of `y`, and its `xn_modEq`
lemmas need a subtraction law (`yz_sub`), which over ℕ is best
stated as `y_{m+n}`-form addition, not with `−`.

**Landed** (2026-10-31): (e4c2), as `Combinatorics/NatCongruence`
(`nat_cong`, `nat_cong_trans`, `nat_cong_add`, `nat_cong_mul`,
`nat_cong_pow`, `nat_cong_scale`, `nat_cong_divisor`,
`nat_cong_zero_iff`, `nat_cong_unit_divides`), `Logic/PellDivides`
(`pell_xy_coprime`, `pell_x_sq_cong`, `pell_y_mul_dvd`,
`pell_y_zero_iff`, `pell_y_dvd_iff`, `pell_cong_pred`,
`pell_y_cong_two`) and `PellSquare` (`pell_mul_cong`, `pell_ysq_dvd`,
`pell_dvd_of_ysq_dvd`). Congruence is `nat_cong k u v`, witnesses
`i`, `j` with `u + k·i = v + k·j`: one polynomial equation, so (e4c4)
can turn each congruence of `matiyasevic` into a `Drel` directly.
Coprimality is never needed for cancelling: `x_n² ≡ 1` modulo any
divisor of `y_n` (`pell_x_sq_cong`), so `nat_cong_unit_divides`
cancels `x_n` and its powers. `pell_mul_cong` is Mathlib's
`xy_modEq_yn` at `k + 1`. For (e4c3): Mathlib's `x_sub_y_dvd_pow`
and `xn_modEq_x2n_sub` subtract; restate each with the subtracted
term moved to the other side of a `nat_cong`, and the bound lemma
`eq_of_xn_modEq` needs a new `nat_cong` law: congruent numbers below
the modulus are equal. In HoTT's `nat`, `destruct ... eqn:` is not
available; use a `nat_case` lemma, as in `PellSquare`. A `_` of type
`(n | m)` or `n < m` in `refine` is often filled by instance search,
so the goal count differs from what the tactic expects.

**Landed** (2026-10-31): (e4c3), as `Logic/PellCongruence`
(`pell_x_add_sub`, `pell_x_reflect`, `pell_x_anti`, `pell_x_period`,
`pell_x_period_mul`, `pell_x_reflect4`, `pell_cong_of_cong`,
`pell_x_sub_y_cong`), `PellResidue` (`pell_x_inj`, `pell_x_mono`,
`pell_x_two_lt`, `pell_x_cong_eq`, `pell_x_cong_eq4`,
`pell_x_cong_index`) and `nat_cong_lt_eq` in
`Combinatorics/NatCongruence`. The reflection rests on
`x_i + x_{i+2k} = 2·x_k·x_{i+k}`, so Mathlib's `x_{2n−j}` becomes a
hypothesis `i + j = n + n`. `x_sub_y_dvd_pow` is stated with `y + c = a`
and `2ay = t + (y² + 1)`, the form `eq_pow_of_pell` uses (`ta`).
Mathlib's `eq_of_xn_modEq` lemmas compare `%` remainders and carry an
exception at `a = 2, n = 1`; with `0 < i ≤ n` assumed, as
`matiyasevic` has it, the exception never arises, and the one hard case
(`x_n = x_i + x_m`, `i, m < n`) fails because `x_{n'+1} > 2x_{n'}`.
For (e4c4): `matiyasevic` also needs the Chinese remainder theorem for
coprime `u` and `4y` to choose `b`, and `pell_solution_iff` for the
converse; `Logic/PellSquare`'s `pell_dvd_of_ysq_dvd` gives `y_i ∣ n`.

**Landed** (2026-11-17): (e4c3a), as `pell_x_y_cong` in
`Logic/PellCongruence`: `x_n + y_n·y ≡ y_n·a + yⁿ` modulo `t`, given
`2ay = t + (y² + 1)` or `y² + 1 = t + 2ay`. `Logic/` cannot import
`Numbers/Int`, which holds ℤ's ring instance, so ℤ's divisibility by
`d` is read as congruence modulo `|d|`. Both sides satisfy
`u_{k+2} + u_k ≡ 2a·u_{k+1}`, the right one because `y² + 1 ≡ 2ay`
in either case, and agree at `0` and `1`.

**Split** (2026-10-31): (e4c4) into (e4c4a), the characterisation as an
equivalence over ℕ, and (e4c4b), the relation as a `Drel`.
**Landed** (2026-10-31): (e4c4a), as `Logic/Matiyasevic` (`mat_witness`,
a record of `u, v, s, t, b` and the ten conditions; `mat_cond`;
`mat_backward`, `mat_forward`, `matiyasevic_iff`). No Chinese remainder
theorem is needed: with `d v² + 1 = u²`, `(d v²)² ≡ 1 (mod u)`, and
`(d v²)² = 4y·z` for `z = d²·v·f²·e` where `v = 2f = e·y`, so
`b = 4yz(a − 1) + 1` is `≡ 1 (mod 4y)` and `≡ a (mod u)`. For (e4c4b):
each field of `mat_witness` is an equation once `pell_d a` is named by
`d + 1 = a·a` (with `a > 0`), `1 < b` and `0 < v` are `b = c + 2` and
`v = c + 1`, `y² ∣ v` is `c·y·y = v`, and each `nat_cong` is already one
equation; `Logic/DioLogic` closes `Drel` under `∧`, `∨`, `∃` and
equivalence (Proposition 2.2), whose `∨` and `∃` are truncated while
`mat_cond`'s `+` and fields are not, so state the target relation with
truncations or as a proposition about `y = y_k(a)`.

**Landed** (2026-10-31): (e4c4b), as `Logic/DioPell` (`drel_cong`,
`drel_divides`, `pell_eq_poly`, `mat_rel`, `mat_rel_iff`, `drel_pell`
on `a, k, x, y`, `drel_pell_y` on `a, k, y`). The Pell equation is
`x·x + y·y = a·a·y·y + 1`, so `d` needs no unknown; `mat_rel` is
`mat_cond` with every `∨`, `∃` and witness truncated, equivalent to
`1 < a ∧ x = x_k(a) ∧ y = y_k(a)` since that is a proposition. The local
tactic `dio_rel` builds a `Drel` for any nest of `×`, `hor`, `hexists`,
`=`, `<`, `≤`, `nat_cong` and `∣` over polynomials; its `∃` pattern
must name the coercion, `trunctype_type (hexists (@?T ν))`, and a
`mat_rel` written with `*` reads as `nat_mul`, so it uses `prod`. For
(e4c5): Mathlib's `eq_pow_of_pell` needs `x_k(a)` and `y_k(a)` at the
same `k`, which `drel_pell` gives; `drel_isdiophantine` then turns the
result into `IsDiophantine`.

**Landed** (2026-10-31): (e4c5), as `Logic/DioPow` (`nat_pow_pos`,
`nat_pow_lt_base`, `nat_pow_le_exp`, `nat_le_pow`, since the S4-15 fix
in `Combinatorics/NatPow` with the base-2 `nat_pow_two_pos`,
`nat_pow_two_lt` and `nat_lt_pow_two`; `pow_gap`,
`pow_rel`, `pow_rel_iff`, `drel_pow`, `dfun_pow`), with `DioPell`'s
tactic exported as `dio_rel_with atom` (`atom` tried first, here
`exact (drel_pell_at _ _ _ _)`) and `drel_pell_at`. Mathlib's
`2an − n² − 1` is `t` with `2an = t + (n² + 1)`; `pow_gap` gives it and
`a ≤ t`, so `nᵏ < a ≤ t`, and `t` is unique by cancellation. `w = n +
k` replaces `max n k`. `drel_pow` and `dfun_pow` carry about 700
universe variables, from the nested `hexists`.

**Split again** (2026-10-31): (e4d) into (e4d1), Lucas's theorem
modulo 2 and the digit-wise order; (e4d2), the binomial coefficient
`Drel` as the `a`-th digit of `(1 + q)ᵇ` in base `q = 2^(b+1)` (p.
35:16), so `a ≼ b` is `Drel` through `nat_choose_odd_iff`; (e4d3),
projection (digit-wise AND) and sparse ciphers `a₁r² + a₂r⁴ + ⋯ +
aₙr^(2ⁿ)`, `r = 2^(4q)`, with `+` and `×` acting on the encoded
vectors and the ciphers of `[1; …; 1]` obtained by masking `u²` (p.
35:16, Appendix C on p. 35:38 for the overflows); (e4d4), Theorem 2.8
over a conjunction of elementary constraints (Theorem 3.1's
normal form, p. 35:16). The source only sketches (e4d3) and (e4d4) and
defers to Matiyasevich (1997), which this repository has not read; a
session that reaches (e4d3) reads that paper or the authors' Coq
library (`H10/Dio/dio_bounded.v`, licence to check) first. The LaTeX
source at v5 holds, after `\end{document}`, unpublished notes: `x ⊥ y
↔ x ≼ x + y`, and `a = b & c` iff there are `x`, `y` with `b = a + x`,
`c = a + y`, `a ≼ b`, `a ≼ c` and `x ⊥ y`; they are not part of the
work, so check them before use.

**Landed** (2026-10-31): (e4d1), as `Combinatorics/BinomialParity`
(`nat_choose_cong_two_step`, `nat_choose_two_even_even`,
`nat_choose_two_even_odd`, `nat_choose_two_odd_even`,
`nat_choose_two_odd_odd`, `nat_bitle_upto`, `nat_bitle`,
`nat_bitle_zero_l`, `nat_bitle_step`, `nat_choose_odd_iff`). Only
`p = 2`: Pascal's rule twice gives `C(n + 2, m + 2) ≡ C(n, m) + C(n, m
+ 2)`, and induction on `n` gives the four cases, with no factorials.
`nat_bitle a b` is `∀ k, nat_bitle_upto k a b`, digits peeled by
`NatDouble`'s `nat_split`, so the halving laws hold by unfolding and
no division is needed; odd is `nat_cong 2 x 1`, one equation.

**Landed** (2026-11-17): (e4d1a), as `Combinatorics/Lucas`
(`nat_choose_absorb`, `nat_choose_prime_divides`, `nat_choose_shift`,
`nat_choose_lucas_digit`, `nat_choose_lucas_divmod`, `lucas_prod`,
`nat_choose_lucas`). As in (e4d1), no factorials: `p ∣ C(p, j)` for `0
< j < p` from `(j + 1)·C(n + 1, j + 1) = (n + 1)·C(n, j)` and
`NatCoprime`'s `nat_coprime_divides_mul`, then `C(N + p, K) ≡ C(N, K)`
for `K < p` and `C(N + p, K + p) ≡ C(N, K + p) + C(N, K)` together by
induction on `N`, and Lemma B.1 by induction on `m`. HoTT's `nat_mul`
recurses on its first argument, so `S m * p` reduces to `p + m * p`
and Lemma B.1 is stated as the source writes it, `m * p + m0`.
Theorem B.2 at p. 35:38 omits `v₀ < p` from its hypothesis; it is
needed.

**Landed** (2026-10-31): (e4d2), as `Logic/DioBinomial`
(`binom_low`, `binom_low_succ`, `binom_expand`, `nat_choose_le_pow`,
`nat_choose_lt_pow`, `digit_bound`, `digit_unique`, `binom_digit`,
`choose_rel`, `choose_rel_iff`, `drel_choose`, `dfun_choose`,
`nat_cong_two_stable`, `drel_bitle`). No sums library: `binom_low b q
a` is `Σ_{i < a} C(b, i)qⁱ` by recursion on `a`, and `binom_expand`
gives `(1 + q)ᵇ = binom_low b q a + h·qᵃ` for every `a` by induction on
`b`, using Pascal's rule summed (`binom_low_succ`). The digit is one
equation with bounds, `(1 + q)ᵇ = L + c·Q + h·(q·Q)`, `L < Q = qᵃ`, `c
< q`; uniqueness is `nat_cong_lt_eq` twice. In `choose_rel` the
exponent is `1 + b`, which reduces to `S b`, not `b + 1`.
`dio_rel_with` takes powers through the atom `refine (drel_feq _ _);
dio_fun_pow`. `drel_bitle` removes the truncation of `merely (nat_cong
2 x 1)` by parity (`nat_parity`), so needs no `IsHProp (nat_bitle a
b)`.

**Split again** (2026-10-31): (e4d3) into (e4d3a), the digit-wise AND
and orthogonality Diophantine (p. 35:15 says only that the bitwise
operators come from `≼` and `+`); (e4d3b), sparse ciphers in base `r =
2^(4q)`, with AND commuting with base-`r` digits at distinct places
(Appendix C's displayed identity, `xᵢ < r`, `mᵢ < r`, `φ` injective)
and `+`, `×` on encoded vectors, `×` by `au & (r − 1)u′ = bc & (r −
1)u′` (Appendix C, equation 40 of Matiyasevich); (e4d3c), `u` and `u′`
Diophantine by masking `u²` with `w` and `2w` (p. 35:16). Appendix C
says the source skips how `u` and `u′` are encoded; Matiyasevich
(1997) spends a quarter of the paper on it, so a session that reaches
(e4d3c) reads that paper or the authors' Coq library first.

**Landed** (2026-10-31): (e4d3a), as `Combinatorics/BinaryMeet`
(`nat_meet_fuel`, `nat_meet`, `nat_meet_fuel_stable`,
`nat_meet_even_even`, `nat_meet_even_odd`, `nat_meet_odd_even`,
`nat_meet_odd_odd`, `nat_orth_iff`, `nat_meet_split`,
`nat_meet_orth_add`, `nat_meet_iff`) and `Logic/DioMeet`
(`drel_bitle_fun`, `drel_orth`, `meet_rel`, `meet_rel_iff`,
`drel_meet`, `dfun_meet`). `nat_meet a b` peels digits with
`nat_split` under fuel `a`; the four parity equations are its whole
API, and every proof after them is `nat_ind_strong` on the first
argument with `nat_parity` on each number, the even case split at
`0`. The notes after `\end{document}` hold: `x ⊥ y ↔ x ≼ x + y` is
`nat_orth_iff`, and `c = a & b` is `nat_meet_iff`. For (e4d3b), `x &
m` is `nat_meet`, and `nat_meet_orth_add` adds orthogonal parts.

**Split again** (2026-10-31): (e4d3b) into (e4d3b), base-`r` digits
with AND and `+` acting digit by digit (Appendix C's identity, pp.
35:39-35:40); (e4d3c), sparse ciphers and the product mask `au & (r −
1)u′ = bc & (r − 1)u′` with `r = 2^(4q)`; (e4d3d), `u` and `u′`
Diophantine (the former (e4d3c)).

**Landed** (2026-10-31): (e4d3b), as `Combinatorics/BaseDigits`
(`nat_meet_le_l`, `nat_meet_block`, `base_val`, `base_val_lt`,
`base_val_ext`, `base_val_add`, `base_val_meet`, `base_digit_unique`,
`base_val_unique`, `base_val_add_iff`, `base_val_meet_iff`). A number
is a digit family `d : nat → nat` and a length `N`, `base_val r d N =
d 0 + r · base_val r (d ∘ S) (N − 1)`, so no sums library is needed;
the source's injective places `φ(i)` become the places `0, …, N − 1`
with `0` in the unused ones, so a sparse cipher is `base_val` of a
family that is `0` off the places `2ⁱ`. Every bound is stated for all
`i`, not only `i < N`. `nat_meet_block` is the whole content: `(x +
2ᵏy) & (m + 2ᵏn) = (x & m) + 2ᵏ(y & n)` for `x, m < 2ᵏ`, by induction
on `k` with `nat_parity`. For (e4d3c), `(r − 1)` in base `r = 2ᵏ` is
the digit with all `k` bits set, so masking by it keeps a digit below
`r` whole (`nat_meet x (2ᵏ − 1) = x` for `x < 2ᵏ`, not yet proved).

**Landed** (2026-10-31): (e4d3c), as `Combinatorics/SparseCipher`
(`digit_shift`, `digit_unit`, `base_val_shift`, `base_val_extend`,
`base_val_scale`, `sparse`, `cipher`, `sparse_at`, `sparse_cases`,
`cipher_succ`, `cipher_mul_digits`, `cipher_add_iff`, `vec_one`,
`vec_one'`, `nat_meet_ones`, `cipher_mask_iff`, `cipher_mask_iff_pow`).
`sparse b n` adds `b (S n)` at the place `2ⁿ⁺¹` to `sparse b n` with
`digit_shift`, so no decidable equality enters the definition;
`sparse_cases` (by `dec` on the place) says every place is some `2ⁱ`
or holds `0`. `cipher_mul_digits` builds the product's digit family by
induction on `n`, from `(X + βR)(Y + γR) = XY + R(γX + β(Y + γR))`
with `R = r^(2ⁿ⁺¹)`: the new digits sit at the places above `2ⁿ⁺¹`,
where the old family is `0`. It keeps only the bound below `r`, the
zeros above `2ⁿ⁺¹` and the digit `bᵢcᵢ` at `2ⁱ⁺¹`, so the cross terms
of (C.1) and (C.2) are never computed. The mask theorem takes `r = 2ᵏ`
and the hypothesis `bᵢcⱼ + bⱼcᵢ < r`; `cipher_mask_iff_pow` meets it
for `r = 2^(4q)`. In a statement under `Local Open Scope nat_scope`,
`A * B` between types is multiplication: close sums and products of
types with `%type` and the equations inside with `%nat`. For (e4d3d),
`u` is `cipher r vec_one n` and `u′` is `cipher r vec_one' (S n)`.

**Landed** (2026-11-17): (e4d3c1), as `Combinatorics/CipherCross`
(`cipher_cross`, `cipher_cross_above`, `cipher_cross_low`,
`cipher_cross_high`, `cipher_mul_cross`, `nat_pow_two_add_le`,
`cipher_cross_pair`, `cipher_cross_diag`, `cipher_cross_other`,
`cipher_cross_ones_pair`, `cipher_cross_lt`, `cipher_cross_pow_lt`,
`cipher_cross_ones_pow_lt`). The digit family that `cipher_mul_digits`
builds inside its proof is a `Fixpoint` here, so the product identity
needs no bound and the digits are read off by induction on `n`: below
`2ⁿ⁺¹` the step adds nothing (`cipher_cross_low`), above it the digit at
`2ⁿ⁺¹ + s` is `c_{n+1}·sparse b n s + b_{n+1}·sparse c (n+1) s`
(`cipher_cross_high`). No sums library and no uniqueness of two-bit
binary numbers is needed.

**Split again** (2026-10-31): (e4d3d) into (e4d3d), `u` and `u′`
satisfy the system; (e4d3e), the system has no other solutions;
(e4d3f), `u` and `u′` as `Drel`. Matiyasevich (1997) is still unread.
The system is the one in the authors' Coq library of undecidability
(MPL-2.0, not on the allow-list; read at commit `11c41e06` for
statements only, see `docs/standards/licensing.md`):
`seqs_of_ones_dio` in `theories/H10/Matija/cipher.v` says that, for `0
< l` and `l + 1 < q`, `r = 2^(4q)`, the pair `(u, u′)` is the pair of
ciphers exactly when some `w`, `u₂` give `1 + (r − 1)w = r · r^(2^(l+1))`,
`u² = u′ + u₂`, `u′ = u² & w`, `u₂ = u² & 2w`, `r² + u′ = u + r^(2^(l+1))`
and `r⁴ ∣ u′`. Its converse (`const_1_cs`, about 200 lines over a sums
library) runs: `u′ ≼ w` makes `u′ = Σ_{i ≤ m} r^(kᵢ)` with `kᵢ`
increasing; `r⁴ ∣ u′` gives `k₀ ≥ 4`; the shift equation gives `u = r²
+ Σ_{i < m} r^(kᵢ)` and `k_m = 2^(l+1)`; squaring `u` and masking by
`w` keeps a prefix `Σ_{i < d} r^(2fᵢ)` (`const_u1_prefix`), and
uniqueness of base-`r` digits gives `k₀ = 4`, `kᵢ₊₁ = 2kᵢ`, so `kᵢ =
2^(i+2)` and `m + 1 = l`. That needs the digits of the square of an
arbitrary 0-1 number, the convolution this repository has avoided so
far.

**Landed** (2026-10-31): (e4d3d), as `Combinatorics/CipherOnes`
(`digit_shift_plus`, `digit_shift_scale`, `digit_shift_shift`,
`all_ones_eq`, `cipher_one_sq`, `cipher_one_sq_meet`,
`cipher_one_shift`, `cipher_one'_div`). `cipher_one_sq` gives the
digits of `u²` as `u′ₚ + 2Eₚ` with `Eₚ ≤ 1`, by induction on `n` from
`(u + R)² = u² + R(u + (u + R))`; then `& w` and `& 2w` act digit by
digit (`base_val_meet`, `r = 2ᵏ`, `k ≥ 2`) and the four small digits
are computed. `u₂` is eliminated, and `r⁴ ∣ u′` is `∃ t, u′ = r⁴t`.
`eqn:` in `destruct` needs Stdlib's `eq`; use `nat_add_sub_r_cancel`
and `set` to name a predecessor instead.

**Landed** (2026-10-31): (e4d3e), as `Combinatorics/BaseSquare`
(`digit_trunc`, `digit_trunc_bound`, `base_val_trunc`,
`base_val_split`, `base_digits_exist`, `digit_diag`,
`digit_diag_double`, `digit_diag_cases`, `base_val_sq`,
`nat_meet_digit_one`, `nat_meet_one_lt`) and
`Combinatorics/CipherOnesUnique` (`cipher_digits_forced`,
`all_ones_unique`, `base_val_meet_ones`, `cipher_sys_digits`,
`cipher_sys_shift`, `cipher_one_unique`, `cipher_pow_bound`,
`cipher_one_unique_pow`). No convolution is needed: for 0-1 digits,
`base_val_sq` gives `x²` the digits `Dₚ + 2Eₚ` with `D` the diagonal
(`dᵢ` at `2i`) and `Eₚ ≤ N`, so with `2N + 1 < r` masking by `w` keeps
`D`. The converse holds for every `r = 2ᵏ` with `2(2ⁿ⁺¹ + 1) + 1 < r`
and for `n = 0`, and does not use `u² = u′ + (u² & 2w)`: `u′ = u² & w`,
the shift and `r⁴ ∣ u′` already force the digits. For (e4d3f), the
`Drel` may therefore leave that equation out; `cipher_one_unique_pow`
and `cipher_one_sq_meet`, `cipher_one_shift`, `cipher_one'_div` with
`all_ones_eq` are the two directions. In a `{x : nat & …}` under
`Local Open Scope nat_scope`, `*` and `+` between types need `%type`
on the whole and `%nat` on equations inside, as before.

**Landed** (2026-10-31): (e4d3f), as `Logic/DioCipher` (`cipher_ones`,
`cipher_sys`, `cipher_ones_iff`, `drel_cipher_ones`; variables `u` is
`0`, `u′` is `1`, `q` is `2`, `n` is `3`). The system is written with
no subtraction (`1 + rw = rᴸ + w`) and no successor (`n + 1 < q`, `L =
2·2ⁿ + 1`), since `dio_fun` has neither; a local `dio_fun_meet` adds
`dfun_pow` and `dfun_meet` to it, and `dio_rel_with` takes `drel_feq`
and `drel_lt` over it as atoms. The cipher relation keeps `S n` and
`2ⁿ⁺¹`, which are `nat_pow 2 (S n) = 2 · nat_pow 2 n` by conversion.

**Split again** (2026-10-31): (e4d4) into (e4d4a), elementary
constraints and Theorem 3.1 (section 3, pp. 35:11-35:12); (e4d4b),
ciphers recognised by `Drel` (a vector below `2^q` as `a = a & (2^q −
1)u`, a constant vector as `x·u`, the product through the mask of
`cipher_mask_iff_pow`); (e4d4c), the cipher of `[0; 1; …; n − 1]`;
(e4d4d), Theorem 2.8. The authors' Coq library (MPL-2.0, commit
`11c41e06`, statements only) names these `Code`, `Const`, `Code_mult`
and `CodeNat` in `theories/H10/Matija/cipher.v`. Its `CodeNat` system:
with `z` the cipher of `[1; …; n]`, `y + n·r^(2^(n+1)) = (z·u) &
((r − 1)u′)` and `y + u′ + r² = z + r^(2^(n+1))`, so the product mask
moves each digit of `z` up one place. Quince's ciphers start at place
`1`, so `∀ i < n` reads place `i + 1`; the ciphers for `n = 0` are all
`0`.

**Landed** (2026-10-31): (e4d4a), as `Logic/DioElem` (`dcstr`,
`dc_sem`, `dcs_sem`, `dcs_sem_app`, `dc_ren`, `dcs_sem_ren`, `dc_open`,
`dcs_sem_open`, `il`, `il_even`, `il_odd`, `dshift_l`, `dshift_r`,
`dc_merge`, `dcs_sem_merge`, `dcs_sem_unmerge`, `dcs_sem_ext`,
`dc_bound`, `dcs_bound`, `dcs_sem_bound`) and `Logic/DioElemNormal`
(`drep`, `nat_add_eq_zero`, `nat_mul_eq_zero`, `drep_eq`, `drep_cst`,
`drep_eqv`, `drep_add`, `drep_mul`, `drep_and`, `drep_or`, `drep_ex`,
`df_rep`, `df_elem`, `drel_elem`). Constraints have two sorts of
variable, existential (`φ`) and parameter (`ν`), so the existential
needs only `dc_open`, and the two sides of `∧` and `∨` go to the odd
and even variables, which avoids the inequalities this repository has
no `lia` for. A truncated hypothesis cannot be stripped into a goal
that is not a proposition (`R ν * S ν`): map it through
`Trunc_functor` into the `hexists` of the other side's `spec`.

**Landed** (2026-10-31): (e4d4b), as `Combinatorics/CipherCode`
(`digit_shift_unit_scale`, `sparse_scale_one`, `cipher_const`,
`nat_meet_le_r`, `nat_pred_lt`, `nat_le_four_mul`,
`nat_pow_two_le_cipher`, `cipher_code_iff`, `cipher_add_iff_pow`) and
`Logic/DioCipherCode` (`pred_ex_iff`, `drel_cipher_code` with `a`,
`q`, `u` as variables `0` to `2`, `drel_cipher_mul` with `a`, `b`,
`c`, `u`, `u′`, `q` as `0` to `5`). `u` and `u′` are variables of the
tests, not quantified inside them, so (e4d4d) fixes them once with
`drel_cipher_ones` and places each test with `drel_ren`. The product
test on ciphers is `cipher_mask_iff_pow` itself. `nat_meet_le_r` comes
from `nat_meet_iff` (`b = (a & b) + y`); there is no commutativity
lemma for `nat_meet`. For (e4d4c), the cipher of `[0; 1; …; n − 1]` at
places `1` to `n`: by `cipher_mul_digits`, `(z·u) & (r − 1)u′` is the
cipher of `z` moved up one place, so the library's two equations carry
over with `cipher r vec_one' (S n)` as `u′`.

**Landed** (2026-10-31): (e4d4c), as `Combinatorics/CipherNat`
(`vec_pred`, `vec_up`, `vec_set`, `vec_set_eq`, `vec_set_ne`,
`vec_pred_le`, `nat_lt_pow_two`, `cipher_ext`, `cipher_eq_iff`,
`cipher_bounded`, `cipher_set_succ`, `cipher_mask_up`,
`nat_pow_two_double_lt`, `cipher_nat_digits`, `cipher_nat_iff`) and
`Logic/DioCipherNat` (`cipher_nat_sys_iff`, `drel_cipher_nat` with `y`,
`u`, `u′`, `q`, `n` as variables `0` to `4`, `cipher_ones` included).
The library's second unknown `z` (the cipher of `[1; …; n]`) is `y +
u`, so its second equation is dropped. `vec_pred` is a `match`, not `i
− 1`: `S i − 1` reduces only to `i − 0`, which is stuck for a variable `i`,
since `nat_sub` matches its first argument first. `cipher_bounded` replaces a
vector bounded only on places `1` to `n` by one bounded everywhere, as
`cipher_code_iff` needs; (e4d4d) needs it for every existential
variable. For (e4d4d): `cipher_eq_iff` reads entries off equal
ciphers, `cipher_ext` goes back.

**Split again** (2026-10-31): (e4d4d) into (e4d4d1), the logical
tools; (e4d4d2), each elementary constraint as a test on ciphers; and
(e4d4d3), Theorem 2.8 (p. 35:10: for `Dfun f` and `Drel (λν. T (ν 0)
(λi. ν (1 + i)))`, `Drel (λν. ∀u, u < f ν → T u ν)`). Plan for (e4d4d2),
over `drel_elem`'s list `l` with `K = dcs_bound l`: one cipher `c_x`
per `x < K`, each a code (`drel_cipher_code`); `dc_cst x m` as `c_x =
m·u` with `m < 2^q`; `dc_eq` as `c_x = c_y`; `dc_par x 0` (the bound
variable) as `c_x = y` from `drel_cipher_nat`; `dc_par x (S j)` as `c_x
= ν(j)·u` with `ν(j) < 2^q`; `dc_add` by `cipher_add_iff_pow`;
`dc_mul` by `cipher_mask_iff_pow`. Each is sound entry by entry for
codes (`cipher_eq_iff`, `cipher_bounded`) and complete for `q` above
every entry, constant and parameter. Entry `i < n` sits at place `i +
1`.

**Landed** (2026-10-31): (e4d4d1), as `Combinatorics/ChoiceBelow`
(`below_or`, `choice_below`, moved from `Topology/UrysohnStages`, since
`Logic/` may not import `Topology/`) and `Logic/DioMany` (`drel_ext`,
`drel_all_below` over `DioFun`'s `drel_true`, `drel_for_all`, `vapp`, `vapp_ge`,
`vapp_lt`, `vapp_ext`, `below_or_lt`, `below_or_eq`, `drel_ex_many`,
`hexists_below_iff`). `vapp K c ν` puts `c 0, …, c (K − 1)` ahead of
`ν`, so `drel_ex_many` quantifies a whole function `c` and only its
values below `K` count. A `Drel` relation need not be a proposition:
`hexists (fun c => T ν) → T ν` does not hold, so the case `K = 0` goes
through `drel_ex` and `drel_ren S`, not `strip_truncations`.

**Landed** (2026-10-31): (e4d4d2), as `Logic/DioCipherElem`
(`cipher_const_iff`, `cipher_pred_iff`, `dc_ctest`, `dc_small`,
`dcs_ctest`, `dcs_small`, `dc_ctest_iff`, `dcs_ctest_iff`,
`drel_dc_ctest`, `drel_dcs_ctest`). `dc_ctest c C y u u′ q ν` reads
the cipher of variable `x` as `C x`, the bound variable's as `y`, the
other parameters in `ν` (`dc_par x (S j)` reads `ν j`). The side
conditions `m < 2^q` and `ν j < 2^q` sit inside the test, so
`dcs_ctest_iff` reads: test `↔ dcs_small l q ν × ∀ i ∈ [1, n],
dcs_sem l (λx. b x i) (vcons (vec_pred i) ν)`, given `cipher_ones q n
u u′`, `y` the cipher of `vec_pred`, digits `b x i < 2^q` everywhere,
and `C x` the cipher of `b x` for `x < dcs_bound l`. For (e4d4d3):
soundness needs no bound on `q` beyond `cipher_ones`; completeness
picks `q` above `n + 1`, every entry, constant and parameter, and
reads the digits of a bounded `b` from `cipher_bounded` (entries are
bounded only on places). `drel_dcs_ctest` takes the positions of `C`
(`σ`), `y`, `u`, `u′`, `q` and the parameters (`τ`) in the valuation,
so it fits `drel_ex_many`'s `vapp K C ρ` with `σ = idmap` and
`vapp_lt`.

**Landed** (2026-10-31): (e4d4d3), Theorem 2.8, as
`Logic/DioBoundedAll` (`dc_ctest_ext`, `dcs_ctest_ext`, `dc_max`, `dcs_max`, `dcs_small_max`, `nat_clip`,
`nat_clip_lt`, `nat_clip_eq`, `ba_sys`, `ba_sys_ext`, `ba_sys_iff`,
`bounded_all_iff`, `bounded_all_vapp_iff`, `drel_ba_ones`,
`drel_ba_codes`, `drel_ba_ctest`, `drel_ba_parts`, `drel_ba_sys`,
`drel_bounded_all`). `ba_sys l w c` reads `y`, `u`, `u′`, `q`, `n` at
`c 0` to `c 4`, the order of `drel_cipher_nat`, so that part needs no
renaming, and the cipher of variable `x` at `c (5 + x)`; the whole
relation is `∃ c` over `5 + K` places by `drel_ex_many`, with the
parameters from `5 + K` on. Completeness takes `q = n + M + 2`, with
`M` above every entry (`max_below`, moved with `le_max_below` from
`Complexity/PolyBound` to `Combinatorics/ChoiceBelow`), constant and
parameter (`dcs_max`); `nat_clip` keeps the digits below `2^q` everywhere, as
`dcs_ctest_iff` asks. Soundness reads the digits of each code through
`dec (x < K)`. The `Drel` parts end in `Qed`: with `Defined` the file
took more than 4 GB to compile (pitfall under rocq-mcp).

**Split again** (2026-10-31): (e4e) into (e4e1), the iterates and
the reflexive-transitive closure of a Diophantine relation (section
2.4, Lemma 2.9 and Theorem 2.10, p. 35:10); (e4e2), FRACTRAN and its
one-step, stopped and halting relations as `Drel` (sections 6.2 and 7,
Lemmas 7.1, 7.2, Theorem 7.3); (e4e3), Minsky machines and self-loop
removal (section 6.1, Theorem 6.1); (e4e4), Minsky machines without
self loops as regular FRACTRAN programs (Lemma 6.2, Theorem 6.3);
(e4e5), the DPRM theorem (section 8, Proposition 8.1, Lemma 8.2,
Theorem 8.3). Read in text: pp. 35:17-35:21; p. 35:10 rendered. For
(e4e4): the Gödel encoding needs two disjoint sequences of primes;
`Logic/` may import `Combinatorics/` (`Combinatorics/NatPrime`) but
not `NumberTheory/`, so check what `NatPrime` offers before planning.
For (e4e5): Proposition 8.1 is `dfun_pow` and `dfun_mul` by induction
on `n`, with the primes as constants.

**Landed** (2026-10-31): (e4e1), as `Logic/DioIterate` (`is_digit`,
`is_digit_unique`, `base_val_digit`, `nat_chain`,
`gpaths_of_length_chain`, `is_seq`, `chain_digits_iff`,
`drel_is_digit`, `drel_is_seq`, `drel_iterate`, `drel_rt_closure`),
with `base_val_split` from `Combinatorics/BaseSquare`. `Rⁱ` and `R*` are
`gpaths_of_length R u v i` and `gpaths R u v` from
`Combinatorics/GraphPaths`, under `merely`, since `Drel` holds only
of relations equivalent to propositions. `drel_iterate` and
`drel_rt_closure` take `Drel (fun ν => R (ν 1) (ν 0))`, as the paper
does, and end in `Qed`. For (e4e2): Theorem 7.3 is `drel_ex` over the
final state of `drel_rt_closure` (FRACTRAN's step) and Lemma 7.2;
Lemma 7.1's equivalence has an `∨`, which `drel_or` reads as `hor`, so
its `Drel` goes through `drel_equiv`.

**Landed** (2026-10-31): (e4e2), as `Logic/Fractran` (`fr_step`,
`fr_divides`, `ishprop_fr_step`, `fr_regular`, `fr_step_det`,
`fr_stop`, `fr_stop_nil`, `fr_stop_cons_iff`, `fr_halts`) and
`Logic/DioFractran` (`drel_fr_step`, `drel_fr_stop`,
`drel_fr_halts`). `fr_step` is a fixpoint on the program, a sum of the
paper's two rules; it is a proposition (`ishprop_fr_step`, needs
`Funext`), which lets Lemma 7.1 read `drel_or`'s `hor` back. A regular
program has every denominator positive (`fr_regular`), and is then
deterministic. Programs are `list (nat * nat)`, a pair `(p, q)` for
`p/q`. `gcons` needs its relation given (`@gcons _ (fr_step Q)`) in
examples. For (e4e4): Lemma 6.2's backward simulation uses
`fr_step_det`.

**Landed** (2026-10-31): (e4e3), as `Logic/Minsky` (`mm_instr`,
`mm_at`, `mm_at_cases`, `mm_at_app`, `mm_at_lt`, `mm_out`,
`mm_out_iff`, `mm_exec`, `mm_step`, `mm_halts`, `mm_halts_at`,
`mm_no_self_loops`, `mm_regs`, `vpad`, `mm_recognisable`) and
`Logic/MinskySelfLoop` (`nsl`, `nsl_at`, `nsl_rel`, `nsl_forward`,
`nsl_backward`, `nsl_halts_iff`, `nsl_no_self_loops`, `nsl_regs`,
`mm_remove_self_loops`). Registers are a valuation `nat -> nat`, as
for `Drel`, written with `update` from `Hierarchy/Update`, so a state
is `nat * (nat -> nat)` and moving register `0` in front is `vcons`;
`update_vcons` (needs `Funext`) commutes the two. `mm_at s P i` is a
fixpoint on `P` that compares `s` with `i` by `dec_paths`, so it
computes in examples, and a general start `s` is kept for (e4e4)'s
encoding by induction on the code. With `-noinit`, `destruct ... eqn:`
is unavailable: `mm_at_cases` and `mm_nat_cases` give the lookup or
the number with its path. Both simulations are `gfoldr` over the
run. For (e4e4): Lemma 6.2 needs `mm_no_self_loops 1 P`; the step
`mm_step` is a function of the state (`mm_exec`), so the backward
simulation can use `fr_step_det` against it.

**Split again** (2026-10-31): (e4e4) into (e4e4a), Lemma 6.2 over any
two injective sequences of primes with disjoint values, and (e4e4b),
the concrete sequences and Theorem 6.3. `Logic/` cannot import
`NumberTheory/InfinitePrimes` (`prime_gt`), but every step of its proof
is in `Combinatorics/`: `exists_prime_divisor` (`NatComposite`),
`Factorial`, and `nat_divides_add_r`; only `prime_not_divides_one`
(`NumberTheory/PrimeDivides`) is above, and it is two lines. (Since
2026-11-01 it and `prime_divides_prime` are in
`Combinatorics/PrimeDividesPrime`, fixing S10-9.)

**Landed** (2026-10-31): (e4e4a), as `Logic/MinskyFractran`
(`mf_regs`, `mf_enc`, `mf_instr`, `mf_code`, `fr_regular_mf_code`,
`fr_step_app_l`, `fr_step_app_r`, `fr_stop_app`, `mf_regs_pred`,
`mf_regs_succ`, `mf_instr_stop`, `mf_instr_step`, `mf_code_step`,
`mf_code_stop`, `mf_halts_iff`). The primes are `p q : nat -> Prime`
with hypotheses `hp`, `hq` (injective on values) and `hpq` (disjoint);
`mf_regs q n v` is the product over registers below `n`, a fixpoint
whose step needs `change` rather than `cbn` (which unfolds the
fixpoint into its body). `mf_halts_iff` holds for any start `s` and
state. For (e4e4b): Theorem 6.3 is `mf_halts_iff` at `s = 1` composed
with `nsl_halts_iff` and `mm_remove_self_loops` (`Logic/MinskySelfLoop`),
with `n + 1` registers since `nsl` adds register `0`; the starting code
is `p 1 · q 0^0 · q 1^{x_1} ⋯`, so `mf_regs` of `vcons 0 v` over `S n`
needs a lemma relating it to the paper's `p₁q₁^x₁⋯qₙ^xₙ`.

**Landed** (2026-10-31): (e4e4b), as `Logic/MinskyFractranHalt`
(`mf_p`, `mf_q`, `mf_p_inj`, `mf_q_inj`, `mf_p_q`, `mf_regs_vcons`,
`mm_fractran`). `NumberTheory/InfinitePrimes` moved to
`Combinatorics/InfinitePrimes`: `prime_gt` now refutes `p | 1` by
`leq_divides` and `gt_one_isprime`, without `PrimeDivides`; it gained
`prime_seq` (`prime_gt` iterated from `0`: 2, 3, 7, then 71),
`prime_seq_lt` and `prime_seq_inj`. `mf_p i` and `mf_q j` are its
terms `2i` and `2j + 1`; disjointness is `nat_split_double`
(`Combinatorics/NatDouble`). The theorem's start is
`mf_p 1 * mf_regs (fun j => mf_q (S j)) n v`; `mf_q 1` is 71, so
examples past `mf_q 0` do not compute in reasonable time. For (e4e5):
the start is a product of constant primes and powers, as
Proposition 8.1 needs.

**Landed** (2026-10-31): (e4e5), as `Logic/DioMinsky`
(`dfun_mf_regs`, Proposition 8.1, for any primes `q`;
`drel_mf_halts`, Lemma 8.2; `mm_bound`, `mm_regs_bound`,
`mm_regs_leq`, `vpad_lt`, `vpad_geq`, `mf_regs_vpad`;
`drel_mm_recognisable` and `dprm`, Theorem 8.3, the latter as
`IsDiophantine` on `Fin n` through `drel_isdiophantine`).
`mm_recognisable` does not bound the registers a machine names, so
`mm_fractran` is applied with `n + mm_bound P` registers and the
factors past `n`, `q^0`, are dropped. Read rendered: pp. 35:20-35:21.
For (e4f): its input is `mm_recognisable` (`Logic/Minsky`), and
`dprm` turns a machine into an equation.

**Split again** (2026-10-31): (e4f) into (e4f1), Minsky machines in
pieces (determinism, a program inside a larger one, halting of the
larger one from a label of the piece); (e4f2), gadgets (jump, clear,
move, copy); (e4f3), Definition 10.3 and the compiled constants, zero,
successor and projections; (e4f4), composition; (e4f5), primitive
recursion; (e4f6), minimisation; (e4f7), Theorems 10.4 and 10.5 and
the graph of a µ-recursive function as `Drel`. Read rendered: p.
35:26; text: pp. 35:24-35:25. The paper gives only the invariant
(Definition 10.3) and says the details follow Forster and
Larchey-Wendling, CPP 2019, which was not read: the gadgets and the
loops are to be written fresh. `mu_rec` recurses on the last argument
(`mu_last`), not the first as in the paper. Completeness in
Definition 10.3 has `∃x`; with `mu_rel` a type family, state it as
`hexists`, since `mm_halts` is truncated. For (e4f7): Theorem 10.5's
output is only halting, so a machine for the graph `f v = x` is the
compiled `µ y. |f v - x|`, which diverges unless the distance is `0`.

**Landed** (2026-10-31): (e4f1), as `Logic/MinskySubcode`
(`mm_step_det`, `mm_halts_forward`, `mm_sub`, `mm_sub_refl`,
`mm_sub_app_r`, `mm_sub_app_l`, `mm_sub_trans`, `mm_sub_at`,
`mm_sub_out`, `mm_sub_step`, `mm_sub_steps`, `mm_sub_halts`). Runs are
`gpaths (mm_step s P)`, which is not an inductive type: induct with
`gpaths_ind`, whose end point is fixed. For (e4f2): a gadget's run is a
`gpaths` of its own code, lifted into the whole machine by
`mm_sub_steps`; completeness of a sequence of pieces is
`mm_sub_halts` on the first piece, then `mm_halts_forward` along its
run to the next.

**Landed** (2026-10-31): (e4f2), as `Logic/MinskyGadgets`
(`mm_jump`, `mm_clear`, `mm_move`, `mm_move2`, `mm_copy`, each placed
at a label `i` with its `_run` from `(i, ρ)` to `k + i`, `k` the
gadget's length, ending in an `update` of `ρ`; `mm_halts_back`,
`mm_sub_run_halts`). Every gadget needs a register `z` holding `0` to
jump through; `mm_copy` also needs a spare `t` holding `0`, and
returns it to `0`. The local tactic `mm_upd` proves a path of
valuations built from updates register by register, dropping cases
that make two distinct registers equal. For (e4f3): a compiled
algorithm writes its output `o` as `ρ{o ← x}`, so clear `o` first
(`mm_clear_run`), then add into it (`mm_move_run`, `mm_copy_run`);
`mm_sub_run_halts` turns the whole machine's halting from `i` into
its halting after each gadget. Labels are written `k + i`, which
computes to `S (... i)`; `mm_sub_app_l` gives `i + length L`, so
transport along `nat_add_comm`, as `mm_copy_run` does.

**Landed** (2026-10-31): (e4f3), as `Logic/MuCompile` (`mu_compiled`,
Definition 10.3, with arguments `Fin k -> nat` at registers
`fin_to_nat q + p`, result register `r` since `o` is a notation, and
completeness as `hexists`; `mm_read` and `mm_read_run`;
`mu_compiled_cst`, `mu_compiled_zero`, `mu_compiled_succ`,
`mu_compiled_prj`, under Theorem 10.4's constraints `r < m`,
`~ ((p <= r) * (r < k + p))` and `k + p <= m`; `mu_arg_apart` gives an
argument register apart from `r` and below `m`). The base programs
use `m` as the spare and `S m` as the zero register; `MinskyGadgets`
gained `mm_app_run` (runs of `P` then `Q` as a run of `P ++ Q`, ends
written `length P + i`) and `mm_incs`. For (e4f4): compile each `g q`
with its result in the spare `m + fin_to_nat q` and spares from
`m + k`, then `f` with arguments from `m`, then clear `m` to
`m + k - 1`; the code for all `q` is built by recursion on `k`
through `fin_snoc`, and each piece's run joins the next by
`mm_app_run`. Completeness: the goal is `hexists`, so strip the
truncation of each piece's completeness, run that piece by its
soundness, and pass halting to the next piece with
`mm_sub_run_halts`, then `mm_sub_halts`.

**Landed** (2026-10-31): (e4f4), as `Logic/MuCompileComp`
(`mu_compiles f C`, Theorem 10.4's form: `C i p r m` compiles `f`
under its constraints, for every label and register choice;
`mm_clears i a k z`, clearing `a` to `k + a - 1` from the top, with
`mm_clears_run`; `mu_args_code`, recursing on `k` with the last
argument after the others, `mu_args_last`, `mu_args_run`,
`mu_args_halts`; `mu_comp_code`, `mu_compiled_comp`). Intermediate
states are given by what they agree with (`σ u = ρ u` below `m` and
from `k + m` on) and what they hold, not as iterated `update`s; the
final valuation is checked by `path_forall` and `leq_dichotomy` on
`m` and `k + m`. In a `%type` sigma body, write a label sum as
`(... + i)%nat`. `strip_truncations` strips every truncated
hypothesis, the halting one too: use `refine (Trunc_rec _ h)` on the
one to strip. `apply update_other` fails to unify the family;
`refine (update_other _ σ a u x _)`. For (e4f5) and (e4f6): a loop
needs a jump back through a zero register (`mm_jump`), and its run is
an induction on the counter, as in `mm_clear_run`.

**Landed** (2026-10-31): (e4f5), as `Logic/MinskyLoop` (`mm_loop L D z
B`: `DEC D` to the end at `length B + (2 + L)`, the body from `S L`,
`mm_jump z L`; `mm_loop_exit`, `mm_loop_dec`, `mm_loop_iter`) and
`Logic/MuCompileRec` (`mu_rec_state b σ j d y`, the value, round and
rounds left at `b`, `1 + b`, `2 + b` as updates of `σ`, the state
after the copies; `mu_rec_g`, `mu_rec_round`, `mu_rec_round_halts`,
`mu_rec_code`, `mu_compiled_rec`; the Example compiles `mu_add`). The
base arguments are copied by `mu_args_code` with projections
(`mu_rec_prj`), reusing `mu_args_run`. Soundness inducts on the round
`j` with `j + d = n`, consuming the derivation of `mu_rec_rel` from its
last step, so no functionality is needed; completeness inducts on `d`.
The local tactic `mu_cases` splits a value built from updates and
refutes `x + b = y + b` for numerals `x <> y` (`mu_refute`, through
`mu_add_r_inj`); it cannot refute `k + m = k + p`, so compute such
values by `update_other` first. For (e4f6): `mm_loop` tests a counter;
a search loop instead tests `f`'s result, which needs its own loop, but
`mu_rec_state`'s style (a few registers as updates over a fixed state)
and the round lemmas carry over.

**Landed** (2026-10-31): (e4f6), as `Logic/MuCompileMin`
(`mm_run_rest`: after a run `q` from the start of a run of length `N`
to a label outside the code, the rest has length `N'` with
`N' + q.1 = N`; `mu_min_body`, `mu_min_f`, `mu_min_round`,
`mu_min_round_halts`, `mu_min_code`, `mu_compiled_min`). It reuses
`mm_loop` with `f`'s result at `2 + (k + m)` as the counter: `f` runs
once before the loop and again at the end of each round, after the
search value at `k + m` goes up by one; the state is
`mu_rec_state (k + m) σ 0 w y` and the exit is `mu_rec_exit_run`,
whose tactics `mu_cases`, `mu_upd` and `mu_ne` `Logic/MuCompileRec`
now exports. Completeness strips the halting run to a
`gpaths_of_length` and inducts on its length by `nat_ind_strong`; a
round of length `0` would leave the search value unchanged. For
(e4f7): all six constructors now have compilers (`mu_compiled_cst`,
`_zero`, `_succ`, `_prj` in `MuCompile`, `mu_compiled_comp`,
`mu_compiled_rec`, `mu_compiled_min`), so Theorem 10.4 is a recursion
on `mualg` choosing the code family, with `mu_compiles` as its
invariant; the composition case needs the family for every `g q`.

**Landed** (2026-10-31): (e4f7), as `Logic/MuCompiler` (`mu_code`, a
`Fixpoint` on `mualg` whose composition case is
`mu_comp_code (mu_code f) (fun q => mu_code (g q))`; `mu_code_compiles`
by `induction f`, each case one constructor compiler; `mu_machine f :=
mu_code f 1 0 k (S k)`; `mu_recognisable`, Theorem 10.5, with
`vpad_lt` and `vpad_geq` for the two register conditions;
`mu_dom_diophantine` by `dprm`) and `Logic/MuGraph` (`mu_pred`,
`mu_sub`, `mu_dist` with `_rel` lemmas stated as `<->` an equation,
each by induction on the recursion argument after `cbn`; `mu_graph f`,
`mu_graph_halts`, `mu_graph_diophantine`). In `match f` the
constructors with implicit indices need all their arguments as
patterns (`@mu_prj _ q`, `@mu_comp _ _ f g`). For (e5): the graph of
`g : mualg 1` from `mu_graph_diophantine` is over `w : Fin 2 -> nat`,
as `merely (mu_rel g (fun j => w (inl j)) (w mu_last))`; `mu_theta_returns`
states returning with `(fun _ => x)`, so match the two by
`isdiophantine_equiv`.

**Split again** (2026-10-31): (e5) into (e5a), Q's order against a
numeral; (e5b), the refinement of a weak representation `∃k. ψ` to a
capture; (e5c), Fact 34 assembled. Read rendered: p. 30:13; text:
p. 30:12.

**Landed** (2026-10-31): (e5a), as `Logic/RobinsonOrder` (`fle a b`,
`∃d. b = a + d`; `fsubst_fle`, `fshift_fle`, `qd_fle_intro`,
`qd_fle_cong`, `qd_fle_total`, `qd_fle_sum_cases`). After `nd_exE`,
rewrite the goal with `fshift_fle` and `rename_num` first, then name the
new hypothesis by `match goal with |- nd clas (?A :: ?G) _`, so its
form and the context's agree. For (e5b): with `ψ : form pa_sig 3`
over `x`, `y`, `k`, set `φ'(x, y, k) := ψ ∧ ∀y'k'. fle (y' + k') (y + k)
→ ψ(x, y', k') → y' = y` and `φ := ∃k. φ'`. Given `R x y`: a numeral
witness `k` with `Q ⊢ ψ(x̄, ȳ, k̄)` comes from `sigma1_sound_positive`
and `Δ₁` (or `sigma1_complete_stable`); the bounded part is
`qd_fle_sum_cases` at `N := y + k` after `qd_num_plus`, and in each case
`i = y` is `qd_refl`, while `i <> y` refutes `ψ(x̄, ī, j̄)` by `Δ₁`,
since `Q ⊢ ψ(x̄, ī, j̄)` would give `R x i` and so `i = y`. For
`φ(x̄, y') → y' = ȳ`, split by `qd_fle_total` at `y + k` and
`qd_fle_cong` with `qd_num_plus`; one case uses `φ'(x̄, ȳ, k̄)`, the
other the hypothesis `φ'(x̄, y', k')`. Target `CTQ`
(`RobinsonIncompleteness`), which needs no `Σ₁`.

**Landed** (2026-10-31): (e5b), as `Logic/RobinsonRosser` (`rosser_tail
ψ a b c`, the bounded universal at terms `a`, `b`, `c`; `rosser_body`,
`rosser`; `qd_rosser_tail_inst`, `qd_rosser_tail_num`,
`qd_rosser_capture`; `rosser_captures`, for any `R : nat -> nat -> Type`
deterministic with `R x y <-> tprv robinson (fsubst (fex ψ) (sub2 (num
x) (num y)))`, `ψ : form pa_sig 3` positive and `Δ₁`). The tail is
stated at arbitrary terms so that `fsubst_rosser_tail` commutes it with
substitution, and closed facts move into an open context by `qd_closed`
with `fclose_sub3_num` and `fclose_sub2_num`. The finitely many
refutations of `ψ(x̄, ī, j̄)` are chosen at once by
`merely_forall_leq`, from `hor_bounded_search`. Import
`RobinsonModel` for `teval_num` and `RobinsonMerge` for
`subst_tsh2_inst` and `subst_rename_inst`. For (e5c): `rosser_captures`
gives `CTQ`'s condition for `pf_returns f`, once the graph's weak
representation is brought to the form `fsubst (fex ψ) (sub2 x̄ ȳ)`
with `ψ` positive and `Δ₁`.

**Landed** (2026-10-31): (e5c), as `Logic/RobinsonFact34` (`fmerges`,
`positive_prefix`, `tprv_qequiv`, `ctq_of_epf_mu`, and
`robinson_essentially_incomplete_mu` and
`robinson_essentially_undecidable_mu` with `epf_of_epf_mu`). The graph
`mu_graph_diophantine g` at `v x y := fun i => match i with inl _ => x
| inr _ => y end` is `pf_returns (mu_theta g) x y` by
`mu_theta_returns`, with no `isdiophantine_equiv`, and `nums (v x y)`
is `sub2 (num x) (num y)` pointwise.

**Split again** (2026-10-31): (f) into (f1) ordinal arithmetic on
notations; (f2) `PA_ω`, its formulas and derivations; (f3) inversion
and the reduction lemma; (f4) cut elimination and the consistency of
`PA_ω`; (f5) excluded middle and the embedding of `nd`; (f6) PA and
its consistency. Bryce and Goré's sections (numbers from the PDF's
contents, v1): 2.1 Hilbert calculus for PA, 2.2 ordinals (p. 7), 2.3
and 2.4 `PA_ω` and its derivations, 2.5 excluded middle with a bound,
2.6 PA into `PA_ω`, 3.1 inversion, 3.2 Gödel's method, 3.3 cut
elimination, 3.4 consistency of `PA_ω`, 3.5 PA and `PA_ω`, appendix A
the FOL axioms. Planned departures, each recorded where it lands:
their derivations carry exact heights (`ord_succ (ord_max α₁ α₂)`,
with `ord_up` to raise one) and binary disjunctions for side formulas;
here a sequent is a list, the main formula stays in it (Tait style, so
contraction and exchange are not rules), and a height `α` only bounds
its premises' heights from above. Their cut elimination lowers the
degree at height `2^α` (`cut_elim_aux`); here `ω^α`, through a
reduction lemma at height `α + β`, so (f1) needs ordinal addition and
`ω^a` but not `2^a`. The quantifier rules range over numerals; a
closed term enters through (f5)'s interchange of terms of equal value
(their `LEM_term`). PA is Quince's `nd` with Q's axioms and the
induction schema, not their Hilbert calculus.

**Landed** (2026-10-31): (f1), as `Logic/CantorArith`
(`cnf_trichotomy`, `cnf_le`, `cnf_add` with `cnf_add_cons_lt`,
`cnf_add_cons_eq`, `cnf_add_cons_gt` for its three cases,
`cnf_omega_pow`, `cnf_succ`, `cnf_max`, `cnf_nf_add`, `cnf_lt_add_r`,
`cnf_le_add_r`, `cnf_lt_succ`, `cnf_omega_pow_add_lt`). The order is
total on all terms, so none of the monotonicity lemmas asks for normal
forms; only the `cnf_nf_*` lemmas do. Not proved: left monotonicity
of addition and associativity, which (f3) and (f4) may need.

**Landed** (2026-10-31): (f2), as `Logic/ArithNnf` (`nform` with
`nlit b s t`, `nand`, `nor`, `nall`, `nex`; `nneg`, `nneg_nneg`,
`nrank`, `nrank_nneg`, `nsubst`, `nsubst_nneg`, `ninst A k` with
`ninst_nneg`, `nrank_ninst`; `nlit_true`, decidable, and
`nlit_true_negb`) and `Logic/PAOmega` (`seq_incl`, `pw ρ α Γ` with
`pw_lit`, `pw_and`, `pw_orl`, `pw_orr`, `pw_all` taking heights
`β : nat → cnf`, `pw_ex`, `pw_cut` on `nrank C < ρ`; `pw_weaken`,
`pw_weaken_cons`, `pw_raise`, `pw_cut_bound`). A closed constant term
under `subst` is not convertible to itself (its `Fin 0` argument
function is rebuilt), so an `Example` about `ninst` should keep
constants out, or leave the term to unification with `refine`, as
`pw_ex_ne_zero` does. For (f3): inversion of `nand`, `nall` and false
literals is by induction on `pw`, the main formula found by
`InList`; the reduction lemma needs `nneg` of a cut formula's
instances, which `ninst_nneg` gives.

**Landed** (2026-10-31): (f3), as `Logic/PAOmegaInversion`
(`seq_within`, `seq_within_cons`, `seq_within_head`, `nfalse`;
`pw_inv_and_gen` with `pw_inv_andl`, `pw_inv_andr`; `pw_inv_all_gen`
with `pw_inv_all`; `pw_inv_false_gen` with `pw_inv_false`) and
`Logic/PAOmegaReduce` (`npos`, `npos_or_neg`, `cnf_lt_self_add`,
`pw_reduce_pos` at `α + β`, `pw_reduce` at any height bounding `α + β`
and `β + α`). No decidable equality on `nform` was needed: the general
inversions take `Δ` with every formula either the inverted one or in
`Γ` (`seq_within`), and constructors are told apart by transporting
`is_nand`, `is_nall` or `npos`, and split by `nform_left`,
`nform_right`, `nform_body` with a default. A `match` on an `nform 0`
whose return type needs closed terms goes through the index with a
path (`nfalse_at A : n = 0 -> Type`). For (f4): the cut case gets
heights `ω^β` and `ω^γ` from the induction and needs `ω^β + ω^γ` and
`ω^γ + ω^β` below `ω^α`, which `cnf_omega_pow_add_lt` gives for both,
so `pw_reduce` applies with `δ := ω^α`.

**Landed** (2026-10-31): (f4), as `Logic/PAOmegaCutElim`
(`pw_elim_step`, `cnf_tower`, `pw_elim`, `pw_cutfree_empty`,
`pw_consistent`, `pw_no_false_seq`, `pw_zero_ne_one`,
`pw_no_contradiction`). The step needed no case split on the cut's
rank: `nrank C < S ρ` gives `nrank C <= ρ` (`leq_pred'`), so every cut
goes through `pw_reduce`. A cut-free derivation of `nil` is refuted by
`destruct` after generalizing the sequent to one with no members, since
`destruct` on `pw 0 α nil` forgets the index. `[]` is not a notation
here; write `nil`. For (f5): `⊢ ¬A, A` by induction on `nrank A` (or on
`A`), with heights from the rank as `cnf_fin`; `nd` under a closed
numeral substitution goes in by induction on the `nd` derivation, the
cut bound from the ranks of the cut formulas used.

**Split** (2026-10-31): (f5) into (f5a), excluded middle with closed
terms of equal value interchanged (Bryce and Goré, section 2.5,
Theorem 9), and (f5b), the embedding of `nd` (section 2.6).

**Landed** (2026-10-31): (f5a), as `Logic/PAOmegaLem` (`nsubst_ext`,
`nsubst_var`, `nsubst_nsubst`, `subst_lift_inst`, `tval_subst_ext`,
`nlit_true_or`, `tval_lift_inst`, `lem_ht`, `pw_lem_gen`, `pw_lem`,
`pw_lem_term`), in a section under `Funext`, which `subst_ext` and
`keval_subst` need. `pw_lem_gen` inducts on `A : nform n` over two
closing substitutions `σ`, `τ` of equal values, the bound `r` on the
rank destructed in each connective case; the quantifier case composes
`ninst` with the substitution (`nsubst_nsubst`). A rule's `InList`
argument written as `inr (inl idpath)` needs the sequent's shape
given, as `pw_lit (Γ := _ :: _ :: _)`, or unification fails. For
(f5b): an `nd` derivation of `φ` from `Γ` at `n` free variables, under
each closing numeral substitution, as a `pw` derivation of `¬Γ, φ`
after translating `form pa_sig` into `nform` by pushing negation
inward; `∀`-elimination at a closed term `t` goes through
`pw_lem_term` at `num (tval t)`.

**Split** (2026-10-31): (f5b) into (f5b1), the translation and the
derived rules, and (f5b2), the induction on `nd` (section 2.6, pp.
20-21: Theorem 11 and Definition 19).

**Landed** (2026-10-31): (f5b1), as `Logic/PAOmegaRules` (`ntr`,
`ntr_fsubst`, `tval_num`, `nfalse_neq`, `fin_ht`, `fin_ht_le`,
`fin_ht_lt`, `lem_ht_fin`, `pw_up`, `seq_incl_absorb`, `pw_ax`,
`pw_or_elim`, `pw_mp`, `pw_all_elim`, `pw_ex_term`, `pw_ex_elim`,
`pw_peirce`). `ntr` sends `⊥` to `0 ≠ 0` and `φ → ψ` to
`nor (nneg (ntr φ)) (ntr ψ)`. Every rule takes a sequent `Δ` that
holds its conclusion and premises on `Δ` plus one formula, so (f5b2)
can state the embedding as: for every closing `σ` and every `Δ`
holding `ntr φ[σ]` and the negations `nneg (ntr ψ[σ])` of the
hypotheses, `pw ρ (fin_ht h) Δ`, with `ρ`, `h` chosen before `σ`
(a `{ρ & {h & ...}}` by induction on `nd`); the heights stay finite.
A rule's argument whose type `pw_and`'s unifier must unfold shows
`nneg` as a raw `fix`, after which `rewrite nneg_nneg` finds nothing:
give `pw_and` its two formulas explicitly, and move along
`nneg_nneg` with `transport`. For (f5b2): `∀`-elimination rewrites
`ntr (finst φ t)[σ]` to `nsubst A (inst_sub (subst t σ))` with
`A = nsubst (ntr φ) (lift_sub 1 σ)` by `ntr_fsubst`, `nsubst_nsubst`
and `nsubst_ext`; the hypotheses of `ctx_shift Γ` under `σ` extended
by `num k` are those of `Γ` under `σ` (`subst_lift_inst`);
`∧`-elimination is `pw_inv_andl` then `seq_incl_absorb`; `⊥`-elimination
is `pw_inv_false` with `nfalse_neq`.

**Landed** (2026-10-31): (f5b2), as `Logic/PAOmegaEmbed` (`hyps_in`,
`hyps_tl`, `hyps_cons`, `ntr_shift_inst`, `ntr_finst`, `hyps_shift`,
`pw_embed`, `pw_embed_closed`, `nd_consistent_pw`). The induction
hypothesis's sequent must be given its shape, `F σ (_ :: _) (inl
idpath) ...`, and `hyps_cons` its `Δ` (and `φ` where the head is a
transported path), or unification fails. For (f6): PA's axioms enter as
hypotheses through `pw_embed_closed`, `⊢ ntr φ, ¬ntr Γ`; each axiom
derived in `PA_ω` is cut against its negation, the induction schema by
a chain of cuts over the numerals at height below `ω·2`, which
`fin_ht` does not reach: it needs a limit height such as `cnf_omega`
plus finite.

**Split** (2026-10-31): (f6) into (f6a), Q's axioms in `PA_ω` and the
consistency of any theory whose axioms are derivable there, and (f6b),
the induction schema and PA (Bryce and Goré, section 3.5, pp. 33-38).

**Landed** (2026-10-31): (f6a), as `Logic/PAOmegaQ` (`nalls`,
`pw_nalls`, `pw_q_axiom`, `pw_cut_max`, `pw_discharge`,
`pw_theory_consistent`, `robinson_consistent_pw`). `ntr` of a closed
`fall (fall φ)` is `nalls 2 (ntr φ)` by conversion, and `pw_nalls`
closes it from every `nsubst (ntr φ) σ`; `cbn -[fin_ht]` then shows the
instance's literals, while a plain `cbn` unfolds `fin_ht` into
`cnf_cons` and the helper rules stop unifying. Give `pw_lit_hd` its
truth after unification (`refine (pw_lit_hd _ _ _ _); exact p`): as an
argument, `nlit_true` with unknown terms does not unify. For (f6b): a
`peano` theory, `robinson` or the universal closure (`nalls`) of an
induction instance over `form pa_sig (S n)`, and `pw_theory_consistent`
applied to it. Here the ω-rule ranges over numerals, so the inductive
iterate needs no chain of cuts (their Definition 23's cut with
`LEM_term`): `⊢ A(m), ¬A(0), ∃x.(A(x) ∧ ¬A(Sx))` by induction on `m`,
cut-free at a finite height linear in `m` (`pw_ex` at the witness `m`,
`pw_and` over the induction hypothesis and `pw_ax`), then the ω-rule at
`cnf_omega`. The negated step formula is `nneg` of `nor (nneg A) A'`,
whose left conjunct is `nneg (nneg A)`: move along `nneg_nneg`.
`pw_nalls` is stated at `fin_ht` heights; the parameters' ω-rules over
a derivation at height `ω + k` need a version at any `cnf`.

**Landed** (2026-10-31): (f6b), as `Logic/PAOmegaPA` (`ind_ht`,
`pw_ind_iterate`, `pw_induction`, `nalls_ht`, `pw_nalls_cnf`,
`succ_sub`, `pa_ind`, `peano`, `pw_pa_ind`, `pw_peano_axiom`,
`peano_consistent_pw`), as planned above: no cut, the iterate at
height `ind_ht (nrank A) m`, the instance at `ind_top` (`ω + 4`). The
translated instance under `σ` is brought to `pw_induction`'s form by
`rewrite <- ntr_fsubst` and a `change` to the computed `sfsubst`, then
`nsubst_ext` pointwise (`subst_lift_inst`, `subst_tzero`). In
`pw_ax` and `pw_lit`, give `InList` proofs after unification
(`refine (pw_ax X _ _); [exact ...|exact ...]`), not as arguments.

**Checked against.** Kirst and Peters, CSL 2023, pp. 30:4–30:12, text,
pp. 30:11 and 30:12 rendered; O'Connor, arXiv cs/0505034v2, LaTeX source; Castéran
et al., *Hydras & Co.* (2024), pp. 73–89, text, p. 89 rendered; Bryce
and Goré, arXiv 2603.00487v1, LaTeX source (sections listed above)
and the PDF's table of contents, p. 2 (text), pp. 24, 28 and 30
rendered;
Swan and Uemura, arXiv 1905.03014, abstract; the statements typechecked
at `05b6a89`.

## Incompleteness and ordinal analysis (a2)

Continues "Incompleteness and ordinal analysis": Markov's principle and stable
enumerable predicates.

Ready now; one short session. FKW give only one direction of Fact 7.

**Statements.** FKW p. 6 (rendered).

- F0. Definition 5, p. 6: `p` is enumerable if there is
  `f : ℕ → O(X)` with `∀x. p x ↔ ∃n. f n = ⌜x⌝`; `X` is discrete if its
  equality is decidable. These are Quince's `enumerator` and
  `DecidablePaths`.
- F1. `MP := ∀f : ℕ → 𝔹. ¬¬(∃n. f n = tt) → ∃n. f n = tt`.
- F2. Fact 7: `MP` holds iff all enumerable predicates on discrete types
  are stable. The left-to-right direction is cited as "Fact 2.18 in
  [16]" (Forster, Kirst and Smolka, CPP 2019), not stored; only the
  converse is proved.

**Route.**

1. Left to right: given `¬¬P x` and an enumerator `e`, test each `e n`
   against `x` with decidable equality (`enum_test`); `¬¬P x` gives
   `¬¬∃n. enum_test e x n = true`, `MP` removes the double negation, and
   the enumerator returns `P x`. Written here; FKW cite [16].
2. Right to left, following FKW: the predicate `λ_ : 1. ∃n. f n = tt` on
   `Unit` is enumerated by `unit_enum f`.

**Lemmas in build order.**

```coq
Definition MarkovPrinciple : Type
  := forall f : nat -> Bool, ~ ~ hexists (fun n => f n = true) -> hexists (fun n => f n = true).

Definition enum_test {X : Type} `{DecidablePaths X} (e : nat -> option X) (x : X) (n : nat) : Bool
  := match e n with
     | Some y => if dec_paths y x then true else false
     | None => false
     end.

Example enum_test_hit : enum_test (fun n : nat => Some n) 3 3 = true := idpath.
Example enum_test_miss : enum_test (fun n : nat => Some n) 3 2 = false := idpath.

Lemma enum_test_spec {X : Type} `{DecidablePaths X} (e : nat -> option X) (x : X) (n : nat)
  : enum_test e x n = true <-> e n = Some x.

Theorem enumerable_stable_of_mp (mp : MarkovPrinciple)
  {X : Type} `{DecidablePaths X} (P : X -> Type) (e : nat -> option X) (he : enumerator P e)
  (x : X) : ~ ~ P x -> P x.

Definition unit_enum (f : nat -> Bool) (n : nat) : option Unit
  := if f n then Some tt else None.

Theorem mp_of_enumerable_stable
  (h : forall (X : Type) `{DecidablePaths X} (P : X -> Type) (e : nat -> option X),
         enumerator P e -> forall x, ~ ~ P x -> P x)
  : MarkovPrinciple.

Theorem markov_iff_enumerable_stable
  : MarkovPrinciple
    <-> (forall (X : Type) `{DecidablePaths X} (P : X -> Type) (e : nat -> option X),
          enumerator P e -> forall x, ~ ~ P x -> P x).
```

**Already in Quince.** `Logic/SyntheticComputability`: `enumerator`
(`P x <-> hexists (fun n => e n = Some x)`). `HoTT.Basics.Decidable`:
`Stable` (`~~P -> P`), `DecidablePaths`. No Markov's principle is defined
anywhere in Quince at `f34319d0`.

**Obstacles.** `MarkovPrinciple` is PascalCase, as Quince's other
propositions about logic are (`StableClas`, `TValid`); naming.md asks
snake_case for definitions, so a session decides. `dec_paths` computes in
the `Example`s only with `Spaces.Nat.Core` imported.

**Split.** None.

**Checked against.** FKW, p. 6 (rendered pages). FKW is Forster, Kirst and
Wehr, arXiv 2006.04399v2, whose printed pages equal the PDF's; Kirst and
Peters' page 30:N and Kirst and Hermes' page 23:N are PDF page N. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Incompleteness and ordinal analysis (c3b)

Continues "Incompleteness and ordinal analysis": total `CTQ` and weak
representability.

Ready now. (c3) is present (`RobinsonIncompleteness`, `RobinsonChurch`),
and (e4a) gives the constructive soundness the route needs.

**Statements.** Kirst and Peters, pp. 30:10-30:11 (rendered).

- F1. Fact 26 (Total CTQ, cf. [20]), p. 30:10: for all `f : ℕ → ℕ` there
  is a `Σ₁`-formula `φ(x, y)` with `∀x. Q ⊢ ∀y′. φ(x̄, y′) ↔ y′ ≡ f x`.
  No proof is given; it is the special case of Axiom 24 (CTQ), p. 30:10,
  for a total function.
- F2. Theorem 28 (1), p. 30:11, with Definition 27, p. 30:11: every
  enumerable predicate on `ℕ` is weakly `Σ₁`-representable,
  `P n ↔ Q ⊢ φ(n̄)`. The proof recasts the enumerator as `e` with
  `P x ↔ ∃n. e n = x + 1`, captures `e` by `φ`, and sets
  `ψ(x) := ∃k. φ(k, S x)`.

**Route.**

1. F1: apply `CTQ_sigma1` to `pf_of_fun f`, a partial function returning
   `f x` at every stage; its graph is `f`'s.
2. F2, the formula: `enum_code e n := S x` when `e n = Some x`, else `0`;
   capture `enum_code e` by `φ` (F1); `ψ := ctq_repr φ`.
3. Forward: from `e n = Some x`, `Q ⊢ φ(n̄, S x̄)` by
   `tprv_capture_inst`, and `Q ⊢ ∃k. φ(k, S x̄)` by `tprv_exI`.
4. Backward. The paper's chain ends with `∃n. Q ⊢ φ(n̄, S x̄) ⇔
   Q ⊢ ∃k. φ(k, S x̄)` (p. 30:11); right to left needs a step it does not
   state. Here it is constructive, by the Friedman translation with
   `A := hexists (fun n => enum_code e n = S x)`: `robinson_sound_friedman`
   gives `ψ(x̄)` in `nat_fmodel A`, that is, for each `k`, either a
   witness or a refutation. For each `k`, either `enum_code e k = S x`,
   which is `A`, or `Q` refutes `φ(k̄, S x̄)` by capture and `qd_num_neq`,
   and Friedman soundness of that refutation gives `A`. No `Δ₁` reasoning
   and no Markov's principle are used.
5. `Σ₁` of `ψ`: push `fsubst` through `fexs` and use `delta1_fsubst`.

**Lemmas in build order.**

1. Total functions as partial ones, and F1.

```coq
Definition pf_of_fun (f : nat -> nat) : pfun nat nat := fun x _ => Some (f x).

Example pf_of_fun_double : pf_of_fun (fun x => x + x) 3 0 = Some 6 := idpath.

Lemma pf_of_fun_det (f : nat -> nat) : pf_deterministic (pf_of_fun f).

Lemma pf_of_fun_returns (f : nat -> nat) (x : nat) : pf_returns (pf_of_fun f) x (f x).
Proof. exact (tr (0; idpath)). Qed.

Theorem ctq_total `{Funext} (ct : CTQ_sigma1) (f : nat -> nat)
  : hexists (fun φ : form pa_sig 2 =>
      (sigma1 φ * forall x, tprv robinson (ctq_capture φ x (f x)))%type).
```

2. The enumerator as a function.

```coq
Definition enum_code (e : nat -> option nat) (n : nat) : nat
  := match e n with Some x => S x | None => 0 end.

Example enum_code_some : enum_code (fun n => Some (n + 1)) 2 = 4 := idpath.
Example enum_code_none : enum_code (fun _ => None) 5 = 0 := idpath.

Lemma enum_code_iff (e : nat -> option nat) (n x : nat)
  : enum_code e n = S x <-> e n = Some x.
```

3. The representing formula. The two `Example`s check that `sub2` sends
   `φ`'s input variable to `k` and its output to `S x`.

```coq
Definition ctq_repr (φ : form pa_sig 2) : form pa_sig 1
  := fex (fsubst φ (sub2 v0 (tsucc v1))).

Example ctq_repr_out
  : subst (sub2 (n := 2) v0 (tsucc v1) (inr tt)) (sub2 (n := 0) (num 3) (num 5)) = num 4
  := idpath.
Example ctq_repr_in
  : subst (sub2 (n := 2) v0 (tsucc v1) (inl (inr tt))) (sub2 (n := 0) (num 3) (num 5)) = num 5
  := idpath.

Lemma ctq_repr_inst (φ : form pa_sig 2) (n x : nat)
  : fsubst (fsubst φ (sub2 (n := 2) v0 (tsucc v1))) (sub2 (n := 0) (num x) (num n))
    = fsubst φ (sub2 (num n) (num (S x))).
```

4. The two directions and `Σ₁`.

```coq
Lemma ctq_repr_complete `{Funext} (φ : form pa_sig 2) (g : nat -> nat)
  (hφ : forall n, tprv robinson (ctq_capture φ n (g n))) (n x : nat) (e : g n = S x)
  : tprv robinson (finst (ctq_repr φ) (num x)).

Lemma ctq_repr_sound `{Funext} (φ : form pa_sig 2) (g : nat -> nat)
  (hφ : forall n, tprv robinson (ctq_capture φ n (g n))) (x : nat)
  (p : tprv robinson (finst (ctq_repr φ) (num x)))
  : hexists (fun n => g n = S x).

Lemma sigma1_ctq_repr `{Funext} (φ : form pa_sig 2) (h : sigma1 φ) : sigma1 (ctq_repr φ).
```

5. F2, and the same without `Σ₁` from plain `CTQ`.

```coq
Theorem ctq_weak_repr `{Funext} (ct : CTQ_sigma1) (P : nat -> Type) (e : nat -> option nat)
  (he : enumerator P e)
  : hexists (fun ψ : form pa_sig 1 =>
      (sigma1 ψ * forall x, P x <-> tprv robinson (finst ψ (num x)))%type).

Theorem ctq_weak_repr_plain `{Funext} (ct : CTQ) (P : nat -> Type) (e : nat -> option nat)
  (he : enumerator P e)
  : hexists (fun ψ : form pa_sig 1 => forall x, P x <-> tprv robinson (finst ψ (num x))).
```

**Already in Quince.** `Logic/SyntheticComputability`: `pfun`,
`pf_deterministic`, `pf_returns`, `enumerator`. `Logic/RobinsonIncompleteness`:
`CTQ`, `ctq_capture`, `tprv_capture_inst`. `Logic/RobinsonChurch`:
`CTQ_sigma1`, `sigma1`, `delta1`, `fexs`. `Logic/RobinsonBounded`:
`delta1_fsubst`. `Logic/SigmaCompleteness`: `tprv_exI`.
`Logic/RobinsonFriedman`: `robinson_sound_friedman`.
`Logic/RobinsonLeibniz`: `qd_num_neq`. `Logic/Robinson`: `robinson`,
`tprv`, `sub2`, `num`.

**Obstacles.**

- `sub2` and `subst` need their scope given, `(n := 0)` or `(n := 2)`,
  even in an `Example`; a first attempt failed with "Cannot infer the
  implicit parameter n".
- An `Example` comparing `finst (ctq_repr φ) (num 2)` with a hand-written
  normal form fails by `reflexivity`: the lifted substitution under `fex`
  leaves `rename` and `inst_sub` terms that do not reduce to `num`. Test
  on `subst` of single variables, as above.
- `delta1` is a truncated disjunction (`hor`), not data, so the `Σ₁`
  lemma moves the truncation, not a decision.

**Split.** None; one session.

**Checked against.** Kirst and Peters, CSL 2023, pp. 10–11, 30 (rendered
pages). FKW is Forster, Kirst and Wehr, arXiv 2006.04399v2, whose printed
pages equal the PDF's; Kirst and Peters' page 30:N and Kirst and Hermes'
page 23:N are PDF page N. The Quince declarations named were found by `git
grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Incompleteness and ordinal analysis (e4a3)

Continues "Incompleteness and ordinal analysis": independence results for `Q′` and
`Q`.

Ready now, with `Q′` defined here. (e4a2), absent, also needs `Q′`; the
two sessions should share one definition.

**Statements.** Kirst and Hermes, ITP 2021.

- F1. p. 23:7: `Q′` is the four axioms `⊕`-base `∀x. O ⊕ x ≡ x`,
  `⊕`-recursion `∀xy. (Sx) ⊕ y ≡ S(x ⊕ y)`, `⊗`-base `∀x. O ⊗ x ≡ O`,
  `⊗`-recursion `∀xy. (Sx) ⊗ y ≡ y ⊕ x ⊗ y`.
- F2. Remark at the end of section 4, p. 23:9 (rendered): "For any
  `n : ℕ`, the quotient `ℤ/nℤ` is a model of `Q′`. So in particular `Q′`
  admits the trivial model and can hence be completed with
  `∀xy. x ≡ y`, separating it from both Q and PA since they only admit
  infinite models and are essentially incomplete. A well-known model
  separating Q and PA is obtained by extending ℕ to ℕ^∞ with a maximal
  number ∞."
- The row cites the journal version, p. 12, for "`Q′` incomplete under
  `LEM`" and for "`∀x. Sx ≠ x` independent of Q". Neither the journal page
  nor that sentence was available: the ITP text names no sentence for
  the ℕ^∞ model.

**Route.**

1. `Q′` as Quince's equality axioms plus the four, a sub-theory of
  `robinson` (`qprime_robinson`).
2. Soundness through `ggn` for any structure satisfying the translated
   axioms (`tprv_sound_ggn`), generalising `robinson_sound_ggn`.
3. F1 for `Q′`: `∀x∀y. x ≡ y` is not derivable, since `nat_model`
   refutes it (per-axiom facts from `tsat_ggn_q_axiom`); its negation is
   not derivable, since the one-point model satisfies everything. Both
   models decide their atoms, so no `LEM` is used: this is stronger than
   the row's "under `LEM`".
4. F2 for Q: `∀x. Sx ≠ x` is not refuted, since `nat_model` satisfies it
   (`robinson_sound_ggn`), and not derived, since `ninf_model` satisfies
   every axiom of Q and has `S∞ = ∞`. The axioms at `∞`: `S∞ = ∞`;
   `∞ + y = x + ∞ = ∞`; `0 · y = 0`, including `0 · ∞`; `∞ · 0 = 0`;
   otherwise a product with `∞` is `∞`. Successor is injective, never
   `0`, and `∞ = S∞` satisfies the case axiom. Each axiom was checked by
   hand; the `Example`s below compute the cases at `∞` for
   `mult_succ` and `mult_zero`.

**Lemmas in build order.**

1. `Q′` and soundness.

```coq
Inductive qp_ax :=
  | qp_refl | qp_sym | qp_trans | qp_succ_cong | qp_plus_cong | qp_mult_cong
  | qp_plus_zero | qp_plus_succ | qp_mult_zero | qp_mult_succ.

Definition qp_embed (a : qp_ax) : q_ax := (* each to the q_ax of the same name *).

Definition qprime : theory := fun φ => hexists (fun a => q_axiom (qp_embed a) = φ).

Lemma qprime_robinson (φ : form pa_sig 0) : qprime φ -> robinson φ.
Proof. apply Trunc_functor. intros [a p]. exact (qp_embed a; p). Qed.

Lemma tprv_sound_ggn `{Funext} {D : Type} (M : TarskiStructure pa_sig D) (T : theory)
  (hT : forall ψ, T ψ -> forall ρ, tsat M (Build_HProp Empty) (ggn ψ) ρ)
  (φ : form pa_sig 0) (p : tprv T φ) (ρ : Fin 0 -> D)
  : merely (tsat M (Build_HProp Empty) (ggn φ) ρ).
```

2. F1.

```coq
Definition all_eq : form pa_sig 0 := fall (fall (feq v1 v0)).

Definition triv_model : TarskiStructure pa_sig Unit
  := Build_TarskiStructure pa_sig Unit (fun _ _ => tt) (fun _ _ => Build_HProp Unit).

Example triv_model_all_eq (ρ : Fin 0 -> Unit)
  : tsat triv_model (Build_HProp Empty) all_eq ρ := fun _ _ => tt.

Lemma triv_model_qprime `{Funext} (ψ : form pa_sig 0) (h : qprime ψ) (ρ : Fin 0 -> Unit)
  : tsat triv_model (Build_HProp Empty) (ggn ψ) ρ.
Theorem qprime_not_all_eq `{Funext} : tprv qprime all_eq -> Empty.
Theorem qprime_not_neg_all_eq `{Funext} : tprv qprime (fneg all_eq) -> Empty.
Theorem qprime_independent_all_eq `{Funext} : fs_independent fneg (tprv qprime) all_eq.
Proof. exact (qprime_not_all_eq, qprime_not_neg_all_eq). Qed.
```

3. ℕ with a maximal element.

```coq
Definition ninf : Type := nat + Unit.
Definition ninf_inf : ninf := inr tt.
Definition ninf_succ (x : ninf) : ninf
  := match x with inl n => inl (S n) | inr u => inr u end.
Definition ninf_plus (x y : ninf) : ninf
  := match x, y with inl a, inl b => inl (a + b) | _, _ => ninf_inf end.
Definition ninf_mult (x y : ninf) : ninf
  := match x, y with
     | inl 0, _ => inl 0
     | _, inl 0 => inl 0
     | inl a, inl b => inl (a * b)
     | _, _ => ninf_inf
     end.

Example ninf_succ_fix : ninf_succ ninf_inf = ninf_inf := idpath.
Example ninf_mult_zero_inf : ninf_mult (inl 0) ninf_inf = inl 0 := idpath.
Example ninf_mult_inf_zero : ninf_mult ninf_inf (inl 0) = inl 0 := idpath.
Example ninf_mult_succ_inf
  : (ninf_mult (ninf_succ (inl 2)) ninf_inf, ninf_plus ninf_inf (ninf_mult (inl 2) ninf_inf))
    = (ninf_inf, ninf_inf) := idpath.
Example ninf_mult_succ_at_inf
  : (ninf_mult (ninf_succ ninf_inf) (inl 0), ninf_plus (inl 0) (ninf_mult ninf_inf (inl 0)))
    = (inl 0, inl 0) := idpath.
Example ninf_mult_finite : ninf_mult (inl 3) (inl 4) = inl 12 := idpath.
```

   `ninf_model` interprets the symbols as `nat_model` does, argument order
   included, with these operations.

```coq
Example ninf_model_succ_inf (ρ : Fin 0 -> ninf)
  : tsat ninf_model (Build_HProp Empty) (fex (feq (tsucc v0) v0)) ρ
  := tr (ninf_inf; idpath).

Lemma tsat_ggn_q_axiom_ninf `{Funext} (a : q_ax) (ρ : Fin 0 -> ninf)
  : tsat ninf_model (Build_HProp Empty) (ggn (q_axiom a)) ρ.
```

4. F2.

```coq
Definition succ_neq_self : form pa_sig 0 := fall (fneg (feq (tsucc v0) v0)).
Theorem robinson_not_succ_neq_self `{Funext} : tprv robinson succ_neq_self -> Empty.
Theorem robinson_not_neg_succ_neq_self `{Funext} : tprv robinson (fneg succ_neq_self) -> Empty.
Theorem robinson_independent_succ_neq_self `{Funext}
  : fs_independent fneg (tprv robinson) succ_neq_self.
Proof. exact (robinson_not_succ_neq_self, robinson_not_neg_succ_neq_self). Qed.
```

**Already in Quince.** `Logic/Robinson`: `q_ax` (13 axioms, recursion in
the first argument, `mult_succ` as `(S x) · y = y + x · y`, as Kirst and
Hermes write it), `q_axiom`, `robinson`, `tprv`, `theory`.
`Logic/RobinsonModel`: `nat_model`, `tsat_ggn_q_axiom`,
`robinson_sound_ggn`. `Logic/FormalSystem`: `fs_independent`.
`Logic/TarskiModel`: `TarskiStructure`, `tsat`. No `Q′` is defined
(`Logic/Diophantine`'s header, lines 18-20, says Fact 25 for `Q′` is not
stated).

**Obstacles.**

- `Q′` here keeps Quince's equality axioms, because Quince's `≡` is a
  predicate fixed by axioms. Kirst and Hermes list four axioms (p. 23:7);
  whether their `≡` carries axioms or is read as equality was not
  checked. F1 and F2 hold either way, since both models satisfy the
  equality axioms.
- `Build_HProp (x = y)` on `option nat` found no `IsHProp` instance; `ninf`
  is `nat + Unit`, whose paths are propositions by instance search.
- `ggn` doubles negations on atoms, so per-axiom proofs go through
  `tsat` of the translated axiom, as `tsat_ggn_q_axiom` does.

**Split.**

- (e4a3x1) Lemmas 1-2: `Q′`, generic `ggn` soundness, `∀x∀y. x ≡ y`.
  Kirst and Hermes pp. 23:7, 23:9.
- (e4a3x2) Lemmas 3-4: ℕ^∞ and `∀x. Sx ≠ x`. Kirst and Hermes p. 23:9;
  the journal p. 12 unchecked.

**Checked against.** Kirst and Hermes, ITP 2021, pp. 7, 23 (page text), pp.
9, 23 (rendered pages). Not read: Kirst and Hermes, J. Autom. Reason. 2023,
(cited by the row). FKW is Forster, Kirst and Wehr, arXiv 2006.04399v2,
whose printed pages equal the PDF's; Kirst and Peters' page 30:N and Kirst
and Hermes' page 23:N are PDF page N. The Quince declarations named were
found by `git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`,
with their proofs `Admitted` unless a proof is shown, in a scratch file
outside the repository.

## Incompleteness and ordinal analysis (e4d3a2)

Continues the **Landed** paragraphs of (e4d3a) and (e4d3b).

**Statements.** Larchey-Wendling and Forster, arXiv 2003.04604v5,
Appendix C, p. 35:39, paragraph beginning "We first remark". The source
gives no definitions and no proofs here. It says that "& commutes with
the digit by digit OR operator", and that "OR and + coincide whenever
the binary digits of the added numbers do not overlap".

- F1. The digit-wise OR `a | b` on ℕ. The source names it but does not
  define it. This hint defines it as `a | b := a + b − (a & b)`, which
  is a departure: the source's OR is digit by digit.
- F1′. `(a | b) + (a & b) = a + b`. With the parity equations of L4,
  it shows that the definition acts digit by digit.
- F2. `(x | y) & m = (x & m) | (y & m)`. The source says only
  "commutes"; reading it as distributivity is this hint's interpretation.
  The source uses it to move a mask across a sum written as an OR.
- F3. If `x & y = 0` then `x | y = x + y`.

The base-`r` identity that follows on pp. 35:39-35:40 is already
`base_val_meet` (row (e4d3b)) and is not part of this row.

**Route.**

1. Define `nat_join` by subtraction. `nat_meet_le_l` gives
   `a & b ≤ a`, so the subtraction never truncates, and F1′,
   `(a | b) + (a & b) = a + b` (L5), follows.
2. Prove the four parity equations (L4) from those of `nat_meet` and
   `nat_double_add_*`. For example `(2a + 1) | (2b + 1) = 2(a + b) + 2 −
   (2(a & b) + 1)`, which is `2(a | b) + 1` by L2 and `a & b ≤ a`.
3. Prove F2 by `nat_ind_strong` on `x`, with `nat_parity` on `x`, `y`
   and `m` (eight cases), rewriting both sides with the parity equations,
   as `nat_meet_orth_add` does. Treat `x = 0` first with L3 and
   `nat_meet_zero_l`.
4. F3 is immediate from the definition (proved below).

**Lemmas in build order.**

L1. The digit-wise OR, with a test: `1100 | 1010 = 1110`, `101 | 10 = 111`, `7 | 0 = 7`.

```coq
Definition nat_join (a b : nat) : nat := a + b - nat_meet a b.

Example nat_join_example : (nat_join 12 10, nat_join 5 2, nat_join 7 0) = (14, 7, 7)
  := idpath.
```

L2. Doubling commutes with truncated subtraction: `2a − 2c = 2(a − c)`.

```coq
Lemma nat_double_sub (a c : nat) : nat_double a - nat_double c = nat_double (a - c).
```

L3. `0 | b = b`.

```coq
Lemma nat_join_zero_l (b : nat) : nat_join 0 b = b.
Proof. exact (nat_sub_zero_r b). Qed.
```

L4. The parity equations: `2a | 2b = 2(a | b)`, and the result is odd
when either argument is.

```coq
Lemma nat_join_even_even (a b : nat)
  : nat_join (nat_double a) (nat_double b) = nat_double (nat_join a b).
Lemma nat_join_even_odd (a b : nat)
  : nat_join (nat_double a) (S (nat_double b)) = S (nat_double (nat_join a b)).
Lemma nat_join_odd_even (a b : nat)
  : nat_join (S (nat_double a)) (nat_double b) = S (nat_double (nat_join a b)).
Lemma nat_join_odd_odd (a b : nat)
  : nat_join (S (nat_double a)) (S (nat_double b)) = S (nat_double (nat_join a b)).
```

L5 (F1′). `(a | b) + (a & b) = a + b`.

```coq
Lemma nat_join_add_meet (a b : nat) : nat_join a b + nat_meet a b = a + b.
```

L6 (F2). `&` distributes over `|`. Test: `(12 | 10) & 6 = 6 = (12 & 6) | (10 & 6)`.

```coq
Theorem nat_meet_join_distr (x y m : nat)
  : nat_meet (nat_join x y) m = nat_join (nat_meet x m) (nat_meet y m).

Example nat_meet_join_distr_example
  : (nat_meet (nat_join 12 10) 6, nat_join (nat_meet 12 6) (nat_meet 10 6)) = (6, 6)
  := idpath.
```

L7 (F3). OR is `+` on orthogonal numbers.

```coq
Theorem nat_join_orth (x y : nat) (h : nat_meet x y = 0) : nat_join x y = x + y.
Proof. unfold nat_join. rewrite h. exact (nat_sub_zero_r _). Qed.

Example nat_join_orth_example : nat_join 10 5 = 10 + 5 := idpath.
```

Tested beyond the Examples, in exact integer arithmetic in Python:
`a + b − (a & b)` equals the bitwise OR for all `a, b < 256`, F2 holds
for all `x, y, m < 64`, and F3 holds for all `x, y < 256`.

**Already in Quince.** `Combinatorics/BinaryMeet`: `nat_meet`,
`nat_meet_zero_l`, the parity equations `nat_meet_even_even`,
`nat_meet_even_odd`, `nat_meet_odd_even`, `nat_meet_odd_odd`,
`nat_meet_orth_add` (the model for the eight-case induction).
`Combinatorics/BaseDigits`: `nat_meet_le_l`, and `base_val_meet` for the
base-`r` identity. `Combinatorics/CipherCode`: `nat_meet_le_r`.
`Combinatorics/NatDouble`: `nat_double`, `nat_parity`,
`nat_double_add_ee`, `nat_double_add_eo`, `nat_double_add_oe`,
`nat_double_add_oo`, `nat_double_inj`. `nat_ind_strong` and
`nat_sub_zero_r` are Coq-HoTT's. Quince has no OR and no lemma
`nat_double_sub` (checked by `git grep` at `f34319d0`). No row elsewhere
in the map states OR. Nothing downstream needs this row: (e4d3b)
landed without OR.

**Obstacles.** None classical; everything is computation on ℕ. With
`-noinit`, `destruct ... eqn:` is unavailable (`pitfalls.md`, Other
tactics: truncations, destruct and induction); use `nat_parity` as
`BinaryMeet` does. The file belongs in `Combinatorics/`, beside
`BinaryMeet`.

**Split.** None: one file, one session.

**Checked against.** Larchey-Wendling and Forster, "Hilbert's tenth problem
in Coq", pp. 35, 39–40 (rendered pages). Larchey-Wendling and Forster's page
35:N is PDF page N; Bryce and Goré's printed pages equal the PDF's. The
Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Incompleteness and ordinal analysis (e4d3c2)

Continues the **Landed** paragraph of (e4d3c).

**Statements.** Larchey-Wendling and Forster, arXiv 2003.04604v5,
Appendix C.

- Context, p. 35:38: Matiyasevich's base is `r := 2^(2q)`, with
  `q ≥ 1` and digits `D_q := {0, …, 2^q − 1}`. The source then says
  that any power of 2 greater than `2^(2q+1)` would work as well (p.
  35:38, exponent read on the rendered page). Equations (C.1), (C.2)
  and the test (C.3), `au & (r − 1)u′ = bc & (r − 1)u′`, are on p.
  35:39.
- F1. The product test of (e4d3c), `au & (r − 1)u′ = bc & (r − 1)u′ ↔
  ∀ i ∈ [1, n], aᵢ = bᵢcᵢ`, for `r = 2^k` with `2q + 1 ≤ k` and all
  components below `2^q`. The proof gives `k ≥ 2q + 1`, which is
  sharper by one power of 2 than the source's bound, strictly greater
  than `2^(2q+1)`. It also allows `q = 0`.
- F2. p. 35:40: when `bᵢ = cⱼ = bⱼ = cᵢ = 2^q − 1`, `bᵢcⱼ + bⱼcᵢ =
  2^(2q+1) − 2^(q+2) + 2`. With truncated subtraction this needs
  `q ≥ 1`. For `q = 0` the left side is `0` and the right side is `2`.
- F3. p. 35:40: this is `≥ r + 2` for `r = 2^(2q)` "as soon as q > 1".
  The difference is `2^q(2^q − 4)`, so equality holds at `q = 2`.
- F4. So the hypothesis `hbc` of `cipher_mask_iff` fails at `k = 2q` for
  `q ≥ 2`. Only the hypothesis fails; the test may still hold (see the
  test below).

**Route.**

1. L1: `xy + zw ≤ 2(2^q − 1)² < 2^(2q+1)` for digits below `2^q`. Bound
   each product by `(2^q − 1)²`, as `digit_cross_lt` does, and use
   `2^(q+2) > 2`. L2: `x + y < 2^(q+1) ≤ 2^(2q+1)`.
2. F1 is `cipher_mask_iff` at `k`, with L1 and L2 raised by
   `nat_pow_le_exp`. This proof is closed below.
3. F2 by expanding `(2^q − 1)²` with `nat_pow_two_succ`. Write
   `2^q = s + 1` first so that the subtraction is exact; `nat_norm`
   closes the polynomial identity.
4. F3 from F2: `2^(2q+1) − 2^(q+2) − 2^(2q) = 2^q(2^q − 4) ≥ 0` for
   `q ≥ 2`. F4 instantiates F3 at `i = j = 0`.

**Lemmas in build order.**

L1. Two products of digits below `2^q` sum to less than `2^(2q+1)`, for every `q`.

```coq
Lemma digit_cross_lt_sharp (q x y z w : nat) (hx : x < nat_pow 2 q)
  (hy : y < nat_pow 2 q) (hz : z < nat_pow 2 q) (hw : w < nat_pow 2 q)
  : x * y + z * w < nat_pow 2 (2 * q + 1).
```

L2. Two digits below `2^q` sum to less than `2^(2q+1)`.

```coq
Lemma digit_sum_lt_sharp (q x y : nat) (hx : x < nat_pow 2 q) (hy : y < nat_pow 2 q)
  : x + y < nat_pow 2 (2 * q + 1).
```

L3 (F1). The product test in any base `2^k` with `2q + 1 ≤ k`. The
proof is closed.

```coq
Theorem cipher_mask_iff_exp (q k n : nat) (hk : 2 * q + 1 <= k) (a b c : nat -> nat)
  (ha : forall i, a i < nat_pow 2 q) (hb : forall i, b i < nat_pow 2 q)
  (hc : forall i, c i < nat_pow 2 q)
  : nat_meet (cipher (nat_pow 2 k) a n * cipher (nat_pow 2 k) vec_one n)
      ((nat_pow 2 k - 1) * cipher (nat_pow 2 k) vec_one' (S n))
    = nat_meet (cipher (nat_pow 2 k) b n * cipher (nat_pow 2 k) c n)
        ((nat_pow 2 k - 1) * cipher (nat_pow 2 k) vec_one' (S n))
    <-> (forall i, 0 < i -> i <= n -> a i = b i * c i).
Proof.
  refine (cipher_mask_iff k n a b c _ _).
  - intros i j. exact (leq_trans (digit_sum_lt_sharp q _ _ (ha i) (ha j))
                         (nat_pow_le_exp 2 _ _ ltac:(exact _) hk)).
  - intros i j. exact (leq_trans (digit_cross_lt_sharp q _ _ _ _ (hb i) (hc j) (hb j) (hc i))
                         (nat_pow_le_exp 2 _ _ ltac:(exact _) hk)).
Qed.
```

L4 (F2). The cross digit at four maximal digits, for `q ≥ 1`.

```coq
Lemma digit_cross_max (q : nat) (hq : 0 < q)
  : (nat_pow 2 q - 1) * (nat_pow 2 q - 1) + (nat_pow 2 q - 1) * (nat_pow 2 q - 1)
    = nat_pow 2 (2 * q + 1) - nat_pow 2 (q + 2) + 2.
```

L5 (F3). With `r = 2^(2q)` the digit overflows for `q ≥ 2`.

```coq
Lemma digit_cross_overflow (q : nat) (hq : 2 <= q)
  : nat_pow 2 (2 * q) + 2
    <= (nat_pow 2 q - 1) * (nat_pow 2 q - 1) + (nat_pow 2 q - 1) * (nat_pow 2 q - 1).
```

L6 (F4). The hypothesis of `cipher_mask_iff` fails at `k = 2q`.

```coq
Lemma cipher_mask_cross_fails (q : nat) (hq : 2 <= q)
  : (forall i j : nat, (fun _ => nat_pow 2 q - 1) i * (fun _ => nat_pow 2 q - 1) j
       + (fun _ => nat_pow 2 q - 1) j * (fun _ => nat_pow 2 q - 1) i < nat_pow 2 (2 * q))
    -> Empty.
```

Tests. `q = 2`: `3·3 + 3·3 = 18 = 32 − 16 + 2 = 16 + 2`. `q = 1`:
`1·1 + 1·1 = 2 < 4`, so no overflow. `q = 3`: `98 = 128 − 32 + 2`.

```coq
Example digit_cross_q2
  : ((nat_pow 2 2 - 1) * (nat_pow 2 2 - 1) + (nat_pow 2 2 - 1) * (nat_pow 2 2 - 1),
     nat_pow 2 5 - nat_pow 2 4 + 2, nat_pow 2 4 + 2) = (18, 18, 18)
  := idpath.
Example digit_cross_q1
  : ((nat_pow 2 1 - 1) * (nat_pow 2 1 - 1) + (nat_pow 2 1 - 1) * (nat_pow 2 1 - 1), nat_pow 2 2)
    = (2, 4)
  := idpath.
Example digit_cross_q3
  : ((nat_pow 2 3 - 1) * (nat_pow 2 3 - 1) + (nat_pow 2 3 - 1) * (nat_pow 2 3 - 1),
     nat_pow 2 7 - nat_pow 2 5 + 2) = (98, 98)
  := idpath.
```

The test (C.3) itself was checked by exhaustive search in exact integer
arithmetic (Python, ciphers built as on p. 35:38, `u′` with `n + 1`
places). At Matiyasevich's `r = 2^(2q)` it agreed with `aᵢ = bᵢcᵢ` in
every case for `q = 2` with `n = 2` and `n = 3`, and for `q = 3` with
`n = 2`. It also agreed at `r = 2^(2q+1)`. At `r = 2^(2q−1)`, `q = 2`,
`n = 2`, it failed in 25 of 4096 cases. So the overflow breaks
`cipher_mask_iff`'s hypothesis, not, in these cases, the test. This is
consistent with the source's remark that it believes the masked test
still holds at `2^(2q)`. Proving that is not part of this row.

**Already in Quince.** `Combinatorics/CipherMask`: `cipher_mask_iff` (any
`r = 2^k`, with hypotheses `a i + a j < 2^k` and `b i * c j + b j * c i
< 2^k` for all `i`, `j`), `cipher_mask_iff_pow` (`r = 2^(4q)`, `0 < q`),
`digit_cross_lt` (the bound below `2^(4q)`, needing `0 < q`),
`vec_one`, `vec_one'`. `Combinatorics/SparseCipher`: `cipher`.
`Combinatorics/NatPow`: `nat_pow_le_exp`, `nat_pow_two_pos`,
`nat_pow_two_lt`. `Combinatorics/NatDouble`: `nat_pow_two_succ`.
`Combinatorics/NatNormalize`: the tactic `nat_norm`. The row needs only
L1, L2, L4 and L5. L3 and L6 are short corollaries.

**Obstacles.** None classical. Truncated subtraction: state F2 only for
`q ≥ 1`, and rewrite `2^q = s + 1` before `nat_norm`. Under
`Local Open Scope nat_scope`, `*` between types is multiplication
(`pitfalls.md`, Notations); L6 needs no product of types.

**Split.** None: one file in `Combinatorics/`, beside `CipherMask`,
one session.

**Faults in the source.** None found. Two notes. First, the bound on p.
35:38, a power of 2 greater than `2^(2q+1)`, is not sharp, since
`2^(2q+1)` itself works (L1, L3). Second, the identity and the inequality on p. 35:40 are correct;
both were checked by hand, by the Examples, and in Python for
`q = 1, …, 6`.

**Checked against.** Larchey-Wendling and Forster, "Hilbert's tenth problem
in Coq", pp. 35, 38–40 (rendered pages). Larchey-Wendling and Forster's page
35:N is PDF page N; Bryce and Goré's printed pages equal the PDF's. The
Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Incompleteness and ordinal analysis (e4e6)

Continues the **Landed** paragraphs of (e4e5) and (e4f7).

**Blocked as worded.** The row's chain begins `Halt ⪯ PCP ⪯ MM`. Halt is
halting of single-tape Turing machines. Quince has no Turing machines,
no PCP and no binary stack machines, and no row of the map provides
them (`git grep` over `docs/concept-map` at `f34319d0`: section 18
mentions Turing machines only in two absent rows, (b3) and Cook-Levin,
each of which needs a Turing machine model that no row defines). The
source does not prove these two links. It cites Forster, Heiter and
Smolka [FHS18] for Halt to PCP and Forster and Larchey-Wendling [FL19]
for PCP to MM (p. 35:2, p. 35:16), and neither work is stored. The rest
of the row can be built now with a different seed problem, in the way
Kirst and Peters seed their undecidability results in Quince:
self-halting of µ-recursive codes, undecidable under `EPF_mu`. That is a
departure, and the split below records it.

**Statements.** Larchey-Wendling and Forster, arXiv 2003.04604v5:

- Figure 1, p. 35:3: the problems. MM asks whether `(1, P)` terminates
  from `(1, v⃗)`. FRACTRAN asks whether a regular program terminates.
  DIO_FORM is the satisfaction of a Diophantine-logic formula at a
  valuation. DIO_ELEM is the simultaneous satisfiability of a list of
  elementary constraints. DIO_SINGLE is the solvability of one equation
  with parameters. H10 is one equation over `Dsingle(Fₙ, F₀)`, unknowns
  but no parameters, solvable in ℕ.
- Section 6.1, p. 35:17: `MM(n, P, v⃗) := (1, P) //_M (1, v⃗) ↓`, and
  `MM₀(n, P, v⃗) := (1, P) //_M (1, v⃗) ⇝ (0, 0⃗)`, which the source
  states "is more specific than the problem MM", both "proved undecidable
  in our library" (no proof in the paper).
- F1. Theorem 7.4, p. 35:20: `Halt ⪯ PCP ⪯ MM ⪯ FRACTRAN ⪯ DIO_FORM ⪯
  DIO_ELEM ⪯ DIO_SINGLE ⪯ H10`, so H10 is undecidable. The proof combines
  Theorems 6.3 and 7.3 and Corollary 4.4. Quince form: `MM ⪯ H10`
  (`mm_h10`), through FRACTRAN, DIO_FORM and DIO_SINGLE. The form departs
  from the source: DIO_ELEM is skipped, because `DioSingle` goes from
  formulas to one equation directly.
- F2. Corollary 6.4, p. 35:19: `Halt ⪯ FRACTRAN`. Quince form:
  `mu_self_halt ⪯ MM` and `⪯ FRACTRAN`, unconditionally. Here
  `mu_self_halt x` is Quince's `self_halt mu_Theta x`: code `x` halts on
  input `x`. The departure is the seed problem: µ-recursive
  self-halting in place of Turing-machine halting. The link `µ-rec ⪯ MM`
  is the source's Corollary 10.6, p. 35:26 (Theorem 10.5 there; text),
  which is Quince's `mu_recognisable`.
- F3. H10 undecidable, in Quince's synthetic form: under the hypothesis
  `EPF_mu`, no `d : h10_inst → Bool` decides `h10`.
- F4. MM₀ undecidable, in the same form. The source gives no proof.
  The route below is this hint's: the compiled machine of (e4f7)
  followed by clearing code.

**Route.**

1. Problems as types over data (L1). An MM instance is a program and a
   list of register values, read by `list_val`. A FRACTRAN instance is a
   program and a start. A DIO_FORM instance is `dform * (nat → nat)`.
   A DIO_SINGLE instance is `dsingle * (nat → nat)`. An H10 instance is
   `{m & dpoly m * dpoly m}`, solvable when `merely` some `w : Fin m →
   nat` solves it. `IsDiophantine` at `n = 0` has `dpoly (m + 0)`, which
   is not convertible to `dpoly m`, hence a new `h10`.
2. The links, each a `{r & reduction P Q r}` (L3):
   - MM to FRACTRAN: `mm_fractran` at `mm_bound P` registers, as
     `drel_mm_recognisable` does with `mm_regs_bound`.
   - FRACTRAN to DIO_FORM: the formula `(drel_fr_halts Q (dfun_var 0)).1`
     at `fun _ => s`.
   - DIO_FORM to DIO_SINGLE: `df_single_spec` (closed below).
   - DIO_SINGLE to H10: parameters replaced by their values (`up_close`,
     L2, closed below).

   Compose them with `reduction` for F1.
3. F2: send `x` to `mu_machine g` at input `[x]`, where `g` is `f` when
   `muenum 1 x = inl f` and `mu_loop` otherwise.
   - `mu_recognisable` at `k = 1` gives `hexists y. mu_rel g (fun _ => x)
     y ↔ mm_halts 1 (mu_machine g) (1, vpad 1 (fun _ => x))`.
   - `mu_theta_returns` turns `mu_rel` into `pf_returns (mu_theta g)`,
     and `mu_loop_returns` handles the `inr` case, where `mu_Theta x`
     returns nothing and `mu_loop` never returns.
   - `vpad 1 (fun _ => x)` and `list_val [x]` agree pointwise; move
     between them with `path_forall` (`Funext`).
   - Compose with MM to FRACTRAN for the FRACTRAN half.
4. F3: compose F2 with F1. A decider `d` of `h10` gives the decider
   `fun x => d (r x)` of `self_halt mu_Theta` (`decider_reduction`).
   `self_halt_not_decidable` under `epf_of_epf_mu h` refutes it.
5. F4: send `x` to `mu_machine g ++ C` at input `[x]`. `C` clears
   register `0` (the argument) and register `1` (the result) through the
   spare zero register `2`, then jumps to `0`: `mm_clear` twice, then
   `mm_jump 2 0`.
   - Forward: `mu_code_compiles` (`mu_compiled` at `i = 1`, `p = 0`,
     `r = 1`, `m = 2`) runs the machine to `(length P + 1, update ρ 1 y)`
     with the spares still `0`. Join the runs with `mm_app_run`,
     `mm_clear_run` and `mm_jump_run`. The final valuation is
     `fun _ => 0` by `path_forall`.
   - Backward: a run to `(0, 0⃗)` halts the whole program, since label
     `0` is outside a program started at `1`. `mm_sub_halts` then halts
     the compiled piece, and `mu_compiled`'s second half gives the
     value.

**Lemmas in build order.**

L1. The problems of Figure 1, as Quince types, with tests.

```coq
Definition list_val (l : list nat) (i : nat) : nat
  := match nth l i with Some x => x | None => 0 end.

Example list_val_example : (list_val (3 :: 5 :: nil) 1, list_val (3 :: 5 :: nil) 7) = (5, 0)
  := idpath.

Definition mm_inst : Type := list mm_instr * list nat.
Definition mm_problem (I : mm_inst) : Type := mm_halts 1 (fst I) (1, list_val (snd I)).

Definition fr_inst : Type := list (nat * nat) * nat.
Definition fr_problem (I : fr_inst) : Type := fr_halts (fst I) (snd I).

Definition dioform_inst : Type := dform * (nat -> nat).
Definition dioform_problem (I : dioform_inst) : Type := df_sem (fst I) (snd I).

Definition diosingle_problem (I : dsingle * (nat -> nat)) : Type := ds_sem (fst I) (snd I).

Definition h10_inst : Type := {m : nat & (dpoly m * dpoly m)%type}.
Definition h10 (E : h10_inst) : Type
  := merely {w : Fin E.1 -> nat & dp_eval (fst E.2) w = dp_eval (snd E.2) w}.

Example h10_double
  : h10 (1; (dp_mul (dp_var (inr tt : Fin 1)) (dp_cst 2), dp_cst 6))
  := tr ((fun _ => 3); idpath).
```

L2. Parameters replaced by their values (proof closed).

```coq
Fixpoint up_close {m : nat} (p : upoly m) (ν : nat -> nat) : dpoly m
  := match p with
     | up_cst k => dp_cst k
     | up_unk i => dp_var i
     | up_par j => dp_cst (ν j)
     | up_add p q => dp_add (up_close p ν) (up_close q ν)
     | up_mul p q => dp_mul (up_close p ν) (up_close q ν)
     end.

Lemma dp_eval_up_close {m : nat} (p : upoly m) (ν : nat -> nat) (w : Fin m -> nat)
  : dp_eval (up_close p ν) w = up_eval p w ν.
Proof.
  induction p as [k | i | j | p IHp q IHq | p IHp q IHq]; cbn;
    [reflexivity | reflexivity | reflexivity | exact (ap011 nat_add IHp IHq)
    | exact (ap011 nat_mul IHp IHq)].
Qed.
```

L3. The four links. The third is closed.

```coq
Lemma mm_fractran_red `{Funext} : {r : mm_inst -> fr_inst & reduction mm_problem fr_problem r}.
Lemma fractran_dioform_red `{Funext}
  : {r : fr_inst -> dioform_inst & reduction fr_problem dioform_problem r}.
Lemma dioform_diosingle_red
  : {r : dioform_inst -> dsingle * (nat -> nat) & reduction dioform_problem diosingle_problem r}.
Proof.
  exists (fun I => (df_single (fst I), snd I)). intro I. exact (df_single_spec (fst I) (snd I)).
Defined.
Lemma diosingle_h10_red : {r : dsingle * (nat -> nat) -> h10_inst & reduction diosingle_problem h10 r}.
```

L4 (F1). Theorem 7.4 from MM on.

```coq
Theorem mm_h10 `{Funext} : {r : mm_inst -> h10_inst & reduction mm_problem h10 r}.
```

L5 (F2). Corollary 6.4 with µ-recursive self-halting as the seed.

```coq
Definition mu_self_halt (x : nat) : HProp := self_halt mu_Theta x.

Theorem self_halt_mm `{Funext} : {r : nat -> mm_inst & reduction mu_self_halt mm_problem r}.
Theorem self_halt_fractran `{Funext} : {r : nat -> fr_inst & reduction mu_self_halt fr_problem r}.
```

L6 (F3). H10 undecidable under `EPF_mu`.

```coq
Theorem h10_undecidable `{Funext} (h : EPF_mu) (d : h10_inst -> Bool) (hd : decider h10 d)
  : Empty.
```

L7 (F4). MM₀: a run from `(1, v⃗)` to `(0, 0⃗)`.

```coq
Definition mm0_problem (I : mm_inst) : Type
  := merely (gpaths (mm_step 1 (fst I)) (1, list_val (snd I)) (0, fun _ => 0)).

Theorem self_halt_mm0 `{Funext} : {r : nat -> mm_inst & reduction mu_self_halt mm0_problem r}.

Theorem mm0_undecidable `{Funext} (h : EPF_mu) (d : mm_inst -> Bool) (hd : decider mm0_problem d)
  : Empty.
```

**Already in Quince.**

- `Logic/Minsky`: `mm_instr`, `mm_step`, `mm_halts`, `mm_out`,
  `mm_recognisable`, `vpad`.
- `Logic/MinskyFractranHalt`: `mm_fractran` (Theorem 6.3, needing
  `mm_regs n 1 P`).
- `Logic/DioMinsky`: `mm_bound`, `mm_regs_bound`,
  `drel_mm_recognisable` (the model for the bound).
- `Logic/Fractran`: `fr_halts`. `Logic/DioFractran`: `drel_fr_halts`.
- `Logic/DioFun`: `dfun_var`.
- `Logic/DioLogic`: `dform`, `df_sem`, `Drel`.
- `Logic/DioSingle`: `upoly`, `up_eval`, `dsingle`, `ds_sem`,
  `df_single`, `df_single_spec`, `drel_single`.
- `Logic/Diophantine`: `dpoly`, `dp_eval`, `IsDiophantine`.
- `Logic/DioElemNormal`: `df_elem` (DIO_FORM to DIO_ELEM, for the
  source's chain). `Logic/DioElem`: `dcs_sem`.
- `Logic/SyntheticComputability`: `reduction`, `decider`,
  `decider_reduction`.
- `Logic/Undecidability`: `self_halt`, `self_halt_not_decidable`, `EPF`.
- `Logic/MuRecursiveEnum`: `muenum`, `mu_Theta`, `mu_loop`,
  `mu_loop_returns`, `epf_of_epf_mu`.
- `Logic/MuRecursiveEval`: `EPF_mu`, `mu_theta_returns`.
- `Logic/MuCompiler`: `mu_machine`, `mu_code_compiles`,
  `mu_recognisable`. `Logic/MuCompile`: `mu_compiled`.
- `Logic/MinskyGadgets`: `mm_clear`, `mm_clear_run`, `mm_jump`,
  `mm_jump_run`, `mm_app_run`.
- `Logic/MinskySubcode`: `mm_sub`, `mm_sub_halts`.
- `Combinatorics/GraphPaths`: `gpaths`. `Hierarchy/List`: `nth`.

Missing: everything in L1-L7 except `up_close` and the third link. Also
missing, for the source's literal chain, are Turing machines, PCP and the
link DIO_ELEM ⪯ DIO_SINGLE. That last link is Theorem 4.3 over lists of
constraints, which is the absent row (e4b3).

**Obstacles.**

- No classical step. Undecidability is synthetic. `EPF_mu` is a
  hypothesis, as in (e5c). The reductions themselves (F1, F2) need no
  hypothesis beyond `Funext`.
- `drel_fr_halts` ends in `Qed`, so the reduction functions of L3 are
  well-typed but do not compute. An `Example` running a reduction will
  not reduce; test the parts instead.
- `mm_halts` takes valuations `nat → nat`. Instances carry lists, so
  equal valuations are joined by `path_forall`. MM₀'s target
  `fun _ => 0` also needs `Funext`.
- `mm_fractran` needs `mm_regs n 1 P`; use `mm_regs_bound` and
  `mm_bound P` registers.

**Split.**

- (x1) L1-L4: the problems and `MM ⪯ H10` (F1), one file
  `Logic/H10Chain`. Locators: Figure 1, p. 35:3; Theorem 7.4, p. 35:20.
  Needs nothing absent.
- (x2) L5-L6: `mu_self_halt ⪯ MM ⪯ FRACTRAN` and H10 undecidable under
  `EPF_mu` (F2, F3). Locators: Corollary 6.4, p. 35:19; Corollary 10.6,
  p. 35:26. Over (x1).
- (x3) L7: MM₀ and its undecidability (F4). Locator: section 6.1,
  p. 35:17. Over (x2).
- (x4) Far target, blocked: `Halt ⪯ PCP ⪯ MM` as in the source. Needs
  Turing machines, PCP and the works FHS18 and FL19 (not stored). The
  route through DIO_ELEM additionally needs (e4b3).

**Faults in the source.** Figure 1, p. 35:3 (checked on the rendered
page): the FRACTRAN entry introduces "an input state s" and then asks
whether `Q` terminates "from input state x". The variable should be `s`
in both places.

**Checked against.** Larchey-Wendling and Forster, "Hilbert's tenth problem
in Coq", pp. 3, 17, 19–20, 35 (rendered pages), pp. 2, 16, 26, 35 (page
text). Larchey-Wendling and Forster's page 35:N is PDF page N; Bryce and
Goré's printed pages equal the PDF's. The Quince declarations named were
found by `git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`,
with their proofs `Admitted` unless a proof is shown, in a scratch file
outside the repository.

**Landed** (2026-11-20): (e4e6a), split (x1) above, as `Logic/H10Chain`.
Departures from L1-L4: H10 is `QPrimeH10`'s `h10` over `h10_problem`
(`dpoly (m + 0)`, no parameters), not a new `h10_inst`, so (e4a2b) can
compose with `complete_decides_h10` directly; `up_close` lands in
`dpoly (m + 0)` (`dp_eval_up_close` reads it with `fin_app m 0 w
fin0_nat`). The chain goes through DIO_ELEM as the source's does, since
`Logic/DioSingleList` (`dcs_single_spec`) and `Logic/DioSingleFin`
(`ns_fin_spec`) have landed:
`dioelem_problem` and `diosingle_problem` are `hexists` over unknowns
`nat → nat`, and `ds_close` with `ds_close_iff` is the last link. A
FRACTRAN instance carries `fr_regular`, as in Figure 1. Reductions are
`{r & reduction P Q r}`, composed by `reduction_compose`; `mm_h10` and
`h10_decider_mm` (a decider of `h10` decides `mm_problem`) are the
results. For (x2) = (e4e6b): state L5-L6 with `h10_problem` and
`mm_problem` from `H10Chain`; `mm_fractran_red` is the MM-to-FRACTRAN
half.

**Landed** (2026-11-20): (e4e6b), split (x2) above, as
`Logic/H10Undecidable`. The reduction function of `self_halt_mm` uses
`(mu_recognisable (mu_alg_of x)).1` rather than `mu_machine`, since
`mu_recognisable` ends in `Qed`; `vpad_list_val` joins `vpad 1` and
`list_val [x]`. `mu_self_halt_iff` reads self-halting as termination of
`mu_alg_of x`. Also landed: `mm_undecidable`. For (e4a2b): compose
`self_halt_h10` with `QPrimeH10`'s `h10_reduction`, or use
`complete_decides_h10` with `decider_reduction` and
`self_halt_not_decidable`. For (x3) = (e4e6c): `self_halt_mm`'s machine
is opaque, so F4's route through `mu_code_compiles` needs `mu_machine`
itself.

**Landed** (2026-11-20): (e4a2b) as `Logic/QPrimeHalting`
(`self_halt_theory`, `theory_undecidable`, `complete_decides_self_halt`,
`complete_decides_mm`, `theory_incomplete`, and the example
`robinson_incomplete_mu`). The halting problem is `mu_self_halt` and
`mm_problem`, not Turing machines'; the semi-decider that
`complete_decides_h10` takes is Fact 9's enumerability, and
`tprv_semi_decidable` gives it from an enumerator. The journal version
was read this time (pitfalls, new files, on its download): Fact 20 is on
p. 10, Fact 25 on p. 11 and Theorem 34 on p. 13; the ITP Theorem 25 is
the journal's Theorem 26 (`H10 ⪯ Q′`).

## Incompleteness and ordinal analysis (f1b)

Continues the **Landed** paragraph of (f1).

**Statements.** Bryce and Goré, arXiv 2603.00487v1, section 2.2, p. 10.
They list "successor, predecessor, addition, multiplication,
exponentiation and maximum" as the necessary functions, and say "the
details of the implementation and closure of the operations will be
omitted for brevity". They define neither predecessor nor
multiplication. Their notations are Definition 8, p. 8 (`cons alpha n
beta` is `ω^α × (n + 1) + β`), and normal form is Definition 10, p. 9.
Quince's `cnf` is the same type. The definitions below are therefore
this hint's own, following ordinal arithmetic on Cantor normal forms.
The product formula is standard and stated from memory, then tested
by the Examples. Castéran's *Hydras & Co.*, which Quince's `cnf` follows,
was not read for this hint.

- F1. Predecessor. `pred(α + 1) = α`, and `pred` leaves `0` and limits
  unchanged. On normal forms, `cnf_pred` keeps normal form.
- F2. `pred(succ x) = x` for `x` in normal form. This fails without
  normal form (Example below).
- F3. `pred x ≤ x` on all terms.
- F4. Multiplication. For `x = ω^a·(n+1) + b` and
  `y = ω^{a′}·(m+1) + b′`:
  - when `a′ ≠ 0`, `x·y = ω^{a+a′}·(m+1) + x·b′`;
  - when `a′ = 0`, `x·y = ω^a·((n+1)(m+1)) + b`.

  On normal forms, `cnf_mul` keeps normal form.
- Also `x·1 = x` on all terms, and `1·x = x` on normal forms.

**Route.**

1. Define `cnf_pred` by recursion on the tail, and prove F1 by
   induction with `cnf_nf_cons_inv`. Prove F2 by cases through
   `cnf_add_cons_gt`, `cnf_add_cons_eq` and `cnf_add_zero_r`, since
   `cnf_succ x = cnf_add x (cnf_fin 0)`. Prove F3 by induction, with
   `cnf_lt_cons_coeff` and `cnf_lt_cons_tail`.
2. Define `cnf_mul` by recursion on `y`, then prove the computation
   rules L3.
3. L5 bounds the leading exponent of a product. If `y` is below
   `ω^c`, `c > 0` and `x = ω^a·(m+1) + b`, then `x·y` is below
   `ω^{a+c}`. There are three cases:
   - `y = 0`: immediate.
   - `y` finite: the exponent is `a < a + c` (`cnf_lt_self_add`).
   - otherwise: the exponent is `a + a″ < a + c` (`cnf_lt_add_r`).
4. F4 by induction on `y`. The head exponent `a + a′` is normal by
   `cnf_nf_add`, and the tail is normal and below by the induction
   hypothesis and L5.

**Lemmas in build order.**

L1. Predecessor, with tests: `pred 3 = 2`, `pred 1 = 0`, `pred (ω + 1) = ω`, `pred ω = ω`.

```coq
Fixpoint cnf_pred (x : cnf) : cnf
  := match x with
     | cnf_zero => cnf_zero
     | cnf_cons cnf_zero O _ => cnf_zero
     | cnf_cons cnf_zero (S n) _ => cnf_cons cnf_zero n cnf_zero
     | cnf_cons a n b => cnf_cons a n (cnf_pred b)
     end.

Example cnf_pred_example
  : (cnf_pred (cnf_fin 2), cnf_pred (cnf_fin 0), cnf_pred (cnf_succ cnf_omega), cnf_pred cnf_omega)
    = (cnf_fin 1, cnf_zero, cnf_omega, cnf_omega)
  := idpath.
```

L2 (F1-F3). `pred` keeps normal form, inverts `succ` on normal forms, and
does not increase. Without normal form, F2 fails: `1 + ω` is the
non-normal `cnf_cons cnf_zero 0 cnf_omega`, and `pred (succ (1 + ω)) = 1`.

```coq
Lemma cnf_nf_pred {x : cnf} : cnf_nf x = true -> cnf_nf (cnf_pred x) = true.
Lemma cnf_pred_succ {x : cnf} : cnf_nf x = true -> cnf_pred (cnf_succ x) = x.
Lemma cnf_pred_le (x : cnf) : cnf_le (cnf_pred x) x.

Example cnf_pred_succ_not_nf
  : cnf_pred (cnf_succ (cnf_cons cnf_zero 0 cnf_omega)) = cnf_fin 0
  := idpath.
```

L3. Multiplication and its two computation rules. Tests: `ω·2`,
`2·ω = ω`, `(ω+1)·2 = ω·2 + 1`, `(ω+1)·ω = ω²`, `ω·(ω+1) = ω² + ω`,
`2·3 = 6`. The coefficient `n·m + n + m` is `(n+1)(m+1) − 1`.

```coq
Fixpoint cnf_mul (x y : cnf) {struct y} : cnf
  := match x, y with
     | cnf_zero, _ => cnf_zero
     | _, cnf_zero => cnf_zero
     | cnf_cons a n b, cnf_cons cnf_zero m _ => cnf_cons a (n * m + n + m) b
     | cnf_cons a n b, cnf_cons a' m b' => cnf_cons (cnf_add a a') m (cnf_mul x b')
     end.

Example cnf_mul_example
  : (cnf_mul cnf_omega (cnf_fin 1), cnf_mul (cnf_fin 1) cnf_omega,
     cnf_mul (cnf_succ cnf_omega) (cnf_fin 1), cnf_mul (cnf_succ cnf_omega) cnf_omega,
     cnf_mul cnf_omega (cnf_succ cnf_omega), cnf_mul (cnf_fin 1) (cnf_fin 2))
    = (cnf_cons (cnf_fin 0) 1 cnf_zero, cnf_omega,
       cnf_cons (cnf_fin 0) 1 (cnf_fin 0), cnf_cons (cnf_fin 1) 0 cnf_zero,
       cnf_cons (cnf_fin 1) 0 cnf_omega, cnf_fin 5)
  := idpath.

Lemma cnf_mul_cons_zero {a n b m b'}
  : cnf_mul (cnf_cons a n b) (cnf_cons cnf_zero m b') = cnf_cons a (n * m + n + m) b.
Proof. reflexivity. Qed.

Lemma cnf_mul_cons_pos {a n b a' m b'} (h : cnf_lt cnf_zero a')
  : cnf_mul (cnf_cons a n b) (cnf_cons a' m b')
    = cnf_cons (cnf_add a a') m (cnf_mul (cnf_cons a n b) b').
```

L4. The units.

```coq
Lemma cnf_mul_one_r (x : cnf) : cnf_mul x (cnf_fin 0) = x.
Lemma cnf_mul_one_l {x : cnf} : cnf_nf x = true -> cnf_mul (cnf_fin 0) x = x.
```

L5. A product stays below `ω^(a + c)`.

```coq
Lemma cnf_below_mul {a b y c : cnf} (m : nat)
  : cnf_nf (cnf_cons a m b) = true -> cnf_nf y = true -> cnf_lt cnf_zero c
    -> cnf_below y c = true -> cnf_below (cnf_mul (cnf_cons a m b) y) (cnf_add a c) = true.
```

L6 (F4). Products keep normal form. Test: `(ω + 1)·(ω·3 + 4)` is normal.

```coq
Lemma cnf_nf_mul {x y : cnf}
  : cnf_nf x = true -> cnf_nf y = true -> cnf_nf (cnf_mul x y) = true.

Example cnf_nf_mul_example
  : cnf_nf (cnf_mul (cnf_succ cnf_omega) (cnf_cons (cnf_fin 0) 2 (cnf_fin 3))) = true
  := idpath.
```

**Already in Quince.**

- `Logic/CantorNormalForm`: `cnf`, `cnf_fin`, `cnf_omega`, `cnf_ltb`,
  `cnf_lt`, `cnf_below`, `cnf_nf`.
- `Logic/CantorWellFounded`: `cnf_nf_cons_inv`.
- `Logic/CantorArith`: `cnf_add`, `cnf_succ`, `cnf_le`,
  `cnf_add_zero_r`, `cnf_add_cons_lt`, `cnf_add_cons_eq`,
  `cnf_add_cons_gt`, `cnf_nf_add`, `cnf_lt_add_r`, `cnf_trichotomy`.
- `Logic/PAOmegaReduce`: `cnf_lt_self_add` (`β′ < β → α < α + β`).
  It sits above `PAOmega`. A file of ordinal arithmetic should not import
  it, so move it into `CantorArith` rather than proving a copy ("one
  name, one statement").

No `cnf_pred` or `cnf_mul` exists (`git grep` at `f34319d0`). Nothing
downstream uses them yet. The absent row (f4b) needs `2^α`, not
multiplication.

**Obstacles.** None classical. Associativity of `cnf_add` is not in
Quince (the (f1) paragraph says so). The route above avoids it.
Distributivity `x(y + z) = xy + xz` would need it, so leave it out. The
nested patterns of `cnf_pred` and `cnf_mul` compute by `idpath`, as the
Examples show. A proof by cases on them goes through `cnf_trichotomy`
against `cnf_zero` or a `destruct` of the exponent.

**Split.** None: one file `Logic/CantorMul`, one session.

**Checked against.** Bryce and Goré, arXiv 2603.00487v1, pp. 8, 10 (rendered
pages), p. 9 (page text). Larchey-Wendling and Forster's page 35:N is PDF
page N; Bryce and Goré's printed pages equal the PDF's. The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Incompleteness and ordinal analysis (f2b)

Continues the **Landed** paragraphs of (f2) and (f3).

**Statements.** Bryce and Goré, arXiv 2603.00487v1:

- F1. Lemma 5, p. 14: "A formula ((C ∨ A) ∨ B) is a theorem of PAω if
  and only if (C ∨ (A ∨ B)) is a theorem of PAω". The Coq statements
  there, `associativity1` and `associativity2`, keep the degree `d` and
  the height `alpha`. No proof is printed. Their rules are Definition 12,
  p. 12, where Exchange and Contraction are "short" rules that keep
  height and degree. Their Coq form is Definition 14, p. 13.
- Quince's `pw` is different (see the (f2) paragraph). A sequent is a
  list, `∨` is a logical rule with one premise (`pw_orl`, `pw_orr`), and
  a height is a bound. Lemma 5 at the same height is false there, in
  both directions:
  - `[ℓ ∨ (A ∨ B)]` has a cut-free derivation at height `1` for a true
    literal `ℓ`, but `[(ℓ ∨ A) ∨ B]` has none at height `1` when `B` is
    not a literal. A height-0 derivation is only an axiom, and the
    premises `(ℓ ∨ A) :: Γ` and `B :: Γ` hold no literal.
  - Symmetrically, `[(C ∨ A) ∨ ℓ]` is derivable at height `1` and
    `[C ∨ (A ∨ ℓ)]` is not, for `C`, `A` non-literals.
- The Quince form, a departure: F2, inversion `A ∨ B :: Γ ⇒ A :: B :: Γ`
  at the same height; F3, each direction of Lemma 5 with the height
  raised by four successors; F4, the row's "derivable iff" with the
  height existential.

**Route.**

1. L1: ∨-inversion. Copy the shape of `pw_inv_and_gen`: induction on the
   derivation over any `Δ` within `Γ` up to occurrences of `nor A B`
   (`seq_within`). A `pw_orl` or `pw_orr` whose main formula is the
   inverted one is replaced by its premise. That premise gives
   `A :: B :: A :: Γ` (or `… B :: Γ`), contracted with `seq_incl_dup`
   and permuted with `seq_incl_swap`, then raised with `pw_raise`. Every
   other rule is kept. Tell the inverted formula apart from other
   occurrences by `ap nform_left`, `ap nform_right` and an `is_nor`,
   as `is_nand` is used.
2. L2: from `A :: B :: Γ` at `α`, weaken to `B :: A :: (A ∨ B) :: Γ`,
   then apply `pw_orr` and `pw_orl` with main formula `A ∨ B`, at `α + 1`
   and `α + 2`.
3. F3: invert twice to `C :: A :: B :: Γ`, then apply L2 to `A`, `B` and
   L2 again to `C`, `A ∨ B`. Four steps are needed, one each to bring in
   `C`, `A ∨ B`, `A` and `B`, so `α + 4` is what this proof gives. The
   other direction is symmetric.
4. F4 from F3 (proof closed below).

**Lemmas in build order.**

L1 (F2). ∨-inversion at the same height and cut bound.

```coq
Lemma pw_inv_or_gen {ρ : nat} {α : cnf} {Δ : list (nform 0)} (d : pw ρ α Δ) {A B : nform 0}
  : forall Γ, seq_within (fun D => D = nor A B) Δ Γ -> pw ρ α (A :: B :: Γ).

Lemma pw_inv_or {ρ : nat} {α : cnf} {Γ : list (nform 0)} {A B : nform 0}
  : pw ρ α (nor A B :: Γ) -> pw ρ α (A :: B :: Γ).
Proof. intros d; exact (pw_inv_or_gen d Γ (seq_within_head Γ idpath)). Qed.
```

L2. Both disjuncts give the disjunction two heights up.

```coq
Lemma pw_or_intro {ρ : nat} {α : cnf} {Γ : list (nform 0)} {A B : nform 0}
  : pw ρ α (A :: B :: Γ) -> pw ρ (cnf_succ (cnf_succ α)) (nor A B :: Γ).
```

L3 (F3). Lemma 5, each direction, four heights up.

```coq
Lemma pw_or_assoc_l {ρ : nat} {α : cnf} {Γ : list (nform 0)} {C A B : nform 0}
  : pw ρ α (nor (nor C A) B :: Γ)
    -> pw ρ (cnf_succ (cnf_succ (cnf_succ (cnf_succ α)))) (nor C (nor A B) :: Γ).

Lemma pw_or_assoc_r {ρ : nat} {α : cnf} {Γ : list (nform 0)} {C A B : nform 0}
  : pw ρ α (nor C (nor A B) :: Γ)
    -> pw ρ (cnf_succ (cnf_succ (cnf_succ (cnf_succ α)))) (nor (nor C A) B :: Γ).
```

L4 (F4). The row's statement (proof closed).

```coq
Theorem pw_or_assoc {ρ : nat} {Γ : list (nform 0)} {C A B : nform 0}
  : {α : cnf & pw ρ α (nor (nor C A) B :: Γ)} <-> {α : cnf & pw ρ α (nor C (nor A B) :: Γ)}.
Proof.
  split; intros [α d]; [exact (_; pw_or_assoc_l d) | exact (_; pw_or_assoc_r d)].
Qed.
```

L5. Tests: the two nestings at their least heights, and the failure at
equal height. The Examples are constructor terms. The last lemma's hand
proof is the argument under Statements.

```coq
Definition lit_t : nform 0 := nlit true tzero tzero.

Example pw_or_right_nested (X Y : nform 0)
  : pw 0 (cnf_fin 0) (nor lit_t (nor X Y) :: nil)
  := pw_orl (α := cnf_fin 0) lit_t (nor X Y) cnf_zero (inlist_here _ _) idpath
       (pw_lit true tzero tzero (inlist_here _ _) idpath).

Example pw_or_left_nested (X Y : nform 0)
  : pw 0 (cnf_fin 1) (nor (nor lit_t X) Y :: nil)
  := pw_orl (α := cnf_fin 1) (nor lit_t X) Y (cnf_fin 0) (inlist_here _ _) idpath
       (pw_orl (α := cnf_fin 0) lit_t X cnf_zero (inlist_here _ _) idpath
          (pw_lit true tzero tzero (inlist_here _ _) idpath)).

Lemma pw_or_assoc_same_height_fails
  : pw 0 (cnf_fin 0) (nor (nor lit_t (nand lit_t lit_t)) (nand lit_t lit_t) :: nil) -> Empty.
```

**Already in Quince.**

- `Logic/PAOmega`: `pw` with `pw_lit`, `pw_orl`, `pw_orr`;
  `pw_weaken`, `pw_raise`, `seq_incl`, `seq_incl_cons`, `seq_incl_tl`.
- `Logic/PAOmegaInversion`: `seq_within`, `seq_within_cons`,
  `seq_within_head`, `seq_incl_dup`, `seq_incl_swap`, `nform_left`,
  `nform_right`, `is_nand`, and `pw_inv_and_gen` (the model for L1).
- `Logic/CantorArith`: `cnf_succ`, `cnf_lt_succ`.
- `Logic/PAOmegaRules`: `seq_incl_absorb`.
- `Logic/ArithNnf`: `nform`, `nor`, `nlit_true`.
- `Logic/NaturalDeduction`: `inlist_here`.

Missing: ∨-inversion and an `is_nor`. No downstream row needs Lemma 5:
Quince's cut elimination (f4) landed without it, since sequents are
lists.

**Obstacles.** None classical. In the Examples, give each rule its
height (`(α := cnf_fin 0)`), as `pw_all_refl` does, or the `idpath`
for `cnf_lt` does not unify. In `pw_inv_or_gen`'s cut and ω cases, the
induction hypothesis's sequent needs its shape given, as the (f5b2)
paragraph records. For L5's last lemma, a `destruct` on `pw 0 α Γ`
forgets the index: generalize the sequent first, as `pw_cutfree_empty`
does (the (f4) paragraph).

**Split.** None: one file `Logic/PAOmegaAssoc`, one session.

**Faults in the source.** None in Lemma 5. A small inconsistency, checked
on the rendered pp. 11-12: p. 11 sorts the rules into short rules, tall
rules and cut, but the second bullet under Definition 12, p. 12, speaks
of a "strong rule", which is evidently a tall rule.

**Checked against.** Bryce and Goré, arXiv 2603.00487v1, pp. 11–14 (rendered
pages). Larchey-Wendling and Forster's page 35:N is PDF page N; Bryce and
Goré's printed pages equal the PDF's. The Quince declarations named were
found by `git grep` at `a2c0a23c`; the statements typecheck at `f34319d0`,
with their proofs `Admitted` unless a proof is shown, in a scratch file
outside the repository.
