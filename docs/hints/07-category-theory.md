# Hints: 7. Category theory

Hints for the absent original nodes of section 7 of the
[concept map](../concept-map/07-category-theory.md); [README.md](README.md) says
what a hint holds. The statements below typecheck, with their proofs
`Admitted` unless a proof is shown, against Quince `f34319d0`.

Many rows follow formal libraries, so their locator is a file and a line:
UniMath at commit `5ed6c6b7` and Coq-HoTT at commit `fd312335`, where "line
N" is the first line of the declaration at that commit. The other rows
follow Leinster, *Basic Category Theory*, arXiv:1612.09375v2 (printed page =
PDF page − 8); Abramsky and Tzevelekos, *Introduction to Categories and
Categorical Logic*, arXiv 1102.1313v1 (printed page = PDF page); and the HoTT
Book, read in build `first-edition-82-g578b85c`, a later build than the
first edition, where Lemma 9.9.2 is on p. 332 as the row says (printed page
= PDF page − 12).

Several choices run through the section.

- A precategory is the record `PreCategory` of `Categories/Category`: the
  operation classes `Hom`, `CatId`, `CatComp` over an explicit type of
  objects, with the property class `IsPreCategory` (hom-types are sets).
  Composition is diagrammatic: `cat_comp f g` is `f` then `g`, as UniMath's
  `f · g`, so a source's `g ∘ f` is `cat_comp f g`. Wild categories use the
  same `Hom` class with the wild classes of `Categories/WildCore`.
- Functors, natural transformations, isomorphisms and adjunctions are
  records (`Functor`, `NatTrans`, `IsIso`/`Iso`, `Adjunction`,
  `AdjEquivalence`), not UniMath's nested Σ-types. A UniMath predicate such
  as `is_right_adjoint F`, a Σ over the other functor, becomes an argument of
  record type, `A : Adjunction G F`.
- A universal property is the kernel's `Contr` of the type of factorisations
  (`IsKernel`, `IsCokernel`, `IsPullback`, `IsEqualizer`, `IsBinProduct`,
  `IsLimCone`). A dual notion is stated directly, and its laws are obtained
  from the opposite precategory; `opposite_kernel`, `opposite_abelian` and
  the like make the dual definitional, so a dual lemma is often the original
  lemma at `opposite C`.
- Diagrams are `Categories/Diagram`'s `Diagram J C` over a pregraph `J` of
  `Combinatorics/Graph`, not a functor out of a small category. Leinster's
  limits of shape `I` become limits of every `Diagram J C`, with
  `J : PreGraph@{uh uh}` as in `Categories/Continuity`.
- UniMath's `category` is a precategory with hom-sets, not a univalent
  category; Quince's `IsUnivalent C` is a separate predicate. UniMath's
  `z_iso` is Quince's `Iso`.
- `Categories/` may import only HoTT, `Hierarchy/`, `Combinatorics/` and
  `Categories/` (`docs/standards/imports-and-layers.md`). The hom-groups of a
  preadditive precategory are `Hierarchy`'s `IsAbGroup`, and Quince's
  `Abelian` record extends `Additive`, which extends `Preadditive`: unlike
  UniMath's `AbelianPreCat`, an abelian precategory here carries its
  hom-groups as data. Several routes below use this.
- Nothing below needs excluded middle or choice. `Univalence` enters only
  in the optional path L7 of "Pseudofunctors (c2)". `Funext` is a section
  hypothesis where a statement says something is a proposition, or a proof
  compares natural transformations, cones or contractible types.
- A section that names a functor `H` collides with the anonymous
  `` `{Funext} ``, which is also named `H` ("Error: H already exists";
  `pitfalls.md`, Other tactics: arguments, names and unification). Call the
  functor `K`.

## Equivalences of categories (a3)

A short section: UniMath's proofs are complete and short, and the third
clause of the row is already in Quince. What follows is the statements, the
Quince form, and the typechecked lemmas.

**Statements.**

- F1. UniMath `CategoryTheory/Core/Functors.v`, line 907,
  `isaprop_essentially_surjective`: for any functor `F`, being essentially
  surjective, `∏ b, ∥∑ a, F a ≅ b∥`, is a proposition.
- F2. UniMath `CategoryTheory/Equivalences/Core.v`, line 207,
  `adj_equivalence_from_right_adjoint`: if `F : A → B` is a right adjoint,
  with left adjoint `G`, unit `η : 1_B ⇒ G ∙ F` and counit `ε : F ∙ G ⇒ 1_A`,
  and every `η_b` and every `ε_a` is an isomorphism, then `F` is the left
  adjoint of an adjoint equivalence. It is built by
  `make_adj_equivalence_of_cats'` (section opening at line 98, definition at
  line 196), whose unit is `ε⁻¹` and counit `η⁻¹` (lines 109–151).
- F3. UniMath `Equivalences/Core.v`, line 534,
  `adj_equiv_of_cats_is_weq_of_objects`: an adjoint equivalence between
  univalent categories is an equivalence on objects. **Already in Quince** as
  `isequiv_fobj_adj_equivalence` (`Categories/CategoryIso.v`), whose header
  cites this declaration. Nothing is left to do for F3.

Departure. In F2, UniMath's hypothesis `is_right_adjoint F` is a Σ-type; here
it is a given adjunction `A : Adjunction G F` (so `G ⊣ F`), whose
`adj_unit A : NatTrans (functor_identity D) (functor_compose G F)` and
`adj_counit A : NatTrans (functor_compose F G) (functor_identity C)` are
`η` and `ε`.

**Route.** Following UniMath's construction:

1. F1 is an instance: `essentially_surjective F` is a product of
   truncations (L1, proved below).
2. A natural transformation with iso components has a natural inverse
   (`nattrans_inv`, see "Already in Quince"). The new adjunction `F ⊣ G` has
   unit `ε⁻¹` and counit `η⁻¹` (L6).
3. Its triangle identities come from `G ⊣ F`'s. The triangle
   `η_{F c} · F(ε_c) = 1` says that `η_{F c}` is a left inverse of the
   isomorphism `F(ε_c)`, so `η_{F c} = F(ε_c)⁻¹ = F(ε_c⁻¹)` (L2b, L3); the
   other triangle gives `G(η_d⁻¹) = ε_{G d}` (L2a, L4). Then each new triangle
   is an iso composed with its inverse (L5).
4. The unit and counit of the new adjunction have iso components
   (`nattrans_inv_isiso`), which gives the `AdjEquivalence` (L7).

**Lemmas in build order.**

L1. F1, proved.

```coq
Global Instance ishprop_essentially_surjective `{Funext} {C D : PreCategory} (F : Functor C D)
  : IsHProp (essentially_surjective F).
Proof. unfold essentially_surjective. exact _. Qed.
```

L2a, L2b. A one-sided inverse of an isomorphism is its inverse.

```coq
Lemma iso_inv_unique_sect {C : PreCategory} {a b : C} {f : hom a b} (h : IsIso f) (g : hom b a)
  (p : cat_comp f g = cat_id a) : g = iso_inv h.

Lemma iso_inv_unique_retr {C : PreCategory} {a b : C} {f : hom a b} (h : IsIso f) (g : hom b a)
  (p : cat_comp g f = cat_id b) : g = iso_inv h.
```

L3 to L7 sit in a section with
`{C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction G F) (hu : forall d : D, IsIso (adj_unit A d)) (hc : forall c : C, IsIso (adj_counit A c))`.

L3. `F(ε_c⁻¹) = η_{F c}`. L4. `G(η_d⁻¹) = ε_{G d}`. (Do not name L4
`fmor_unit_inv`: `Categories/Equivalence.v` already declares that name.)

```coq
Lemma fmor_counit_inv_eq_unit (c : C) : fmor F (iso_inv (hc c)) = adj_unit A (F c).

Lemma fmor_unit_inv_eq_counit (d : D) : fmor G (iso_inv (hu d)) = adj_counit A (G d).
```

L5. The triangle identities of `F ⊣ G` with unit `ε⁻¹` and counit `η⁻¹`.

```coq
Lemma adjunction_flip_triangle_l (c : C)
  : cat_comp (fmor F (nattrans_inv (adj_counit A) hc c)) (nattrans_inv (adj_unit A) hu (F c))
    = cat_id (F c).

Lemma adjunction_flip_triangle_r (d : D)
  : cat_comp (nattrans_inv (adj_counit A) hc (G d)) (fmor G (nattrans_inv (adj_unit A) hu d))
    = cat_id (G d).
```

L6, L7. The adjunction and F2, as data (end with `Defined.` and a
`(* data: ... *)` comment), with tests that compute.

```coq
Definition adjunction_flip : Adjunction F G
  := Build_Adjunction C D F G (nattrans_inv (adj_counit A) hc) (nattrans_inv (adj_unit A) hu)
       adjunction_flip_triangle_l adjunction_flip_triangle_r.

Definition right_adjoint_adj_equivalence : AdjEquivalence F
  := Build_AdjEquivalence C D F G adjunction_flip
       (nattrans_inv_isiso (adj_counit A) hc) (nattrans_inv_isiso (adj_unit A) hu).

Example right_adjoint_adj_equivalence_inv : ae_inv right_adjoint_adj_equivalence = G := idpath.

Example right_adjoint_adj_equivalence_unit (c : C)
  : adj_unit (ae_adj right_adjoint_adj_equivalence) c = iso_inv (hc c) := idpath.
```

A test outside the section, at the identity adjunction (checked by `idpath`
in a scratch file):

```coq
Example right_adjoint_adj_equivalence_identity (C : PreCategory) (c : C)
  : adj_counit (ae_adj (right_adjoint_adj_equivalence (adjunction_identity C)
       (fun d => iso_is_iso (iso_id d)) (fun c => iso_is_iso (iso_id c)))) c = cat_id c
  := idpath.
```

**Already in Quince.** `Categories/FullyFaithful.v`: `essentially_surjective`
(`forall b : D, merely {a : C & Iso (F a) b}`), `functor_on_iso` (its inverse
is `fmor F (iso_inv _)` by definition). `Categories/Iso.v`: `IsIso` with
`iso_inv`, `iso_sect`, `iso_retr`; `iso_inv_unique` (two `IsIso` proofs of one
map have the same inverse; L2a and L2b are the one-equation forms).
`Categories/Adjunction.v`: `Adjunction` with `adj_triangle_l`
(`F(η_c) · ε_{F c} = 1`) and `adj_triangle_r` (`η_{G d} · G(ε_d) = 1`), stated
for `Adjunction F G`; `adjunction_identity`. `Categories/Equivalence.v`:
`AdjEquivalence`, `ae_inv`, `ae_adj`. `Categories/CategoryIso.v`:
`isequiv_fobj_adj_equivalence` (F3). `TypeTheory/CwFPseudoTransInv.v`:
`nattrans_inv` and `nattrans_inv_isiso`, for any `NatTrans` with iso
components. `Categories/` may not import `TypeTheory/`, so the session moves
`nattrans_inv`, `nattrans_inv_component`, `nattrans_inv_isiso` and
`nattrans_inv_isiso_inv` down into `Categories/` (for example to the end of
`Categories/NaturalTransformation.v`, which then imports `Iso`) and makes
`CwFPseudoTransInv` import them, under the one-name rule of
`docs/standards/naming.md`. What the row needs that Quince lacks: L1, L2a,
L2b and L3 to L7.

**Obstacles.** None classical. L1 needs `Funext` and nothing else.

**Split.** One session.

- (a3): move `nattrans_inv`; L1 beside `essentially_surjective` in
  `Categories/FullyFaithful.v`; L2a, L2b in `Categories/Iso.v`; L3 to L7 in a
  new `Categories/EquivalenceFromRightAdjoint.v`. UniMath `Core/Functors.v`
  line 907; `Equivalences/Core.v` lines 98, 196, 207.

**Faults in the source.** None in UniMath. The map row lists F3 as absent,
but `Categories/CategoryIso.v` proves it (`isequiv_fobj_adj_equivalence`,
found by `git grep` at `f34319d0`); the row's third clause is stale.

**Checked against.** UniMath at `5ed6c6b7`, pp. 98, 109, 132, 196, 207, 534,
907 (page text). The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Exponentials and cartesian closed categories (b)

**Statements.** Following Abramsky and Tzevelekos, arXiv 1102.1313v1.

- F1. Exercise 76, p. 55: `C` has exponentials if and only if, for all
  objects `A`, `B`, there is an object `B^A` and, for every `C`, a bijection
  `θ_C : C(C × A, B) ≅ C(C, B^A)` natural in `C`.
- The notion F1 refers to is on the previous page. Definition 74, p. 54: `C`
  with binary products has exponentials if for all `A`, `B` there are `B^A`
  and `ev_{A,B} : B^A × A → B` such that every `g : C × A → B` factors as
  `ev_{A,B} ∘ (Λ(g) × id_A)` for a unique `Λ(g) : C → B^A`. The paragraph after
  it (p. 54) gives the adjoint form and recovers the evaluation as
  `ev_{A,B} := Λ^{-1}(id_{B^A})`, which is the evaluation F1 (⇐) uses.

Departures, on purpose. (D1) Composition is diagrammatic, so naturality of
`θ` in `C` reads: for `g : D → C` and `f : C × A → B`,
`cat_comp g (θ_C f) = θ_D (cat_comp (g × 1) f)`. (D2) The product is a fixed
choice `P : BinProducts C`, and `C × A` is `prod_ob P c a`, the `- × A` form of
`Categories/Exponential`. (D3) F1 is stated as a logical equivalence between
`Exponentials P` and the type of objects with natural bijections, not as an
equivalence of types. (D4) The exercise's quantifiers are read with `B^A`
chosen before `C`; see "Faults in the source".

**Route.**

1. From an exponential `E`, `θ_c` is `exp_lam E`, with inverse
   `h ↦ (h × 1) · ev`; the two round trips are `exp_eta` and `exp_beta` (L1).
   Naturality is `exp_lam_natural` (L2). This is F1 (⇒).
2. Given `e` and a natural `θ`, set `ev := θ_e^{-1}(1_e)`. Naturality at
   `g := h` and `f := ev`, then `θ_e(ev) = 1_e`, gives
   `θ_c((h × 1) · ev) = h` for every `h : c → e`.
3. By step 2, `(h × 1) · ev = f` holds exactly when `θ_c^{-1}(h) = f`, so the
   type of factorisations of `f` is equivalent to the fibre of the equivalence
   `θ_c^{-1}` over `f`, and is contractible (L3). The curried map of the
   resulting exponential is `θ_c` (L4).
4. L5 packages steps 1 to 3 as F1.

**Lemmas in build order.** In a section with
`{C : PreCategory} (P : BinProducts C)`.

L1. The currying of an exponential is an equivalence of hom-types (proved in
a scratch file).

```coq
Definition exp_hom_equiv {a b : C} (E : Exponential P a b) (c : C)
  : hom (prod_ob P c a) b <~> hom c (exp_ob E)
  := equiv_adjointify (exp_lam E) (fun h => cat_comp (bp_map P h (cat_id a)) (exp_eval E))
       (exp_eta E) (exp_beta E).
```

L2. Naturality in `c`, as in D1, and that L1 has it (proved in a line).

```coq
Definition IsCurryNatural {a b e : C}
  (theta : forall c : C, hom (prod_ob P c a) b <~> hom c e) : Type
  := forall (c d : C) (g : hom d c) (f : hom (prod_ob P c a) b),
     cat_comp g (theta c f) = theta d (cat_comp (bp_map P g (cat_id a)) f).

Lemma exp_hom_equiv_natural {a b : C} (E : Exponential P a b)
  : IsCurryNatural (exp_hom_equiv E).
Proof. intros c d g f. exact (exp_lam_natural E g f). Qed.
```

L3. A natural bijection makes `θ_e^{-1}(1_e)` an evaluation; L4, its currying
is `θ`.

```coq
Lemma isexponential_hom_equiv {a b e : C}
  (theta : forall c : C, hom (prod_ob P c a) b <~> hom c e) (nat : IsCurryNatural theta)
  : IsExponential P (e := e) ((theta e)^-1 (cat_id e)).

Definition exponential_of_hom_equiv {a b e : C}
  (theta : forall c : C, hom (prod_ob P c a) b <~> hom c e) (nat : IsCurryNatural theta)
  : Exponential P a b
  := Build_Exponential P a b e _ (isexponential_hom_equiv theta nat).

Lemma exp_lam_of_hom_equiv {a b e : C}
  (theta : forall c : C, hom (prod_ob P c a) b <~> hom c e) (nat : IsCurryNatural theta)
  (c : C) (f : hom (prod_ob P c a) b)
  : exp_lam (exponential_of_hom_equiv theta nat) f = theta c f.
```

L5. F1 (proved in a scratch file from L1 to L3).

```coq
Theorem exponentials_iff_hom_equiv
  : Exponentials P
    <-> (forall a b : C, {e : C & {theta : forall c : C, hom (prod_ob P c a) b <~> hom c e
                                   & IsCurryNatural theta}}).
```

Test, a computation in a scratch file: over sets, L1 is currying.

```coq
Example exp_hom_equiv_hset `{Funext} (A B c : HSet) (f : c * A -> B) (x : c) (y : A)
  : exp_hom_equiv binproducts_hset (exponential_hset A B) c f x y = f (x, y) := idpath.
```

Tested by hand: over sets with `θ_c f = curry f`, step 2's `θ_e^{-1}(1_e)` is
`(h, x) ↦ h x`, which is `CartesianClosed`'s `eval_hset`.

**Already in Quince.** `Categories/Exponential`: `BinProducts`, `prod_ob`,
`bp_map`, `IsExponential` (contractible factorisations
`cat_comp (bp_map h (cat_id a)) ev = f`), the record `Exponential`, `exp_lam`,
`exp_beta`, `exp_unique`, `exp_eta`, `exp_lam_natural`.
`Categories/CartesianClosed`: `Exponentials` (an exponential of every pair),
`exp_adjunction` and `exponential_of_adjunction` (the adjoint form of the
paragraph after Definition 74), `exponential_hset`. The row's "one way" is
there as the row says; what is missing is the equivalence L1, the predicate
L2, and the converse L3 to L5.

**Obstacles.** None classical. `IsCurryNatural` is a proposition only because
hom-types are sets; nothing needs that. Keep `P` explicit: `exp_ob` and
`exp_lam` take it implicitly through `E`.

**Split.** One session.

- (b): L1 to L5 in `Categories/ExponentialHom.v`. Abramsky and Tzevelekos,
  Definition 74 and the paragraph after it, p. 54; Exercise 76, p. 55.

**Faults in the source.** A loose quantifier, checked on the rendered page.
Exercise 76, p. 55, quantifies over all three objects `A`, `B`, `C` first and
then asks for an object `B^A` and a bijection `θ_C`; read literally, `B^A` may
depend on `C`, while naturality in `C` only makes sense for one `B^A`. The
corrected form is F1 as stated above: `B^A` chosen for `A` and `B`, then `θ_C`
for every `C`.

**Checked against.** Abramsky and Tzevelekos, pp. 54–55 (rendered pages).
The Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Monoidal categories (b2)

A short section: each statement has a complete UniMath proof by cancelling
isomorphisms, and Quince's `MonoidalCoherence` has the cancellation tools.
What follows is the statements in Quince's form and the typechecked lemmas.

**Statements.** In UniMath `CategoryTheory/Monoidal/Functors.v` at
`5ed6c6b7`. `μ_{x,y} : F x ⊗ F y → F(x ⊗ y)` and `ε : I → F I` are the
comparison maps (`lax_tensor`, `lax_unit`); `λ`, `ρ`, `α` the unitors and
associator; `⊗_l`, `⊗_r` the whiskerings.

Laws of a lax monoidal functor with the inverse structure maps of the
categories:

- F1. `preserves_leftunitalityinv`, line 190, proved for lax functors by
  `fmonoidal_preservesleftunitalityinv`, line 385:
  `λ⁻¹_{F x} · (ε ⊗_r F x) · μ_{I,x} = F(λ⁻¹_x)`.
- F2. `preserves_rightunitalityinv`, line 216, proved at line 423:
  `ρ⁻¹_{F x} · (F x ⊗_l ε) · μ_{x,I} = F(ρ⁻¹_x)`.
- F3. `preserves_associativityinv`, line 241, proved at line 348:
  `α⁻¹ · (μ_{x,y} ⊗_r F z) · μ_{x⊗y,z} = (F x ⊗_l μ_{y,z}) · μ_{x,y⊗z} · F(α⁻¹)`.

Laws of a strong monoidal functor for the inverse comparison maps `μ⁻¹`,
`ε⁻¹`:

- F4. `preserves_tensorinv_nat_left`, line 549:
  `μ⁻¹_{y,x₁} · (F y ⊗_l F f) = F(y ⊗_l f) · μ⁻¹_{y,x₂}`.
- F5. `preserves_tensorinv_nat_right`, line 522:
  `μ⁻¹_{x₁,y} · (F f ⊗_r F y) = F(f ⊗_r y) · μ⁻¹_{x₂,y}`.
- F6. `preserves_associativity_of_inverse_preserves_tensor`, line 467:
  `μ⁻¹_{x⊗y,z} · (μ⁻¹_{x,y} ⊗_r F z) · α = F(α) · μ⁻¹_{x,y⊗z} · (F x ⊗_l μ⁻¹_{y,z})`.
- F7. `preserves_leftunitality''`, line 780:
  `μ⁻¹_{I,x} · (ε⁻¹ ⊗ 1_{F x}) · λ_{F x} = F(λ_x)`.
- F8. The right-hand form of F7, `μ⁻¹_{x,I} · (F x ⊗_l ε⁻¹) · ρ_{F x} = F(ρ_x)`.
  UniMath states no such lemma; added here.
- F9. `strong_fmonoidal_preserves_associativity`, line 817:
  `F(α) = μ⁻¹_{x⊗y,z} · (μ⁻¹_{x,y} ⊗_r F z) · α · (F x ⊗_l μ_{y,z}) · μ_{x,y⊗z}`.

Departures, on purpose. (D1) Quince's `runitor M x` runs `x ⊗ I → x` and
`runitor_inv M x` is the data's `ρ`; F2 and F8 are written with them. (D2) F7
uses the whiskering `ε⁻¹ ⊗_r F x` where UniMath writes the tensor `ε⁻¹ ⊗ 1`;
`Monoidal`'s `tensor_mor_rwhisker` converts. (D3) Composites are right-nested,
as in `MonoidalFunctor`.

**Route.**

1. F1 to F3: from `lax_lunit`, `lax_runit`, `lax_assoc`, precompose with the
   inverse structure map of `N` and cancel it on the right-hand side, then
   move `F` of the structure map across with `fmor_comp` and the `M`-side
   section law (following UniMath's proofs at lines 348, 385, 423).
2. F4, F5: from `lax_nat_l`, `lax_nat_r`, by pre- and postcomposing with
   `μ⁻¹` and cancelling (`cancel_iso_l`, `cancel_iso_r`).
3. F6: invert both sides of `lax_assoc`; whiskering preserves inverses
   (`lwhisker_sect`, `rwhisker_sect`).
4. F7, F8: from `lax_lunit`, `lax_runit`, cancelling `ε` (whiskered) and
   `μ`.
5. F9: F6 postcomposed with `(F x ⊗_l μ_{y,z}) · μ_{x,y⊗z}`, whose composite
   with `μ⁻¹_{x,y⊗z} · (F x ⊗_l μ⁻¹_{y,z})` is the identity.

**Lemmas in build order.** L1 to L3 in a section with
`{C D : PreCategory} {M : Monoidal C} {N : Monoidal D} {F : Functor C D} (L : LaxMonoidal M N F)`.

L1, L2, L3. F1, F2, F3.

```coq
Lemma lax_lunit_inv (x : C)
  : cat_comp (lunitor_inv N (F x))
      (cat_comp (rwhisker N (F x) (lax_unit L)) (lax_tensor L (mon_unit M) x))
    = fmor F (lunitor_inv M x).

Lemma lax_runit_inv (x : C)
  : cat_comp (runitor_inv N (F x))
      (cat_comp (lwhisker N (F x) (lax_unit L)) (lax_tensor L x (mon_unit M)))
    = fmor F (runitor_inv M x).

Lemma lax_assoc_inv (x y z : C)
  : cat_comp (associator_inv N (F x) (F y) (F z))
      (cat_comp (rwhisker N (F z) (lax_tensor L x y)) (lax_tensor L (tensor M x y) z))
    = cat_comp (lwhisker N (F x) (lax_tensor L y z))
        (cat_comp (lax_tensor L x (tensor M y z)) (fmor F (associator_inv M x y z))).
```

L4 to L10 in a section with `(S : StrongMonoidal M N F)` in place of `L`.

L4. The inverse comparison maps, as data, with a test.

```coq
Definition strong_tensor_inv (x y : C) : hom (F (tensor M x y)) (tensor N (F x) (F y))
  := iso_inv (strong_tensor_iso S x y).

Definition strong_unit_inv : hom (F (mon_unit M)) (mon_unit N)
  := iso_inv (strong_unit_iso S).

Example strong_tensor_inv_identity {C : PreCategory} (M : Monoidal C) (x y : C)
  : strong_tensor_inv (identity_strong_monoidal M) x y = cat_id (tensor M x y) := idpath.
```

L5, L6. F4, F5.

```coq
Lemma strong_tensor_inv_nat_l (x : C) {y1 y2 : C} (g : hom y1 y2)
  : cat_comp (strong_tensor_inv x y1) (lwhisker N (F x) (fmor F g))
    = cat_comp (fmor F (lwhisker M x g)) (strong_tensor_inv x y2).

Lemma strong_tensor_inv_nat_r {x1 x2 : C} (y : C) (f : hom x1 x2)
  : cat_comp (strong_tensor_inv x1 y) (rwhisker N (F y) (fmor F f))
    = cat_comp (fmor F (rwhisker M y f)) (strong_tensor_inv x2 y).
```

L7. F6.

```coq
Lemma strong_tensor_inv_assoc (x y z : C)
  : cat_comp (strong_tensor_inv (tensor M x y) z)
      (cat_comp (rwhisker N (F z) (strong_tensor_inv x y)) (associator N (F x) (F y) (F z)))
    = cat_comp (fmor F (associator M x y z))
        (cat_comp (strong_tensor_inv x (tensor M y z)) (lwhisker N (F x) (strong_tensor_inv y z))).
```

L8, L9. F7, F8.

```coq
Lemma strong_tensor_inv_lunit (x : C)
  : cat_comp (strong_tensor_inv (mon_unit M) x)
      (cat_comp (rwhisker N (F x) strong_unit_inv) (lunitor N (F x)))
    = fmor F (lunitor M x).

Lemma strong_tensor_inv_runit (x : C)
  : cat_comp (strong_tensor_inv x (mon_unit M))
      (cat_comp (lwhisker N (F x) strong_unit_inv) (runitor N (F x)))
    = fmor F (runitor M x).
```

L10. F9.

```coq
Lemma strong_fmor_associator (x y z : C)
  : fmor F (associator M x y z)
    = cat_comp (strong_tensor_inv (tensor M x y) z)
        (cat_comp (rwhisker N (F z) (strong_tensor_inv x y))
           (cat_comp (associator N (F x) (F y) (F z))
              (cat_comp (lwhisker N (F x) (lax_tensor S y z)) (lax_tensor S x (tensor M y z))))).
```

**Already in Quince.** `Categories/MonoidalFunctor.v`: `LaxMonoidal` (fields
`lax_tensor`, `lax_unit`, `lax_nat_l`, `lax_nat_r`, `lax_assoc`, `lax_lunit`,
`lax_runit`, in right-nested form), `StrongMonoidal` (`strong_lax`,
`strong_tensor_iso`, `strong_unit_iso`), `identity_strong_monoidal`, and the
rewriting helpers `comp_pc`, `comp_pc3`. `Categories/Monoidal.v`:
`lunitor_inv`, `runitor`, `runitor_inv`, `associator_inv` and their `_sect`,
`_retr` laws, `lwhisker_comp`, `rwhisker_comp`, `tensor_mor_rwhisker`.
`Categories/MonoidalCoherence.v`: `cancel_iso_l`, `cancel_iso_r`, `sect_pc`,
`lwhisker_sect`, `rwhisker_sect`. `Categories/FullyFaithful.v`:
`functor_on_iso`. Quince has none of F1 to F9: `git grep` for `_inv` and
`strong_` in `MonoidalFunctor.v` and `MonoidalNat.v` finds only the fields of
`StrongMonoidal` and their uses.

**Obstacles.** None. Long composites are the risk: keep both sides
right-nested and rewrite with `comp_pc`, as `MonoidalFunctor` does.

**Split.** One session.

- (b2): L1 to L10 in a new `Categories/MonoidalFunctorInv.v`. UniMath
  `Monoidal/Functors.v` lines 190, 216, 241, 348, 385, 423, 467, 522, 549,
  780, 817.

**Faults in the source.** None in UniMath. The laws for the inverses of
the functor's comparison maps, which the row names, are at lines 467–575
and 780–860 (F4 to F9); lines 190–241 hold the laws with the categories'
inverse structure maps (F1 to F3).

**Checked against.** UniMath at `5ed6c6b7`, pp. 190, 203, 216, 241, 348,
385, 423, 467, 522, 549, 780, 817 (page text). The Quince declarations named
were found by `git grep` at `a2c0a23c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Monoidal categories (c2)

A short section: the statement has a two-line proof by naturality of the
unitor, which a scratch file proves. UniMath's route goes through an
equivalence of categories and `adjointification`, which Quince does not have.

**Statements.**

- F1. UniMath `CategoryTheory/Monoidal/Categories.v`, line 975,
  `leftwhiskering_fullyfaithful`: the functor `I ⊗ -` is fully faithful.
- F2. Line 982, `rightwhiskering_fullyfaithful`: `- ⊗ I` is fully faithful.
  The row names only F1; F2 is the same proof with `ρ` and costs one more
  lemma pair, so a session may add it in the same file.

UniMath proves F1 from the equivalence `I ⊗ - ≃ 1` given by `λ` (lines 937,
947) through `adjointification` and `fully_faithful_from_equivalence`. The
route below is direct and is not UniMath's.

**Route.**

1. Quince has no whiskering functor; define `x ⊗ -` from `lwhisker`, its
   functor laws `lwhisker_id`, `lwhisker_comp` (L1).
2. The preimage of `g : I ⊗ y → I ⊗ y'` is `λ_y⁻¹ · g · λ_{y'}` (L2).
3. `λ⁻¹ · (I ⊗ f) · λ = f` by naturality of `λ` (L3). `I ⊗ (λ⁻¹ · g · λ) = g`
   by naturality of `λ` at `λ⁻¹ · g · λ` and cancelling the iso `λ_{y'}` on
   the right (L4).
4. `isequiv_adjointify` (L5).

**Lemmas in build order.** In a section with `{C : PreCategory} (M : Monoidal C)`
and `Local Notation I := (mon_unit M)`. Imports: `Category Iso Functor
FullyFaithful SkewMonoidal Monoidal MonoidalCoherence`. All proved in the
scratch file; the proofs are given.

```coq
Definition lwhisker_functor (x : C) : Functor C C
  := Build_Functor C C (tensor M x) (fun y y' g => lwhisker M x g)
       (lwhisker_id M x) (fun y1 y2 y3 g1 g2 => lwhisker_comp M x g1 g2).

Example lwhisker_functor_fmor (x : C) {y y' : C} (g : hom y y')
  : fmor (lwhisker_functor x) g = lwhisker M x g := idpath.

Definition lwhisker_unit_inv {y y' : C} (g : hom (tensor M I y) (tensor M I y')) : hom y y'
  := cat_comp (cat_comp (lunitor_inv M y) g) (lunitor M y').

Lemma lwhisker_unit_inv_lwhisker {y y' : C} (f : hom y y')
  : lwhisker_unit_inv (lwhisker M I f) = f.
Proof.
  unfold lwhisker_unit_inv. rewrite assoc', (lunitor_nat M f), assoc.
  rewrite (lunitor_retr M y). exact (id_left f).
Qed.

Lemma lwhisker_lwhisker_unit_inv {y y' : C} (g : hom (tensor M I y) (tensor M I y'))
  : lwhisker M I (lwhisker_unit_inv g) = g.
Proof.
  apply (cancel_iso_r (lunitor M y') (lunitor_inv M y') (lunitor_sect M y')).
  rewrite (lunitor_nat M). unfold lwhisker_unit_inv.
  rewrite !assoc. rewrite (lunitor_sect M y). rewrite id_left. reflexivity.
Qed.

Theorem lwhisker_unit_fully_faithful : fully_faithful (lwhisker_functor I).
Proof.
  intros y y'.
  exact (isequiv_adjointify _ lwhisker_unit_inv lwhisker_lwhisker_unit_inv
           lwhisker_unit_inv_lwhisker).
Defined.
```

L1 and L2 are data (`Defined` with a `(* data: ... *)` comment if written as
proofs); L5 is `Defined` because `fully_faithful` is data (the inverse on
morphisms), as `identity_fully_faithful` is. F2 is the same with
`rwhisker_functor (y : C)` (objects `tensor M x y`, morphisms `rwhisker M y f`),
`rwhisker_unit_inv g := runitor_inv M x · g · runitor M x'`, `runitor_nat`,
`runitor_retr`, `runitor_sect`; a scratch file proves
`rwhisker_unit_inv_rwhisker`, `rwhisker_rwhisker_unit_inv` and
`rwhisker_unit_fully_faithful` in the same way.

**Already in Quince.** `Categories/Monoidal.v`: `lwhisker`, `lwhisker_id`,
`lwhisker_comp`, `lunitor_nat`, `lunitor_sect`, `lunitor_retr`, and the
right-hand `runitor_nat`, `runitor_sect`, `runitor_retr`.
`Categories/MonoidalCoherence.v`: `cancel_iso_r`; `lwhisker_unit_faithful` and
`rwhisker_unit_faithful`, the faithful halves, which L5 supersedes as
statements but which `triangle_lunitor` and `triangle_runitor` use, so they
stay. `Categories/FullyFaithful.v`: `fully_faithful`. No whiskering functor
exists in `Categories/` (`git grep` for `whisker` with `functor`).

**Obstacles.** None.

**Split.** One session, one file.

- (c2): L1 to L5 (and F2's three lemmas) in a new
  `Categories/MonoidalWhiskerFF.v`, or appended to `MonoidalCoherence.v`
  after section 1. UniMath `Monoidal/Categories.v` lines 975, 982.

**Faults in the source.** None found.

**Checked against.** UniMath at `5ed6c6b7`, pp. 937, 947, 975, 982 (page
text). The Quince declarations named were found by `git grep` at `a2c0a23c`;
the statements typecheck at `f34319d0`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.

## Additive and abelian categories (a3)

A short section: UniMath's proof (`Limits/Kernels.v`, lines 469–502) is
complete and a session can follow it. The scratch file proves the Quince
form.

**Statements.**

- F1. UniMath `CategoryTheory/Limits/Kernels.v`, line 475,
  `KernelCompMonic_isKernel`, and line 494, `KernelCompMonic`: for
  `f : x → y` and a monic `m : y → z`, the arrow of a kernel of `f · m` is a
  kernel of `f`. Here as an equivalence of the two kernel properties of one
  arrow `i`, and its consequence for the record `Kernel`.

UniMath also shows that the comparison maps between a kernel of `f · m` and
one of `f` are isomorphisms (`KernelCompMonic1`, line 435;
`KernelCompMonic2`, line 452). In Quince that follows from F1 and
`iso_kernel`, and needs no statement.

**Lemmas in build order.** In a section with
`{C : PreCategory} (Z : ZeroObject C) {x y z : C} (f : hom x y) (m : hom y z) (hm : IsMonic m)`;
imports `Category Iso ZeroObject MonicEpi Kernel`. Proved in the scratch
file.

L1. A map vanishes after `f · m` exactly when it vanishes after `f`.

```coq
Lemma comp_monic_zero {w : C} (h : hom w x)
  : cat_comp h (cat_comp f m) = zero_arrow Z w z <-> cat_comp h f = zero_arrow Z w y.
Proof.
  split; intro p.
  - apply hm. exact ((assoc h f m)^ @ p @ (zero_arrow_comp_l Z m)^).
  - exact (assoc h f m @ ap (fun v => cat_comp v m) p @ zero_arrow_comp_l Z m).
Qed.
```

L2. F1.

```coq
Theorem iskernel_comp_monic {k : C} (i : hom k x)
  : IsKernel Z (cat_comp f m) i <-> IsKernel Z f i.
Proof.
  split; intros [p u]; split.
  - exact (fst (comp_monic_zero i) p).
  - intros w h q. exact (u w h (snd (comp_monic_zero h) q)).
  - exact (snd (comp_monic_zero i) p).
  - intros w h q. exact (u w h (fst (comp_monic_zero h) q)).
Qed.
```

L3. UniMath's `KernelCompMonic`, as data, with a test.

```coq
Definition kernel_comp_monic (K : Kernel Z (cat_comp f m)) : Kernel Z f
  := {| ker_ob := ker_ob K ; ker_arrow := ker_arrow K ;
        ker_is := fst (iskernel_comp_monic (ker_arrow K)) (ker_is K) |}.

Example kernel_comp_monic_arrow (K : Kernel Z (cat_comp f m))
  : ker_arrow (kernel_comp_monic K) = ker_arrow K := idpath.
```

**Already in Quince.** `Categories/Kernel.v`: `IsKernel` (a pair of the
vanishing equation and, for every `h` with `h · f = 0`, a contractible type
of factorisations), `Kernel`, `iso_kernel`. `Categories/ZeroObject.v`:
`zero_arrow_comp_l`. `Categories/MonicEpi.v`: `IsMonic`.

**Obstacles.** None.

**Split.** One session, one file: (a3), L1 to L3 in a new
`Categories/KernelCompMonic.v` (or at the end of `Kernel.v`). UniMath
`Limits/Kernels.v` lines 475, 494.

**Faults in the source.** None found.

**Checked against.** UniMath at `5ed6c6b7`, pp. 435, 452, 469, 475, 494
(page text). The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Additive and abelian categories (c2)

A short section: UniMath's constructions are complete; a scratch file proves
all three statements in Quince's form.

**Statements.**

- F1. UniMath `CategoryTheory/Limits/BinDirectSums.v`, line 607,
  `BinDirectSum_from_BinProduct`: in a preadditive category, a binary product
  `a × b` with projections `p₁`, `p₂` is a direct sum with injections
  `⟨1, 0⟩` and `⟨0, 1⟩`.
- F2. Line 854, `isTrivialDirectSum`, and line 863, `TrivialDirectSum`:
  `a` itself, with `i₁ = 1`, `i₂ = 0`, `p₁ = 1`, `p₂ = 0`, is a direct sum of
  `a` and a zero object.
- F3. The row's `A ⊕ 0 ≅ A`: for any direct sum `D` of `a` and a zero object,
  `p₁ : a ⊕ 0 → a` is an isomorphism with inverse `i₁`. UniMath has F2 only;
  F3 is added here, so that the isomorphism holds for every sum, including
  `ad_sum`'s.

Departure. UniMath's F1 takes a zero object `Z` and uses `ZeroArrow Z`; here
the zero morphisms are the units `pzero` of the hom-groups, so F1 needs no
zero object.

**Lemmas in build order.** In a section with the context of
`Categories/DirectSum.v`,
`{C : PreCategory} {padd} {pzero} {pneg} `{!IsPreadditive C padd pzero pneg}`.
`IsDirectSum` and `DirectSum` need `(padd := padd) (pzero := pzero)` written
out (without it, "Cannot infer the implicit parameter padd"). Imports
`Hierarchy`'s `Monoid` and `Category Iso BinProduct ZeroObject MonicEpi
Preadditive PreadditiveKernel DirectSum`. All proved in a scratch file.

L1. F1.

```coq
Lemma isdirectsum_binproduct {a b : C} (P : BinProduct a b)
  : IsDirectSum (padd := padd) (pzero := pzero) (bp_pair P (cat_id a) (pzero a b))
      (bp_pair P (pzero b a) (cat_id b)) (bp_pr1 P) (bp_pr2 P).
Proof.
  constructor.
  - exact (bp_pair_pr1 P _ _).
  - exact (bp_pair_pr2 P _ _).
  - exact (bp_pair_pr2 P _ _).
  - exact (bp_pair_pr1 P _ _).
  - apply (bp_unique P).
    + rewrite comp_add_r, !assoc', !bp_pair_pr1, id_right, id_left, comp_zero_l.
      exact (monoid_unit_r _).
    + rewrite comp_add_r, !assoc', !bp_pair_pr2, id_right, id_left, comp_zero_l.
      exact (monoid_unit_l _).
Qed.

Definition binproduct_direct_sum {a b : C} (P : BinProduct a b)
  : DirectSum (padd := padd) (pzero := pzero) a b
  := Build_DirectSum a b (bp_ob P) _ _ (bp_pr1 P) (bp_pr2 P) (isdirectsum_binproduct P).

Example binproduct_direct_sum_pr1 {a b : C} (P : BinProduct a b)
  : ds_pr1 (binproduct_direct_sum P) = bp_pr1 P := idpath.
```

L2. F2, with `(Z : ZeroObject C)` added to the context.

```coq
Lemma isdirectsum_zero_r (a : C)
  : IsDirectSum (padd := padd) (pzero := pzero) (cat_id a) (pzero (zero_ob Z) a) (cat_id a)
      (pzero a (zero_ob Z)).
Proof.
  constructor.
  - exact (id_left _).
  - exact (zero_to_unique Z _ _).
  - exact (id_left _).
  - exact (id_right _).
  - rewrite id_left, comp_zero_l. exact (monoid_unit_r _).
Qed.

Definition direct_sum_zero_r (a : C) : DirectSum (padd := padd) (pzero := pzero) a (zero_ob Z)
  := Build_DirectSum a (zero_ob Z) a _ _ _ _ (isdirectsum_zero_r a).

Example direct_sum_zero_r_ob (a : C) : ds_ob (direct_sum_zero_r a) = a := idpath.
```

L3. F3: `p₁ · i₁ = p₁ · i₁ + p₂ · i₂ = 1`, since `p₂ · i₂` factors through
the zero object.

```coq
Theorem ds_pr1_zero_isiso {a : C} (D : DirectSum (padd := padd) (pzero := pzero) a (zero_ob Z))
  : IsIso (ds_pr1 D).
Proof.
  refine (Build_IsIso C _ _ (ds_pr1 D) (ds_in1 D) _ (ds_id1 _ _ _ _ (ds_is D))).
  refine (_ @ ds_sum _ _ _ _ (ds_is D)). refine ((monoid_unit_r _)^ @ _). apply ap.
  exact ((zero_arrow_eq Z (ds_pr2 D) (ds_in2 D) @ zero_arrow_unit Z _ _)^).
Qed.

Definition iso_direct_sum_zero_r {a : C} (D : DirectSum (padd := padd) (pzero := pzero) a (zero_ob Z))
  : Iso (ds_ob D) a
  := Build_Iso C _ _ (ds_pr1 D) (ds_pr1_zero_isiso D).
```

**Already in Quince.** `Categories/DirectSum.v`: `IsDirectSum` (fields
`ds_id1`, `ds_id2`, `ds_zero12`, `ds_zero21`, `ds_sum`), `DirectSum`, and the
converse direction `isbinproduct_ds`, `ds_binproduct`.
`Categories/BinProduct.v`: `bp_pair`, `bp_pair_pr1`, `bp_pair_pr2`,
`bp_unique`. `Categories/Preadditive.v`: `comp_add_r`, `comp_zero_l`.
`Categories/PreadditiveKernel.v`: `zero_arrow_unit` (`zero_arrow Z a b = pzero a b`).
`Categories/ZeroObject.v`: `zero_to_unique`, `zero_arrow_eq`.

**Obstacles.** None.

**Split.** One session, one file: (c2), L1 to L3 in a new
`Categories/DirectSumCriteria.v`. UniMath `Limits/BinDirectSums.v` lines 607,
854, 863.

**Faults in the source.** None found.

**Checked against.** UniMath at `5ed6c6b7`, pp. 607, 854, 863 (page text).
The Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Additive and abelian categories (d2)

**Statements.** UniMath `CategoryTheory/Abelian.v` at `5ed6c6b7`, section
`abelian_factorization`. For `f : x → y` in an abelian category, let
`k : K → x` be a kernel of `f` and `q : y → Q` a cokernel of `f`; the
coimage `CoIm f` is a cokernel `c : x → CoIm f` of `k` (`CoImage`, line 1054)
and the image `Im f` a kernel `i : Im f → y` of `q` (`Image`, line 1058).
`f̄ : CoIm f → y` is the map with `c · f̄ = f` (`CoIm_ar`, line 1070); it
vanishes after `q` (`CoIm_to_Im_eq2`, line 1083), so it factors as
`f̄ = φ · i` (`CoIm_to_Im`, line 1093), and `f = c · φ · i`
(`CoIm_to_Im_eq`, line 1098).

- F1. Line 1115, `CoIm_to_Im_is_iso`: `φ : CoIm f → Im f` is an isomorphism.
  (The map row cites line 1114, which is the comment heading the lemma.)
- F2. Line 1305, `factorization1`: `f = (c · φ) · i`, an epimorphism followed
  by a monomorphism. Line 1336, `factorization2`: `f = c · (φ · i)`, the
  same with the iso on the other side.

Departures. (D1) UniMath's `AbelianPreCat` has no hom-groups; it builds
equalizers and coequalizers from kernels (lines 567–795) and proves F1 with
them. Quince's `Abelian` is additive, so the monic half below uses the
cokernel of one map where UniMath uses the coequalizer of two, and the
vanishing test `ismonic_vanish` in place of comparing two maps. (D2) The epi
half is obtained by duality, where UniMath repeats the argument with
equalizers (lines 1200–1278).

**Route.**

1. Define the coimage, image, `f̄` and `φ` from the chosen kernels and
   cokernels `ab_ker`, `ab_coker` (L1 to L4), and prove `f = c · φ · i` (L5).
   Since `c` is epi (`isepi_coker_arrow`) and `i` monic
   (`ismonic_ker_arrow`), `φ` is the only map with `c · φ · i = f` (L6).
2. The key step (L7), following the monic half of UniMath's proof
   (lines 1119–1199): let `g : w → CoIm f` with `g · f̄ = 0`. Take the cokernel
   `p : CoIm f → P` of `g`; then `f̄ = p · f''` for some `f''`. The composite
   `E = c · p` is epi; let `k'` be its kernel. Then `k' · f = k' · E · f'' = 0`,
   so `k'` factors through `k`, so `k' · c = 0`. `E` is a cokernel of `k'`
   (`ab_epi_cokernel`), so `c = E · t` for some `t`. Then `c · (p · t) = c`,
   and `c` is epi, so `p · t = 1`. Hence `g = g · p · t = 0`.
3. `f̄` is monic by L7 and `ismonic_vanish` (move between `zero_arrow` and
   `pzero` with `zero_arrow_unit`). Since `f̄ = φ · i` (`ker_beta`), `φ` is
   monic (`ismonic_cancel`) (L8).
4. Duality (L9, L10). In `opposite_abelian A`, the coimage of `f` is the image
   of `f` in `A` by definition (the test below is `idpath`), and the opposite
   comparison map is a map `CoIm f → Im f` of `A` satisfying L5's equation
   up to associativity; by L6 it equals `φ`. L8 in the opposite, transported
   along that path, says `φ` is epi.
5. `monic_epi_isiso` gives F1 (L11); F2 follows with `isepi_comp` and
   `isepi_iso` (L12).

**Lemmas in build order.** In a section with
`(A : Abelian) {x y : A} (f : hom x y)` and the local notations
`Z := ad_zero A`, `K := ab_ker A f`, `Q := ab_coker A f`. Imports `Hierarchy`'s
`Monoid Group` and `Category Iso ZeroObject MonicEpi Kernel Cokernel
Preadditive PreadditiveKernel Additive Abelian`. The names `image` and
`coimage` are not free: `Algebra/KernelImage.v` declares `image`; hence the
`ab_` prefix.

L1 to L4. Coimage, image, `f̄` (with `c · f̄ = f`, proved), its vanishing
after `q`, and `φ`.

```coq
Definition ab_coimage : Cokernel Z (ker_arrow K) := ab_coker A (ker_arrow K).
Definition ab_image : Kernel Z (coker_arrow Q) := ab_ker A (coker_arrow Q).

Definition coim_arrow : hom (coker_ob ab_coimage) y := coker_out ab_coimage f (ker_comp K).

Lemma coim_arrow_beta : cat_comp (coker_arrow ab_coimage) coim_arrow = f.
Proof. exact (coker_beta ab_coimage f (ker_comp K)). Qed.

Lemma coim_arrow_coker_zero
  : cat_comp coim_arrow (coker_arrow Q) = zero_arrow Z (coker_ob ab_coimage) (coker_ob Q).

Definition coim_to_im : hom (coker_ob ab_coimage) (ker_ob ab_image)
  := ker_in ab_image coim_arrow coim_arrow_coker_zero.
```

L5, L6. The factorisation and its uniqueness.

```coq
Lemma coim_to_im_factor
  : f = cat_comp (cat_comp (coker_arrow ab_coimage) coim_to_im) (ker_arrow ab_image).

Lemma coim_to_im_unique (u : hom (coker_ob ab_coimage) (ker_ob ab_image))
  : cat_comp (cat_comp (coker_arrow ab_coimage) u) (ker_arrow ab_image) = f -> u = coim_to_im.
```

L7. The key step.

```coq
Lemma coim_arrow_vanish {w : A} (g : hom w (coker_ob ab_coimage))
  : cat_comp g coim_arrow = zero_arrow Z w y -> g = zero_arrow Z w (coker_ob ab_coimage).
```

L8. `φ` monic.

```coq
Lemma ismonic_coim_to_im : IsMonic coim_to_im.
```

L9, L10. Outside the section: the duality path, and `φ` epi from it. The
first test shows the definitional duality; the `Check` below typechecks the
transport that L10 is.

```coq
Example ab_coimage_opposite (A : Abelian) {x y : A} (f : hom x y)
  : coker_ob (ab_coimage (opposite_abelian A) (x := y) (y := x) f) = ker_ob (ab_image A f)
  := idpath.

Lemma coim_to_im_opposite (A : Abelian) {x y : A} (f : hom x y)
  : coim_to_im (opposite_abelian A) (x := y) (y := x) f = coim_to_im A f.

Check (fun (A : Abelian) {x y : A} (f : hom x y) =>
  transport (fun u => @IsMonic (opposite A) _ _ u) (coim_to_im_opposite A f)
    (ismonic_coim_to_im (opposite_abelian A) (x := y) (y := x) f) : IsEpi (coim_to_im A f)).
```

L10 itself, as typechecked inside the section:

```coq
Lemma isepi_coim_to_im : IsEpi coim_to_im.
```

L11. F1, proved from L8 and L10.

```coq
Theorem coim_to_im_isiso : IsIso coim_to_im.
Proof. exact (monic_epi_isiso A coim_to_im ismonic_coim_to_im isepi_coim_to_im). Qed.

Definition coim_im_iso : Iso (coker_ob ab_coimage) (ker_ob ab_image)
  := Build_Iso _ _ _ coim_to_im coim_to_im_isiso.
```

L12. F2: the first factor is epi (proved); the second, `ker_arrow ab_image`,
is monic by `ismonic_ker_arrow`.

```coq
Theorem isepi_image_factor : IsEpi (cat_comp (coker_arrow ab_coimage) coim_to_im).
Proof.
  apply isepi_comp; [exact (isepi_coker_arrow Z _ ab_coimage) | exact (isepi_iso coim_im_iso)].
Qed.
```

In a scratch file L10 was an `Admitted` lemma inside the section, ahead
of L9. In the file to build, close the section after L8 and state L9, L10,
L11 and L12 after it with `A` and `f` explicit, in that order, since L10
uses L9.

**Already in Quince.** `Categories/Abelian.v`: `Abelian` with `ab_ker`,
`ab_coker`, `ab_monic_kernel` (a monic is a kernel of its chosen cokernel),
`ab_epi_cokernel` (an epi is a cokernel of its chosen kernel), `epi_cokernel`,
`monic_epi_isiso`, `opposite_abelian`. `Categories/Kernel.v`: `ker_in`,
`ker_beta`, `ker_unique`, `ker_comp`, `ismonic_ker_arrow`.
`Categories/Cokernel.v`: `coker_out`, `coker_beta`, `coker_unique`,
`coker_comp`, `isepi_coker_arrow`. `Categories/PreadditiveKernel.v`:
`ismonic_vanish`, `zero_arrow_unit`. `Categories/MonicEpi.v`:
`ismonic_cancel`, `isepi_comp`, `isepi_iso`. Quince has no image, coimage or
comparison map: `git grep -i` for `coim` and `image` in `theories/Categories`
finds prose in headers and no declaration, and map row (d) says the image
factorisation is not yet ported.

**Obstacles.** None classical. The duality step meets the opposite
category's composition in unification: `pitfalls.md`, Wild categories
(the entry on `cat_comp` over a `PreCategory`, "Unable to unify
cat_compm C"); give the opposite's instances by name as it says. L7 picks
the cokernel of `g` with `ab_coker`; no choice is involved, since cokernels
are chosen data of `Abelian`.

**Split.** One session.

- (d2): L1 to L12 in a new `Categories/AbelianImage.v`. UniMath `Abelian.v`
  lines 1054, 1058, 1070, 1083, 1093, 1098, 1115 (proof lines 1119–1278),
  1305, 1336.

**Faults in the source.** None in UniMath. Line 1114 is the comment above
the lemma, which starts at line 1115.

**Checked against.** UniMath at `5ed6c6b7`, pp. 567, 1054, 1058, 1070, 1083,
1093, 1098, 1114–1115, 1119, 1200, 1305, 1336 (page text). The Quince
declarations named were found by `git grep` at `a2c0a23c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Additive and abelian categories (e2)

**Statements.** UniMath at `5ed6c6b7`. For a span `a ←f− c −g→ b` with
pushout `i₁ : a → P`, `i₂ : b → P`, and a cospan `a −f→ c ←g− b` with
pullback `p₁ : P → a`, `p₂ : P → b`, in an abelian category:

- F1. `AbelianPushoutPullback.v`, line 75, `AbelianPushoutMonic2`: if `f` is
  monic, `i₂` is monic. Line 131, `AbelianPushoutMonic1`: if `g` is monic,
  `i₁` is monic (the same by symmetry).
- F2. Line 165, `AbelianPushoutMonicisPullback1`: if `f` is monic, the pushout
  square is a pullback square of `i₁`, `i₂`. Line 216, `...Pullback2`, the
  same for `g`.
- F3. Line 227, `AbelianPullbackEpi2`: if `f` is epi, `p₂` is epi. Line 281,
  `AbelianPullbackEpi1`, for `g`.
- F4. Line 316, `AbelianPullbackEpiisPushout1`: if `f` is epi, the pullback
  square is a pushout square of `p₁`, `p₂`. Line 364, `...Pushout2`, for `g`
  (outside the row's range 75–316).
- F5. `PseudoElements.v`, line 368, `PEq_isMonic'`: `f : c → d` is monic iff
  for all pseudo-elements `a`, `a'` of `c`, `a · f ≡ a' · f` implies
  `a ≡ a'`. A pseudo-element of `c` is a map `a : d₀ → c` (line 89), and
  `a ≡ a'` (`PEq`, line 102) is an object `Y` with epis `E₁ : Y → dom a'`,
  `E₂ : Y → dom a` and `E₁ · a' = E₂ · a`, untruncated.
- F6. `ShortExactSequences.v`, line 1007, `LeftShortExact_Equalizer`: for
  `f : x₁ → y`, `g : x₂ → y` and the equalizer `e : E → x₁ ⊕ x₂` of
  `π₁ · f` and `π₂ · g`, the sequence `0 → E −e→ x₁ ⊕ x₂ −(π₁ f − π₂ g)→ y` is
  left short exact (`LeftShortExact`, line 300: exact at `x₁ ⊕ x₂`, with `e`
  monic).

Departures. (D1) Quince has no pushouts; L1 defines `IsPushout` as a property
of a square, dual to `Equalizer`'s `IsPullback`, and the statements are for
any square with the property, where UniMath's are for a chosen `Pushout`
structure. (D2) F5's pseudo-equality becomes the record `PseudoEq` of
generalized elements with different domains; Quince's `Cover` is a different
notion (one epi and a lift) and does not serve. (D3) F6: Quince has no
record of left short exact sequences and its exactness is `Exact`'s
`IsExact` (the map into the kernel is epi), not UniMath's `isExact` (line 94,
the image is a kernel); F6 is stated as `IsMonic e * IsExact A e (pb_diff A f g)`,
with `pb_diff A f g = π₁ · f + π₂ · (−g)` in place of UniMath's
`π₁ · f − π₂ · g` (equal by `comp_neg_l`), and for any equalizer `e`.
(D4) The epi-and-pullback halves F3, F4 are the monic-and-pushout halves F1,
F2 in the opposite category, where UniMath reproves them.

**Route.**

1. Define `IsPushout` (L1). It is `IsPullback` in `opposite C` by definition,
   and conversely (both tests are `idpath`).
2. Generalise `AbelianPullback`'s `ispullback_pb` to any square: a square is a
   pullback of `f`, `g` iff `⟨p₁, p₂⟩` is a kernel of the difference
   `pb_diff A f g` (L2). Its instance at `opposite_abelian A` is: a square is a
   pushout iff `[i₁, i₂]` is a cokernel of `⟨f, −g⟩ : c → a ⊕ b` (L3, checked
   to be L2 at the opposite by a `Check` in a scratch file).
3. A monic is a kernel of any cokernel of it (L4): `ab_monic_kernel` gives it
   for the chosen cokernel, and `iso_cokernel` moves it to any other. L5 is L4
   in the opposite.
4. F1 (L6). `d = ⟨f, −g⟩` is monic, since `d · π₁ = f`. By L3 and L4, `d` is a
   kernel of `s = [i₁, i₂]`. Let `t · i₂ = 0`. Then `(t · ι₂) · s = 0`, so
   `t · ι₂ = u · d`; then `u · f = u · d · π₁ = t · ι₂ · π₁ = 0`, so `u = 0`,
   so `t · ι₂ = 0` and `t = t · ι₂ · π₂ = 0`. Conclude with `ismonic_vanish`.
5. F2 (L7). If `h · i₁ = k · i₂`, then `⟨h, −k⟩ · s = h i₁ − k i₂ = 0`
   (`ds_pair_copair`), so `⟨h, −k⟩ = u · d` for a unique `u`; projecting gives
   `u · f = h` and `u · g = k`. Uniqueness: `d` is monic.
6. F3, F4 (L8, L9): L6 and L7 at `opposite_abelian A`. The scratch file
   checks that these instances have exactly the types of L8 and L9, so each is
   a one-line proof.
7. F5 (L10 to L12). Pseudo-equality is reflexive by identities (L10's test).
   A map pseudo-equal to zero is zero, cancelling the epi `E₂` (L11). If `f`
   is monic, cancel `f` in `E₁ · a' · f = E₂ · a · f`. Conversely, if
   `g · f = 0` then `g · f ≡ 0 · f` with identity epis, so `g ≡ 0` and `g = 0`
   by L11; conclude with `ismonic_vanish`.
8. F6 (L13, L14). In a preadditive category an equalizer of `h`, `k` is a
   kernel of `h − k` (L13; `t · (h − k) = 0` iff `t h = t k` by `comp_add_l`,
   `comp_neg_l`, `sub_zero_path`). Then `e` is monic (`ismonic_equalizer`) and
   exact with `pb_diff` (`exact_iskernel`), after rewriting `pb_diff A f g`
   into `π₁ f − π₂ g` with `comp_neg_l`.

**Lemmas in build order.**

L1. Pushouts, and the two duality tests.

```coq
Definition IsPushout {C : PreCategory} {a b c P : C} (f : hom c a) (g : hom c b)
  (i1 : hom a P) (i2 : hom b P) : Type
  := (cat_comp f i1 = cat_comp g i2)
     * (forall (d : C) (h : hom a d) (k : hom b d), cat_comp f h = cat_comp g k
          -> Contr {u : hom P d & prod (cat_comp i1 u = h) (cat_comp i2 u = k)}).

Example ispushout_opposite {C : PreCategory} {a b c P : C} (f : hom c a) (g : hom c b)
  (i1 : hom a P) (i2 : hom b P)
  : IsPushout f g i1 i2 = IsPullback (C := opposite C) f g i1 i2 := idpath.

Example ispullback_opposite {C : PreCategory} {a b c P : C} (f : hom a c) (g : hom b c)
  (p1 : hom P a) (p2 : hom P b)
  : IsPullback f g p1 p2 = IsPushout (C := opposite C) f g p1 p2 := idpath.
```

L2 to L9 in a section with `(A : Abelian)` and local notations
`Z := ad_zero A`, `pneg := pa_neg A`, `S a b := ad_sum A a b`; imports
`Hierarchy`'s `Monoid Group` and `Category Iso ZeroObject MonicEpi Kernel
Cokernel Equalizer Preadditive PreadditiveKernel DirectSum Additive Abelian
AbelianPullback`.

L2, L3. Pullbacks as kernels, pushouts as cokernels.

```coq
Theorem ispullback_iskernel {a b c P : A} (f : hom a c) (g : hom b c) (p1 : hom P a) (p2 : hom P b)
  : IsPullback f g p1 p2 <-> IsKernel Z (pb_diff A f g) (ds_pair (S a b) p1 p2).

Theorem ispushout_iscokernel {a b c P : A} (f : hom c a) (g : hom c b) (i1 : hom a P) (i2 : hom b P)
  : IsPushout f g i1 i2 <-> IsCokernel Z (ds_pair (S a b) f (pneg c b g)) (ds_copair (S a b) i1 i2).
```

L4, L5. UniMath's `MonicToKernel'` and `EpiToCokernel'` (`Abelian.v`, lines
1360, 1366), as properties.

```coq
Lemma iskernel_monic_cokernel {a b q : A} (d : hom a b) (s : hom b q)
  : IsMonic d -> IsCokernel Z d s -> IsKernel Z s d.

Lemma iscokernel_epi_kernel {k a b : A} (s : hom a b) (d : hom k a)
  : IsEpi s -> IsKernel Z s d -> IsCokernel Z d s.
```

L6, L7. F1, F2.

```coq
Theorem ismonic_pushout_in2 {a b c P : A} (f : hom c a) (g : hom c b) (i1 : hom a P) (i2 : hom b P)
  : IsMonic f -> IsPushout f g i1 i2 -> IsMonic i2.

Theorem ispullback_pushout_monic {a b c P : A} (f : hom c a) (g : hom c b)
  (i1 : hom a P) (i2 : hom b P)
  : IsMonic f -> IsPushout f g i1 i2 -> IsPullback i1 i2 f g.
```

L8, L9. F3, F4, each `ismonic_pushout_in2 (opposite_abelian A) f g p1 p2` and
`ispullback_pushout_monic (opposite_abelian A) f g p1 p2` (typechecked in
that form).

```coq
Theorem isepi_pullback_pr2 {a b c P : A} (f : hom a c) (g : hom b c) (p1 : hom P a) (p2 : hom P b)
  : IsEpi f -> IsPullback f g p1 p2 -> IsEpi p2.

Theorem ispushout_pullback_epi {a b c P : A} (f : hom a c) (g : hom b c)
  (p1 : hom P a) (p2 : hom P b)
  : IsEpi f -> IsPullback f g p1 p2 -> IsPushout p1 p2 f g.
```

The `g`-sided forms (UniMath lines 131, 216, 281, 364) follow by swapping the
two legs; a session may state them, with the swap of a square as a lemma.

L10. Pseudo-equality, with reflexivity as its test (typechecked as written).

```coq
Record PseudoEq {C : PreCategory} {c d d' : C} (a : hom d c) (a' : hom d' c) := {
  pseq_ob : C ;
  pseq_epi1 : hom pseq_ob d' ;
  pseq_epi2 : hom pseq_ob d ;
  pseq_isepi1 : IsEpi pseq_epi1 ;
  pseq_isepi2 : IsEpi pseq_epi2 ;
  pseq_comm : cat_comp pseq_epi1 a' = cat_comp pseq_epi2 a }.

Definition pseudo_eq_refl {C : PreCategory} {c d : C} (a : hom d c) : PseudoEq a a
  := {| pseq_ob := d ; pseq_epi1 := cat_id d ; pseq_epi2 := cat_id d ;
        pseq_isepi1 := isepi_id d ; pseq_isepi2 := isepi_id d ; pseq_comm := idpath |}.
```

L11, L12. In a section with `(A : Abelian)`, `Z := ad_zero A`. F5 is L12.

```coq
Lemma pseudo_eq_zero {c d d' : A} (a : hom d c)
  : PseudoEq a (zero_arrow Z d' c) -> a = zero_arrow Z d c.

Theorem ismonic_pseudo_injective {c e : A} (f : hom c e)
  : IsMonic f <-> (forall (d d' : A) (a : hom d c) (a' : hom d' c),
                     PseudoEq (cat_comp a f) (cat_comp a' f) -> PseudoEq a a').
```

L13, L14. In a section with `(A : Abelian)`, `padd := pa_add A`, and the
notations above; L14 also imports `Exact` and `ShortExact`.

```coq
Lemma isequalizer_iskernel {a b E : A} (h k : hom a b) (e : hom E a)
  : IsEqualizer h k e <-> IsKernel Z (padd a b h (pneg a b k)) e.

Theorem exact_equalizer_diff {x1 x2 y E : A} (f : hom x1 y) (g : hom x2 y)
  (e : hom E (ds_ob (S x1 x2)))
  (he : IsEqualizer (cat_comp (ds_pr1 (S x1 x2)) f) (cat_comp (ds_pr2 (S x1 x2)) g) e)
  : IsMonic e * IsExact A e (pb_diff A f g).
```

L13 is UniMath's `AdditiveEqualizerToKernel_isKernel`, which
`ShortExactSequences.v` line 1004 uses; its defining file was not among the
stored copies, so its locator is not given here.

**Already in Quince.** `Categories/Equalizer.v`: `IsPullback`, `IsEqualizer`
(the model for L1). `Categories/AbelianPullback.v`: `pb_diff`
(`ds_copair (S a b) f (pneg b c g)`), `ispullback_pb` (L2 for the chosen
kernel; its proof is the model for L2), `isepi_pb_pr2` (F3 for the chosen
pullback only), `ds_pair_copair`, `comp_ds_copair`, `Cover`.
`Categories/DirectSum.v`: `ds_pair`, `ds_copair`, `ds_ext_to`,
`ds_pair_pr1`, `ds_pair_pr2`, `in1_ds_copair`, `in2_ds_copair`.
`Categories/Abelian.v`: `ab_monic_kernel`, `ab_epi_cokernel`,
`opposite_abelian`. `Categories/Cokernel.v`: `iso_cokernel`, `coker_beta`,
`opposite_kernel`. `Categories/PreadditiveKernel.v`: `ismonic_vanish`,
`isepi_vanish`, `sub_zero_path`, `zero_arrow_unit`.
`Categories/Preadditive.v`: `comp_add_l`, `comp_neg_l`.
`Categories/LimitMonic.v`: `ismonic_equalizer`. `Categories/ShortExact.v`:
`exact_iskernel` (a kernel is exact with its morphism).
`Categories/Exact.v`: `IsExact`, `ismonic_exact` (monic iff exact after
`0`, the analogue of UniMath's `PEq_isMonic`, line 353).
`Categories/MonicEpi.v`: `isepi_id`, `ismonic_cancel`. What the row needs
that Quince lacks: pushouts (`git grep -i pushout` in `theories/Categories`
finds only a header citation), L2 for an arbitrary square, L4, pseudo-equality,
and L13.

**Obstacles.** None classical; nothing is truncated, since UniMath's
`PEq_isMonic'` uses the untruncated `PEq`. The duality steps L3, L5, L8, L9
meet the opposite category's composition in unification (`pitfalls.md`,
Wild categories, the entry on `cat_comp` over a `PreCategory`); the scratch
file shows the instances typecheck when `A`'s objects and maps are passed
explicitly.

**Split.** Two sessions.

- (e2x1): L1 to L9. `IsPushout` (L1) in `Categories/Equalizer.v` beside
  `IsPullback`, or a new `Categories/Pushout.v`; L2 to L9 in a new
  `Categories/AbelianPushout.v`. UniMath `AbelianPushoutPullback.v` lines 75,
  131, 165, 216, 227, 281, 316, 364; `Abelian.v` lines 1360, 1366.
- (e2x2): L10 to L14. L10 to L12 in a new `Categories/PseudoElement.v`; L13,
  L14 in a new `Categories/AbelianEqualizer.v`. UniMath `PseudoElements.v`
  lines 89, 102, 368; `ShortExactSequences.v` lines 94, 300, 1007. Needs
  nothing from (e2x1).

**Faults in the source.** None in UniMath. `LeftShortExact_Equalizer`
builds a left short exact sequence from an equalizer (F6).

**Checked against.** UniMath at `5ed6c6b7`, pp. 75, 89, 94, 102, 131, 165,
216, 227, 281, 300, 316, 353, 364, 368, 1004, 1007, 1360, 1366 (page text).
The Quince declarations named were found by `git grep` at `a2c0a23c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Adjoint functor theorems (a2)

A short section: the proof is the dual of `Categories/Continuity`'s
`right_adjoint_preserves_limit`, and a full proof of L3 closed in the
scratch file in eight lines.

**Statements.**

- F1. Leinster, Theorem 6.3.1, p. 158: for an adjunction `F ⊣ G`, `F`
  preserves colimits (and `G` preserves limits, present). Leinster proves the
  limit half through representables and gets this half by duality.
- Preservation is Definition 5.3.1, p. 136, for limits; the same page says
  the terminology applies to colimits.

Departure: as in `Categories/Continuity`, preservation is over diagrams on
pregraphs, and colimits are cocones with contractible factorisations.

**Route.** Dual to `right_adjoint_preserves_limit`.

1. A cocone `K'` over `F ∘ D` with apex `y` transposes, leg by leg through
   `adj_right`, to a cocone over `D` with apex `G y` (L2, by `adj_right_pre`).
2. For a colimit cocone `K` with apex `c`, the factorisations of `F K`
   through `K'` correspond, along the inverse of `adj_hom_equiv`, to the
   factorisations of `K` through the transposed cocone (`adj_left_pre`,
   `adj_left_right`), and those are contractible (L3).

**Lemmas in build order.** L1 and L2 typecheck; L3 and L4 were proved in the
scratch file. L1 outside a section; L2 to L4 in a section with
`` `{Funext} {C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction F G) ``.

L1. Preserving colimits, for one diagram and for all (the test, the identity
functor, proved).

```coq
Definition PreservesColimit {J : PreGraph} {C D : PreCategory} (F : Functor C D)
  (Dg : Diagram J C) : Type
  := forall (c : C) (K : Cocone Dg c), IsColimCocone K -> IsColimCocone (map_cocone F K).

Definition PreservesColimits@{uo uh vo vh +} {C : PreCategory@{uo uh}} {D : PreCategory@{vo vh}}
  (F : Functor C D) : Type
  := forall (J : PreGraph@{uh uh}) (Dg : Diagram J C), PreservesColimit F Dg.

Example preservescolimits_identity (C : PreCategory) : PreservesColimits (functor_identity C)
  := fun J Dg c K h => h.
```

L2. The transposed cocone, legs `adj_right A (cocone_mor K v)`.

```coq
Definition adj_right_cocone {J : PreGraph} {Dg : Diagram J C} {y : D}
  (K : Cocone (map_diagram F Dg) y) : Cocone Dg (G y).
```

L3. F1 for one diagram; L4, for all.

```coq
Theorem left_adjoint_preserves_colimit {J : PreGraph} (Dg : Diagram J C)
  : PreservesColimit F Dg.

Corollary left_adjoint_preservescolimits : PreservesColimits F.
Proof. intros J Dg. exact (left_adjoint_preserves_colimit Dg). Qed.
```

**Already in Quince.** `Categories/Continuity`: `map_cone`, `PreservesLimit`,
`PreservesLimits`, `right_adjoint_preserves_limit`,
`right_adjoint_preserveslimits` (the model). `Categories/Chain`:
`map_diagram`, `map_cocone` and `IsOmegaCocontinuous`, colimit preservation
for chains only. `Categories/Diagram`: `Cocone`, `IsColimCocone`.
`Categories/AdjunctionMate`: `adj_left_pre`, `adj_right_pre`.
`Categories/Adjunction`: `adj_hom_equiv`, `adj_left_right`. Quince has no
general `PreservesColimit`. Going through `AdjunctionCompose`'s
`adjunction_opposite` instead would need cocones as cones of the opposite,
which Quince also lacks; the direct route is shorter.

**Obstacles.** None classical. Copy `PreservesLimits`' universe annotations
for `PreservesColimits` (`pitfalls.md`, Universes: diagnosis and sections).

**Split.** One session.

- (a2): L1 to L4 in `Categories/Cocontinuity.v`. Leinster, Definition 5.3.1,
  p. 136; Theorem 6.3.1, p. 158.

**Faults in the source.** None found.

**Checked against.** Leinster, *Basic Category Theory*, p. 158 (rendered
pages), p. 136 (page text). The Quince declarations named were found by `git
grep` at `a2c0a23c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Adjoint functor theorems (b2)

**Statements.** Following Leinster.

- F1. Definition 5.3.5, p. 138: `F : A → B` creates limits (of shape `I`) if,
  for every diagram `D : I → A` and every limit cone `(B → FD(I))_I` on
  `F ∘ D`, there is a unique cone `(A → D(I))_I` on `D` with `F(A) = B` and
  `F(p_I) = q_I`, and this cone is a limit cone.
- F2. Lemma A.2, first statement, p. 172: if `G : B → A` preserves limits,
  the projection `P_A : (A ⇒ G) → B` of (6.21), p. 161, creates limits, for
  each `A`. Leinster leaves the proof as Exercise A.5(b), p. 173.
- F3. Exercise A.5(a), p. 173: a diagram of shape `I` in `(A ⇒ G)` amounts to
  a diagram `E` in `B` with a cone on `G ∘ E` with vertex `A`. Quince has the
  direction it needs, `under_structure_cone`; F3 itself is not proposed.
- F4. Lemma 5.3.6, p. 139: if `B` has and `F` creates limits of shape `I`,
  then `A` has and `F` preserves them. The existence half is L7.

Departures, on purpose. (D1) In Quince's notation Leinster's `(A ⇒ G)` is
`under G d` for `G : C → D` and `d : D`, and `P_A` is `under_pr G d`. (D2)
F1 asks for equality of objects; Leinster's Remark 5.3.7, p. 139, calls this
the strict notion. L2 states it with a path `e : F a = b` and the legs
compared through `idtomor e`, and uniqueness as contractibility of the type of
lifts. Over `under_pr`, a path `under_pr G d a = c` can be contracted, so the
lifts become L3's `UnderLift`, a structure map `d → G c` with a cone over it.
(D3) The hypothesis is weakened: F2 assumes `G` preserves all limits; L6
assumes only `PreservesLimit G` of the one projected diagram, as
`Under`'s `under_limit` does, so it states more.

**Route.**

1. L1: a path of cones from paths of legs; the commuting field is a
   proposition because hom-types are sets. The name `path_cone` is taken by
   `SyntheticHomotopy/Cone`.
2. L3: the lift type of L2 at `under_pr G d` reassociates to
   `{(u, c', f) & {e : c' = c & …}}`; contract `(c'; e)` by path induction,
   and `idtomor idpath` is `cat_id`, removed by `id_left`.
3. L4, existence: given a limit cone `K` over `P` with apex `c`, build the
   `Limit` from `K` and apply `under_limit` with `pres`; its apex is
   `under_ob G f` for the factorisation `f` of `under_structure_cone`
   through `map_cone G K`, and its legs over `C` are `K`'s
   (`under_limit_cone_mor`, an `Example` that computes).
4. L4, uniqueness: for a lift `(f', K'')`, each leg of `K''` is a morphism
   under `d`, so `f' · G(K_v)` is the structure map of `Dg v` for every `v`;
   since `map_cone G K` is a limit, `f' = f` (`lim_unique`). The legs of `K''`
   are then determined by their components in `C` (`path_comma_mor`), and L1
   finishes.
5. L5: by L4 any lift equals the one of step 3, which is a limit by
   `islimcone_under`; transport.
6. L6: combine L3 to L5 into L2. L7 is the center of L2 at a chosen limit.

**Lemmas in build order.** L1 and L2 outside a section; L4 to L6 in a section
with
`` `{Funext} {C D : PreCategory} (G : Functor C D) (d : D) {J : PreGraph} (Dg : Diagram J (under G d)) (pres : PreservesLimit G (map_diagram (under_pr G d) Dg)) ``
and `Local Notation P := (map_diagram (under_pr G d) Dg)`.

L1. Paths of cones.

```coq
Lemma path_diagram_cone `{Funext} {J : PreGraph} {C : PreCategory} {Dg : Diagram J C} {c : C}
  (K K' : Cone Dg c) : (forall v, cone_mor K v = cone_mor K' v) -> K = K'.
```

L2. Strict creation, F1 with D2.

```coq
Definition CreatesLimit {J : PreGraph} {A B : PreCategory} (F : Functor A B) (Dg : Diagram J A)
  : Type
  := forall (b : B) (K : Cone (map_diagram F Dg) b), IsLimCone K ->
     {lift : Contr {a : A & {e : F a = b & {K' : Cone Dg a
               & forall v, fmor F (cone_mor K' v) = cat_comp (idtomor e) (cone_mor K v)}}}
      & IsLimCone (@center _ lift).2.2.1}.
```

L3. Lifts along `under_pr`, and the equivalence of step 2.

```coq
Definition UnderLift {C D : PreCategory} (G : Functor C D) (d : D) {J : PreGraph}
  (Dg : Diagram J (under G d)) {c : C} (K : Cone (map_diagram (under_pr G d) Dg) c) : Type
  := {f : hom d (G c) & {K' : Cone Dg (under_ob G f)
        & forall v, snd (cone_mor K' v).1 = cone_mor K v}}.

Lemma equiv_under_lift {C D : PreCategory} (G : Functor C D) (d : D) {J : PreGraph}
  (Dg : Diagram J (under G d)) {c : C} (K : Cone (map_diagram (under_pr G d) Dg) c)
  : {a : under G d & {e : under_pr G d a = c & {K' : Cone Dg a
       & forall v, fmor (under_pr G d) (cone_mor K' v) = cat_comp (idtomor e) (cone_mor K v)}}}
    <~> UnderLift G d Dg K.
```

L4. The lift is unique; L5, every lift is a limit.

```coq
Lemma contr_under_lift {c : C} (K : Cone P c) (hK : IsLimCone K) : Contr (UnderLift G d Dg K).

Lemma islimcone_under_lift {c : C} (K : Cone P c) (hK : IsLimCone K)
  (f : hom d (G c)) (K' : Cone Dg (under_ob G f))
  (e : forall v, snd (cone_mor K' v).1 = cone_mor K v)
  : IsLimCone K'.
```

L6. F2.

```coq
Theorem under_pr_creates_limit : CreatesLimit (under_pr G d) Dg.
```

L7. F4, the existence half (proved in a line).

```coq
Definition limit_of_creates_limit {J : PreGraph} {A B : PreCategory} {F : Functor A B}
  {Dg : Diagram J A} (cr : CreatesLimit F Dg) (L : Limit (map_diagram F Dg)) : Limit Dg
  := Build_Limit J A Dg _ _ (cr _ _ (lim_is L)).2.
```

Test: in a scratch file, `under_pr G d (under_ob G x.1) = c` holds by
`idpath` for `x : UnderLift G d Dg K`, so an `UnderLift` lies over `c` on the
nose. Tested by hand at `G` the identity functor, where `under G d` is the
coslice under `d`: the lifts of a product cone `c → c1, c → c2` are the maps
`d → c` whose composites are the two structure maps, and there is exactly one,
the pairing, as L4 says.

**Already in Quince.** `Categories/Under`: `under`, `under_ob`, `under_pr`
(Leinster's `P_A`), `under_mor`, `under_structure_cone`, `under_image_limit`,
`under_limit_cone`, `islimcone_under`, `under_limit` (a limit under `d` from
a preserved limit of the projection), `haslimits_under` (Lemma A.2's second
statement), `isreflection_isinitial`. `Categories/Comma`: `path_comma_mor`,
`comma_pr2`. `Categories/Diagram`: `Cone`, `IsLimCone`, `Limit`,
`lim_arrow`, `lim_arrow_comm`, `lim_unique`. `Categories/Continuity`:
`PreservesLimit`, `map_cone`. `Categories/Chain`: `map_diagram`.
`Categories/Category`: `idtomor`. Quince has no notion of creating limits
and no path lemma for cones; it also has no lemma that a cone isomorphic to a
limit cone is a limit, which F4's preservation half would need, so that half
is not proposed.

**Obstacles.** None classical. Objects of `under G d` are triples
`(tt; (c; f))`, so a path of objects is a pair of paths; state lifts as L3
and avoid transporting along a path of `under G d` objects. Reading a leg's
component as `snd (cone_mor K' v).1` keeps it definitionally equal to
`fmor (under_pr G d) (cone_mor K' v)`.

**Split.** One session.

- (b2): L1 and L2 in `Categories/CreatesLimit.v`, with L7; L3 to L6 in
  `Categories/UnderCreates.v`. Leinster, Definition 5.3.5, p. 138; Lemma
  5.3.6 and Remark 5.3.7, p. 139; (6.21), p. 161; Lemma A.2, p. 172;
  Exercise A.5, p. 173.

**Faults in the source.** None found. Lemma A.2's first statement has no
proof in the book (it is Exercise A.5(b)), so the route above is this hint's.

**Checked against.** Leinster, *Basic Category Theory*, pp. 138, 172
(rendered pages), pp. 139, 161, 173 (page text). The Quince declarations
named were found by `git grep` at `a2c0a23c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Wild categories (h3)

A short section: Coq-HoTT's lines 1035–1095 hold the whole content, and
every statement below was proved in a scratch file, most in one line.

**Statements.** Following Coq-HoTT at `fd312335`, `theories/Pointed/Core.v`.

- F1. `pointify`, line 1036: `pointify S := [S + Unit, inr tt]`. It is in the
  kernel and is used by name.
- F2. `is0functor_pointify`, lines 1038–1045: `pointify` acts on maps by
  `functor_sum f idmap`, pointed by `idpath`.
- F3. `equiv_pointify_map`, lines 1048–1067: `(pointify A ->* X) ≃ (A -> X)`,
  by precomposition with `inl`, under Funext. In the kernel; used by name.
- F4. `natequiv_pointify_r`, lines 1069–1076: F3 is natural in `X`, as a
  natural equivalence `opyon (pointify A) ⇒ opyon A ∘ pointed_type`.
- F5. `pHom`, lines 1081–1082: the hom-type of a pointed wild category,
  pointed by the zero morphism. `pfmap`, lines 1085–1095: a pointed
  1-functor between pointed categories with equivalences and morphism
  extensionality gives a pointed map `pHom a1 a2 ->* pHom (F a1) (F a2)`.

Departures. (D1) The instances are Quince's wild classes, not Coq-HoTT's
`WildCat` (a re-prove directory, `docs/standards/kernel.md`). (D2) Upstream
stops at naturality in `X`; the row asks for the adjunction, so L4 adds
naturality in `A` and L5 builds `WildAdjunction pointify pointed_type`. (D3)
Upstream's `path_hom` is Quince's `path_mor`.

**Route.**

1. L1 as F2.
2. L2: each 2-cell, identity and composite law is a pointed homotopy, built
   with `Build_pHomotopy` by cases on `S + Unit`: `ap inl` (or `reflexivity`)
   on the left summand, `reflexivity` on the base point and for the base-point
   coherence.
3. L3 and L4: both naturality squares commute by `reflexivity`.
4. L5: `Build_WildAdjunction` from F3, L4 and L3.
5. L6 and L7 as F5, with `fmap_zero_morphism` for the base point of `pfmap`.

**Lemmas in build order.** All proved in a scratch file, in a file that
imports `Pointed.Core` and opens `pointed_scope` and `wild_scope`; L3 to L5
under `` `{Funext} ``.

L1. `pointify` on maps; L2, a 1-functor `Type → pType` (proved in eleven
lines).

```coq
Global Instance is0functor_pointify : Is0Functor pointify
  := fun A B f => Build_pMap (functor_sum f idmap) idpath.

Global Instance is1functor_pointify : Is1Functor (A := Type) (B := pType) pointify.
```

L3. F4, F3 natural in `X`; L4, F3 natural in `A`; L5, the adjunction
`pointify ⊣ pointed_type`.

```coq
Lemma is1natural_pointify_r (A : Type)
  : Is1Natural (opyon (pointify A)) (opyon A o pointed_type)
      (fun X => equiv_fun (equiv_pointify_map A X)).
Proof. snapply Build_Is1Natural. intros X Y g f. reflexivity. Qed.

Lemma is1natural_pointify_l (X : pType)
  : Is1Natural (A := wild_op Type) (yon X o pointify)
      (Is0Functor0 := is0functor_yon_compose pointify X)
      (yon (pointed_type X)) (fun A => equiv_fun (equiv_pointify_map A X)).
Proof. snapply Build_Is1Natural. intros A A' h f. reflexivity. Qed.

Definition adjunction_pointify : WildAdjunction pointify pointed_type
  := Build_WildAdjunction _ _ pointify pointed_type _ _ _ _ _ _ _ _ _ _ _ _
       (fun A X => equiv_pointify_map A X) is1natural_pointify_l is1natural_pointify_r.
```

L6. F5, the pointed hom-types; L7, F5, `pfmap`.

```coq
Definition pHom {A : Type} `{IsPointedCat A} (a1 a2 : A) : pType
  := [hom a1 a2, zero_morphism a1 a2].

Definition pfmap {A B : Type} (F : A -> B)
  `{IsPointedCat A} `{IsPointedCat B} `{!HasEquivs B} `{!HasMorExt B}
  `{!Is0Functor F, !Is1Functor F, !IsPointedFunctor F} {a1 a2 : A}
  : pHom a1 a2 ->* pHom (F a1) (F a2)
  := Build_pMap (fmap F) (path_mor (fmap_zero_morphism F)).
```

Tests in a scratch file, all `idpath`:
`fmap pointify f (inl a) = inl (f a)`,
`equiv_adjunction adjunction_pointify A X f a = f (inl a)`, and
`pointed_type (pHom X Y) = (X ->* Y)` for `X Y : pType`.

**Already in Quince.** `Categories/WildPType`: `hom_ptype`, `is1cat_ptype`,
`ispointedcat_ptype`, `is0functor_pointed_type`, `is1functor_pointed_type`.
`Categories/WildPTypeEquiv`: `hasequivs_ptype`, `hasmorext_ptype`.
`Categories/WildUniverse`: `hom_type`, `hasmorext_type`. `Categories/WildAdjoint`:
`WildAdjunction`, `is0functor_yon_compose`. `Categories/WildYoneda`: `opyon`,
`yon`. `Categories/WildNatTrans`: `Is1Natural`, `Build_Is1Natural`.
`Categories/WildPointed`: `IsPointedCat`, `zero_morphism`,
`IsPointedFunctor`, `fmap_zero_morphism`. `Categories/WildStrong`:
`HasMorExt`, `path_mor`. `git grep pointify` at `f34319d0` finds no Quince
declaration; `SyntheticHomotopy/Bouquet` cites `equiv_pointify_map` only.

**Obstacles.** None. Write pointed maps as `X ->* Y` and homotopies with
`Build_pHomotopy`, not `$->` and `$==` (`pitfalls.md`, Wild categories: the
`pointed_reduce` entry).

**Split.** One session.

- (h3): L1 to L7 in `Categories/WildPointify.v`. Coq-HoTT `Pointed/Core`,
  lines 1035–1095.

**Faults in the source.** None found.

**Checked against.** Coq-HoTT at `fd312335`. The Quince declarations named
were found by `git grep` at `a2c0a23c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## The precategory of precategories and the exponential laws (b)

A short section: the HoTT Book's proof of Lemma 9.9.2 is complete and a
session can follow it. What follows is the statement, the one definition
Quince lacks, and the typechecked forms.

**Statements.** Following the HoTT Book, stored build
`first-edition-82-g578b85c`.

- F1. Lemma 9.9.2, p. 332: if `A`, `B`, `C` are precategories and
  `H : A → B` is essentially surjective and full, then
  `(– ∘ H) : C^B → C^A` is fully faithful. Its proof, p. 332–333, shows the
  type (9.9.3), p. 332,
  `Σ (g : hom_C(Fb, Gb)), Π (a : A), Π (f : Ha ≅ b), γ_a = G f^{-1} ∘ g ∘ F f`,
  contractible for each `b`, and builds the preimage `δ` from it.
- The definitions it uses are on other pages. Definition 9.4.3, p. 318: `F`
  is full if each `F_{a,b} : hom_A(a, b) → hom_B(Fa, Fb)` is surjective (the
  book's surjective: each fibre merely inhabited). Definition 9.4.6, p. 319:
  essentially surjective, for each `b` there merely exists `a` with
  `Fa ≅ b`.
- Lemma 9.9.1, p. 332, faithfulness, is Quince's `pre_whisker_faithful`.

Departure: (D1) in diagrammatic order (9.9.3)'s equation is
`γ_a = cat_comp (F f) (cat_comp g (G f^{-1}))`. (D2) The book's `H` is `K` in
the Rocq statements, since the section's `` `{Funext} `` is named `H`. The page
and numbering agree with the row's first-edition citation.

**Route.** The book's, p. 332–333.

1. (9.9.3) is contractible, by truncation elimination on essential
   surjectivity and then on fullness (L3).
2. Its centers form a natural transformation `δ` (L4); naturality again
   eliminates both truncations.
3. `δ ∘ H = γ` (L5), from the center's equation at `1 : Ha ≅ Ha`.
4. With Lemma 9.9.1, the action of precomposition on morphisms has
   contractible fibres (L6, by `isequiv_contr_map`): inhabited by step 3, a
   proposition by `pre_whisker_faithful` and `ishset_nattrans`.

**Lemmas in build order.** L2 to L5 in a section with
`` `{Funext} {A B C : PreCategory} (K : Functor A B) (HE : essentially_surjective K) (HF : full K) {F G : Functor B C} (gamma : NatTrans (functor_compose K F) (functor_compose K G)) ``;
`HE` and `HF` do not occur in L3 to L5's statements, so give them as
arguments of each lemma or let the proofs use them, or they are dropped at
`End`. L4 is data and ends in `Defined`.

L1. Full functors (the instance and both tests proved in a scratch file).

```coq
Definition full {C D : PreCategory} (F : Functor C D) : Type
  := forall (a b : C) (g : hom (F a) (F b)), merely {f : hom a b & fmor F f = g}.

Global Instance ishprop_full `{Funext} {C D : PreCategory} (F : Functor C D) : IsHProp (full F).

Example identity_full (C : PreCategory) : full (functor_identity C)
  := fun a b g => tr (g; idpath).

Lemma fully_faithful_full {C D : PreCategory} (F : Functor C D) (FF : fully_faithful F) : full F.
Proof. intros a b g. exact (tr (ff_inv FF g; fmor_ff_inv FF g)). Qed.
```

L2 and L3. The type (9.9.3) and its contractibility.

```coq
Definition precompose_component_type (b : B) : Type
  := {g : hom (F b) (G b) & forall (a : A) (f : Iso (K a) b),
        gamma a = cat_comp (fmor F (iso_mor f)) (cat_comp g (fmor G (iso_inv (iso_is_iso f))))}.

Lemma contr_precompose_component (b : B) : Contr (precompose_component_type b).
```

L4 and L5. The preimage `δ` and `δ ∘ H = γ`.

```coq
Definition precompose_lift : NatTrans F G.

Lemma pre_whisker_precompose_lift : pre_whisker K precompose_lift = gamma.
```

L6. F1.

```coq
Theorem pre_whisker_fully_faithful `{Funext} {A B C : PreCategory} (K : Functor A B)
  (HE : essentially_surjective K) (HF : full K)
  : fully_faithful (functor_precompose C K).
```

Test in a scratch file: `functor_precompose`'s action on a transformation
`T` has components `T (K a)` by `idpath`, so L6's `fmor` is `pre_whisker`.
Tested by hand against a non-example: the functor from the discrete
two-object category onto the one-object category is essentially surjective
but not full (no morphism between the two objects), and precomposition with
it, `f ↦ (f, f)`, misses the pairs `(f, f')` with `f ≠ f'`; so fullness is
needed.

**Already in Quince.** `Categories/FullyFaithful`: `fully_faithful`,
`essentially_surjective`, `ff_inv`, `fmor_ff_inv`, `functor_on_iso`.
`Categories/FunctorComposeFunctor`: `pre_whisker_faithful` (Lemma 9.9.1, as
injectivity of `pre_whisker`). `Categories/FunctorPointwise`:
`functor_precompose`. `Categories/NaturalTransformation`: `pre_whisker`,
`path_nattrans`, `ishset_nattrans`. `Categories/Iso`: `Iso`, `IsIso`,
`iso_inverse`, `iso_comp`. Quince lacks a predicate for full functors; `full`
occurs at `f34319d0` only as `Local Notation` in four `Differential/` files,
so the name is free.

**Obstacles.** None classical; the proof is choice-free by design.
`Contr` is a proposition under Funext, which licenses the truncation
eliminations of step L3.

**Split.** One session.

- (b): L1 to L6 in `Categories/PrecomposeFull.v`. HoTT Book Definitions 9.4.3
  (p. 318) and 9.4.6 (p. 319); Lemmas 9.9.1 and 9.9.2 and (9.9.3), p. 332;
  the proof continues on p. 333.

**Faults in the source.** None found. In the proof, `GHk^{-1}` means the
inverse of the isomorphism `GHk`; `k` itself need not be invertible.

**Checked against.** The HoTT Book, p. 332 (rendered pages), pp. 318–319,
333 (page text). The Quince declarations named were found by `git grep` at
`a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Adjunctions (b4)

A short section: the row's content is nearly present. `Categories/Reflection`'s
`reflection_of_adjunction` gives, for every adjunction, `IsReflection` of the
unit, the contractibility of the factorisations through it, which is stronger
than the row's "a proposition". What remains is Coq-HoTT's hom-form statement
and the propositionality of `IsReflection`, all proved in one or two lines.

**Statements.** Following Coq-HoTT at `fd312335`,
`theories/Categories/Adjoint/HomCoercions.v`.

- F1. `adjunction_unit__of__adjunction_hom_helper`, lines 100–115: for a
  hom-set adjunction `A`, `c : C`, `d : D` and `f : c → G d`, the type
  `{g : F c → d & G g ∘ A(c, F c)(1) = f}` is a proposition.
- F2. `adjunction_unit__of__adjunction_hom`, lines 126–141 (context, not
  the row): the unit `c ↦ A(c, F c)(1)` with that universal property; Quince
  has it as `adjunction_of_adjunction_hom` with `reflection_of_adjunction`.

Departure: Coq-HoTT's `AdjunctionHom` is a natural isomorphism into
`set_cat`; Quince's is `Categories/AdjunctionHom`'s record with elementwise
naturality.

**Route.**

1. L1 is `reflection_of_adjunction`.
2. L2: `adjunction_of_adjunction_hom P` has unit
   `adjhom_equiv P c (F c) (cat_id (F c))` definitionally
   (`adjunction_of_adjunction_hom_unit`), so L1 at it gives contractibility,
   and a contractible type is a proposition. This is F1.
3. L3 by instance search.

**Lemmas in build order.** All proved in a scratch file, in a section with
`{C D : PreCategory} {F : Functor C D} {G : Functor D C}`. L1: the
factorisations of `f : c → G d` through the unit are contractible. L2: F1, in
the hom-set form. L3: `IsReflection` is a proposition.

```coq
Lemma contr_adjunction_unit_factor (A : Adjunction F G) (c : C) (d : D) (f : hom c (G d))
  : Contr {g : hom (F c) d & cat_comp (adj_unit A c) (fmor G g) = f}.
Proof. exact (refl_is (reflection_of_adjunction A c) d f). Qed.

Lemma ishprop_adjunction_hom_unit_factor (P : AdjunctionHom F G) (c : C) (d : D)
  (f : hom c (G d))
  : IsHProp {g : hom (F c) d & cat_comp (adjhom_equiv P c (F c) (cat_id (F c))) (fmor G g) = f}.
Proof.
  pose proof (contr_adjunction_unit_factor (adjunction_of_adjunction_hom P) c d f). exact _.
Qed.

Lemma ishprop_isreflection `{Funext} {c : C} {d : D} (eta : hom c (G d))
  : IsHProp (IsReflection G eta).
Proof. unfold IsReflection. exact _. Qed.
```

**Already in Quince.** `Categories/Reflection`: `IsReflection`, `Reflection`,
`reflection_of_adjunction`, `reflections_adjunction`.
`Categories/AdjunctionHom`: `AdjunctionHom`, `adjunction_of_adjunction_hom`,
`adjunction_of_adjunction_hom_unit`, `equiv_adjunction_hom`, `adjhom_pre`,
`adjhom_post` (Coq-HoTT's `adjunction_naturality'` and
`adjunction_naturality`). Its header records that Coq-HoTT goes through the
unit and its universal property and Quince goes straight to the unit-counit
form, which is why the row looked absent.

**Obstacles.** None.

**Split.** One session, or fold into `Categories/AdjunctionHom.v`.

- (b4): L1 to L3. Coq-HoTT `Categories/Adjoint/HomCoercions.v`, lines
  100–115.

**Faults in the source.** None found.

**Checked against.** Coq-HoTT at `fd312335`. The Quince declarations named
were found by `git grep` at `a2c0a23c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Pseudofunctors (c2)

**Statements.** The row cites no work, and none was read; the statement is
written here. For a set-valued functor `X : C → Set`:

- F1. The discrete pseudofunctor of `X`: its fibre over `c` is the discrete
  precategory of the set `X c`, over `f` the functor of the map `X f`, its
  comparison isomorphisms the paths `X(f ; g) x = X g (X f x)` and
  `X(1) x = x`.
- F2. The category of elements of `X` is isomorphic, as a precategory, to the
  Grothendieck construction of F1; the comparison is the identity on objects
  `(c, x)` and on morphisms `(f, p : X f x = y)`.
- F3. Under Univalence the two are equal (from F2 by
  `CategoryEquality`'s `equiv_catiso_path`).

Coq-HoTT has `Categories.Grothendieck.ToSet`, from memory, which builds the
category of elements of a set-valued functor directly; it was not fetched and
does not, as far as recalled, prove F2.

**Route.**

1. L1: a map of sets is a functor of discrete precategories, acting on paths
   by `ap`.
2. L2: transformations between functors into a discrete precategory of a set
   form a proposition: components are paths in a set.
3. L3: objectwise paths give an isomorphism in the functor precategory, with
   the inverse paths; every equation is in a proposition by L2.
4. L4: F1, with every coherence law closed by L2.
5. L5: the comparison functor. The morphisms of both sides are the same
   Σ-type: a fibre morphism over `f` in the discrete fibre is a path
   `X f x = y`. The identity law holds by `reflexivity`; the composition law
   by `path_sigma'` with `idpath` on the base.
6. L6: on objects the comparison is `issig_grothob`'s map, on morphisms the
   identity up to η; both are equivalences with `idpath` round trips. L7 is
   F3.

**Lemmas in build order.** All proved in a scratch file (about 80 lines);
L2 to L6 in a section with `` `{Funext} `` and, from L4,
`{C : PreCategory} (X : Functor C hset_precategory)`.

L1. A map of sets as a functor of discrete precategories.

```coq
Definition functor_discrete {X Y : Type} `{IsHSet X} `{IsHSet Y} (f : X -> Y)
  : Functor (discrete_precategory X) (discrete_precategory Y)
  := Build_Functor (discrete_precategory X) (discrete_precategory Y) f (fun a b p => ap f p)
       (fun a => idpath) (fun a b c p q => ap_pp f p q).
```

L2. Transformations into a discrete precategory form a proposition; L3,
objectwise paths give an isomorphism of functors.

```coq
Global Instance ishprop_nattrans_discrete {A : PreCategory} {Y : Type} `{IsHSet Y}
  (F G : Functor A (discrete_precategory Y)) : IsHProp (NatTrans F G).

Definition iso_discrete_functors {A : PreCategory} {Y : Type} `{IsHSet Y}
  (F G : Functor A (discrete_precategory Y)) (p : forall a, F a = G a)
  : @Iso (functor_precategory A (discrete_precategory Y)) F G.
```

L4. F1; L5, the comparison functor; L6, F2.

```coq
Definition pseudofunctor_discrete : Pseudofunctor C.

Definition elements_to_grothendieck
  : Functor (elements X) (grothendieck pseudofunctor_discrete).

Theorem catiso_elements_grothendieck
  : Catiso (elements X) (grothendieck pseudofunctor_discrete).
```

L7. F3, after the section.

```coq
Definition path_elements_grothendieck `{Univalence} {C : PreCategory}
  (X : Functor C hset_precategory)
  : elements X = grothendieck (pseudofunctor_discrete X)
  := equiv_catiso_path _ _ (catiso_elements_grothendieck X).
```

L4's comparison isomorphisms must be given with both functors named,
`iso_discrete_functors (functor_discrete (fmor X (cat_comp f g))) (functor_compose (functor_discrete (fmor X f)) (functor_discrete (fmor X g))) (fun x => ap10 (fmor_comp X f g) x)`:
with `_ _ (ap10 (fmor_comp X f g))` the composite in `hset_precategory`
does not unify (`pitfalls.md`, Wild categories: the `cat_comp` over a
`PreCategory` entry).

Tests in a scratch file, all `idpath`: `functor_discrete f x = f x`;
`pf_mor pseudofunctor_discrete f x = fmor X f x`;
`(fmor elements_to_grothendieck f).1 = f.1`; and
`gr_x (catiso_elements_grothendieck ((c; x) : elements X)) = x`.

**Already in Quince.** `Categories/Elements`: `Element`, `elements`,
`path_elem_mor`. `Categories/Pseudofunctor`: `Pseudofunctor`.
`Categories/Grothendieck`: `GrothOb`, `issig_grothob`, `GrothMor`, `gr_comp`,
`gr_id`. `Categories/GrothendieckLaws`: `grothendieck`, `grothendieck_pr1`;
its header says the comparison with `Elements` is not proved, which is the
row. `Categories/StrictCategory`: `discrete_precategory` (the groupoid
precategory of a set, `GroupoidCategory`'s `groupoid_precategory`).
`Categories/CategoryIso`: `Catiso`. `Categories/CategoryEquality`:
`equiv_catiso_path`. `Categories/PseudofunctorCat`: `pseudofunctor_of_functor`,
an alternative route through a functor `Set → Cat` that would need a
precategory of discrete precategories; the direct route is shorter. The name
`discrete_functor` is taken (`Topology/TopAdjunction`), hence
`functor_discrete`.

**Obstacles.** None classical. The pseudofunctor needs `Funext` (as every
`Pseudofunctor` does); F3 needs `Univalence`.

**Split.** One session.

- (c2): L1 to L7 in `Categories/ElementsGrothendieck.v`. No source locator;
  the statement is written here.

**Faults in the source.** None; the row cites no work.

**Checked against.** The Quince declarations named were found by `git grep`
at `a2c0a23c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.
