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
