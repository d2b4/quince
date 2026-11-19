# Hints: 3. Order theory and domains

Hints for the absent original nodes of section 3 of the [concept
map](../concept-map/03-order-theory.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs `Admitted`
unless a proof is shown, against Quince `f34319d0`.

The rows follow the HoTT Book, first edition (printed page = PDF page − 12
in the runner library's copy), and de Jong, *Domain Theory in Constructive
and Predicative Univalent Foundations*, arXiv 2301.12405v8 (printed page =
PDF page − 7).

## Scott topology, way-below, bases (b)

**Statements.** de Jong, arXiv 2301.12405v8. A *small basis* for a
`V`-dcpo `D` is a map `β : B → D` with `B : V` such that for every `x` the
family `↡_β x := Σ_{b:B} (β b ≪ x) → D` is directed with supremum `x`,
and each `β b ≪ x` is `V`-small (Definition 4.7.1, p. 93). `D` is
*locally small* when every `x ⊑ y` is `V`-small (Definition 3.2.12,
p. 55).

- F1 (Proposition 4.7.5, p. 94). A dcpo with a small basis is locally
  small, and its way-below relation has small values. The proof cites
  Lemma 4.7.4 (p. 94: `x ⊑ y` iff `∀ b. β b ≪ x → β b ≪ y`) and
  Proposition 4.4.13 (p. 90: a structurally continuous dcpo is locally
  small iff its way-below is small-valued).
- F2 (Lemma 4.7.9, p. 95). Given `x : D`, maps `β : B → D` and
  `σ : I → Σ_{b:B} (β b ≪ x)` with `I : V`: if `↡_β x ∘ σ` is directed
  with supremum `x`, then `↡_β x` is directed with supremum `x`.
- F3 (Theorem 4.7.10, p. 95). If `s : D → E`, `r : E → D` are Scott
  continuous with `r ∘ s = id` (a Scott continuous retract, Definition
  3.3.14, p. 59) and `β : B → E` is a small basis for `E`, then `r ∘ β` is
  a small basis for `D`. Its proof uses Lemma 3.3.15 (p. 59: local
  smallness passes to retracts, through `x ⊑ y ⇔ s x ⊑ s y`), Theorem
  4.4.12 (p. 89), Proposition 4.4.13 (p. 90) and Lemma 4.2.15 (p. 84:
  `y ≪ s x` implies `r y ≪ x`).
- F4 (Proposition 4.7.11, p. 96). If `D` has an unspecified small basis
  and `E` is locally small, the exponential `E^D` is locally small.

Quince's form. A `dcpo_basis X` (`DCPOBasis.v`) is de Jong's small basis
read through universes: `basis_wb B b x` is the small copy of
`B b ≪ x` that Definition 4.7.1 (ii) asks for, and the index type of
`directed_set_from_basis` must fit the dcpo's index universe. So "small"
below means `IsSmall@{v _}` with `v` the index universe, the third
universe of `DCPO@{u u0 v u2 u3 t}` (carrier `u`, order `t`). Quince has no
notion of local smallness for dcpos; L0 adds it. (`Hierarchy/Smallness`'s
`IsLocallySmall n X` is a different notion, about identity types.)

**Route.**

1. Make the small copies explicit. `basis_le B x y := ∀ b, basis_wb b x →
   basis_wb b y` is equivalent to `x ⊑ y` (Lemma 4.7.4, which Quince has
   as `dcpo_basis_le_via_approximation` with the large `≪`; transport
   along `basis_wb_equiv`). `x ≪ y` is equivalent to
   `∃ b. basis_wb b y × basis_le x (B b)` (Lemma 4.4.8 for the family
   `↡_β y`, then step 1's equivalence). Both right-hand sides live in the
   basis's universe, which is F1.
2. F2: `x` is an upper bound of `↡_β x` by `way_below_le`. For leastness,
   an upper bound of `↡_β x` bounds the subfamily, whose supremum is `x`.
   For directedness, `β b₁ ≪ x = ⊔(↡_β x ∘ σ)` gives `i₁` with
   `β b₁ ⊑ β(σ i₁)₁`; likewise `i₂`; directedness of the subfamily gives
   `i` above both. To use `≪`, build the subfamily as a `DirectedSet` and
   identify its `dcpo_lub` with `x` by `eq_lub`.
3. F3, the retract. First `s x ⊑ s y ⇔ x ⊑ y` (apply `r`, use
   `r ∘ s = id`) and Lemma 4.2.15 (given `D'` with `x ⊑ ⊔D'`, Scott
   continuity of `s` puts `s x` below `⊔ s∘D'`, so `y ⊑ s(D' i)` for
   some `i`; apply `r`). The small copy of `r(B b) ≪ x` is
   `retract_wb b x := ∃ c. basis_wb c (s x) × basis_le (s(r(B b))) (s(r(B c)))`:
   forward, `x = r(⊔ ↡_β (s x)) = ⊔ r(B c)` by Scott continuity of `r`, so
   `r(B b) ⊑ r(B c)` for some `c`, and step 3's first equivalence makes
   that small; backward, Lemma 4.2.15 gives `r(B c) ≪ x`. Then the laws
   by F2 with `σ` the identity on `B`, mapping `basis_wb c (s x)` to
   `retract_wb c x` by Lemma 4.2.15; the subfamily `r ∘ ↡_β(s x)` is
   directed with supremum `r(s x) = x` by `is_scott_continuous_lub`.
   This route builds `retract_wb` directly, in place of the source's
   passage through Theorem 4.4.12 and Proposition 4.4.13.
4. F4: `f ⊑ g` in `funspace_dcpo X Y` iff `∀ b. f (B b) ⊑ g (B b)`
   (`scm_le_on_basis`), a product over the small `B` of small types. Π
   closure of `IsSmall` (L10) is not in Quince. The hypothesis
   `merely (dcpo_basis X)` is eliminated into `IsSmall`, a proposition
   under `Univalence` (`ishprop_issmall`).

**Lemmas in build order.**

L0. Local smallness of a dcpo (de Jong, Definition 3.2.12).

```coq
Definition is_locally_small_dcpo@{u u0 v u2 u3 t w +} `{Funext}
  (X : DCPO@{u u0 v u2 u3 t}) : Type
  := forall x y : X, IsSmall@{v w} (x ⊑ y).
```

L1. `x ⊑ y` iff every basis element way-below `x` is way-below `y`, small form (Lemma 4.7.4).

```coq
Definition basis_le (x y : X) : Type
  := forall b : B, basis_wb B b x -> basis_wb B b y.
Lemma basis_le_equiv (x y : X) : basis_le x y <~> (x ⊑ y).
```

L2. `x ≪ y` iff `x ⊑ β b` for some `β b ≪ y`, small form (Lemma 4.4.8 for `↡_β y`).

```coq
Definition basis_way_below (x y : X) : Type
  := merely { b : B & basis_wb B b y * basis_le x (B b) }.
Lemma basis_way_below_equiv (x y : X) : basis_way_below x y <~> (x ≪ y).
```

L3, L4. F1 (Proposition 4.7.5). Both proofs are one line, shown; they
typecheck with L1 and L2 admitted.

```coq
Section Small.
  Universes u u0 v u2 u3 t w.
  Context `{Funext} {X : DCPO@{u u0 v u2 u3 t}} (B : dcpo_basis X).

  Lemma dcpo_basis_locally_small : is_locally_small_dcpo X.
  Proof.
    intros x y. exact (Build_IsSmall _ (basis_le B x y) (basis_le_equiv B x y)).
  Qed.

  Lemma dcpo_basis_way_below_small (x y : X) : IsSmall@{v w} (x ≪ y).
  Proof.
    exact (Build_IsSmall _ (basis_way_below B x y) (basis_way_below_equiv B x y)).
  Qed.
End Small.
```

L5. F2 (Lemma 4.7.9), over basis data without the laws.

```coq
Lemma basis_below_cofinal `{Funext} {X : DCPO} (B : dcpo_basis_data X) (x : X)
  {I : Type} (s : I -> basis_below_element B x)
  (hd : is_directed (dcpo_rel X) (fun i => basis_below_map B x (s i)))
  (hl : is_least_upperbound (dcpo_rel X) (fun i => basis_below_map B x (s i)) x)
  : is_directed (dcpo_rel X) (basis_below_map B x)
    * is_least_upperbound (dcpo_rel X) (basis_below_map B x) x.
```

L6, L7. A retract reflects the order (Lemma 3.3.15's equivalence) and
carries way-below back (Lemma 4.2.15). Section context:
`` `{Funext} {X Y : DCPO} (s : ScottContinuousMap X Y) (r : ScottContinuousMap Y X) (hsr : forall x, r (s x) = x) ``.

```coq
Lemma retract_le_equiv (x y : X) : (s x ⊑ s y) <~> (x ⊑ y).
Lemma retract_way_below {x : X} {y : Y} (p : y ≪ s x) : r y ≪ x.
```

L8. The small copy of `r(β b) ≪ x`; with `(B : dcpo_basis Y)` added to the context.

```coq
Definition retract_wb (b : B) (x : X) : Type
  := merely { c : B & basis_wb B c (s x) * basis_le B (s (r (B b))) (s (r (B c))) }.
Lemma retract_wb_equiv (b : B) (x : X) : retract_wb b x <~> (r (B b) ≪ x).
Definition retract_basis_data : dcpo_basis_data X
  := Build_dcpo_basis_data B (fun b => r (B b)) retract_wb retract_wb_equiv.
```

L9. F3 (Theorem 4.7.10), with the test that the map is `r ∘ β` by conversion.

```coq
Lemma retract_basis_laws : dcpo_basis_laws retract_basis_data.
Definition retract_basis : dcpo_basis X
  := Build_dcpo_basis retract_basis_data retract_basis_laws.
Example retract_basis_map (b : B) : retract_basis b = r (B b) := idpath.
```

L10. A product of small types over a small type is small (for
`Hierarchy/Smallness`, beside `sigma_closed_issmall`).

```coq
Lemma forall_closed_issmall@{i j | } `{Funext} {A : Type@{j}} (P : A -> Type@{j})
  (sA : IsSmall@{i j} A) (sP : forall a, IsSmall@{i j} (P a))
  : IsSmall@{i j} (forall a, P a).
```

L11. The pointwise order on `funspace_dcpo X Y` is decided on a basis
(proof shown; it typechecks).

```coq
Lemma funspace_le_basis_equiv `{Funext} {X Y : DCPO} (B : dcpo_basis X)
  (f g : funspace_dcpo X Y)
  : (forall b : B, f (B b) ⊑ g (B b)) <~> (f ⊑ g).
Proof.
  apply equiv_iff_hprop.
  - exact (fun p => scm_le_on_basis B p).
  - exact (fun p b => p (B b)).
Qed.
```

L12. F4 (Proposition 4.7.11).

```coq
Lemma funspace_locally_small `{Univalence} {X Y : DCPO}
  (hB : merely (dcpo_basis X)) (hY : is_locally_small_dcpo Y)
  : is_locally_small_dcpo (funspace_dcpo X Y).
```

Test, in a scratch file: the ideal completion's basis fits L3's
universes, so `ideal_completion R` is locally small by a term:

```coq
Example ideal_completion_locally_small `{Univalence} {B : Type} (R : Relation B)
  `{!IsAbstractBasis R}
  : is_locally_small_dcpo (ideal_completion R)
  := dcpo_basis_locally_small (ideal_completion_basis R).
```

**Already in Quince** (at `5b0ed38c`).

- `OrderTheory/DCPOBasis.v`: `dcpo_basis_data` (fields `basis_type`,
  `basis_map`, `basis_wb`, `basis_wb_equiv`), `dcpo_basis`,
  `dcpo_basis_laws`, `basis_below_element`, `basis_below_map`,
  `basis_wb_to`, `basis_wb_from`, `directed_set_from_basis`,
  `approximating_basis_lub`, `le_approximating_basis_lub`,
  `dcpo_basis_le_via_approximation` (Lemma 4.7.4 with the large `≪`),
  `continuous_struct_from_basis` (Lemma 4.7.3). The header says the
  rest of the thesis's section 4.7 is not ported.
- `OrderTheory/DCPOBasisMaps.v`: `scm_le_on_basis` (the core of F4's
  proof), `scm_from_basis`.
- `OrderTheory/ContinuousDCPO.v`: `continuous_way_below_iff` (Lemma
  4.4.8 for a continuity structure).
- `OrderTheory/WayBelow.v`: `way_below`, `way_below_le`,
  `trans_way_below_le`, `trans_le_way_below`.
- `OrderTheory/ScottContinuousMaps.v`: `ScottContinuousMap`,
  `scm_monotone`, `scm_on_lub`; `ScottContinuous.v`:
  `is_scott_continuous_lub`.
- `OrderTheory/ExponentialDCPO.v`: `scm_rel` (pointwise), `funspace_dcpo`.
- `OrderTheory/LeastUpperBounds.v`: `eq_lub`.
- `Hierarchy/Smallness.v`: `issmall_equiv_issmall`,
  `sigma_closed_issmall`, `ishprop_issmall` (under `Univalence`);
  `IsSmall`, `Build_IsSmall` are Coq-HoTT's `Basics.Overture`.

Missing: local smallness of a dcpo, Scott continuous retracts and
Lemmas 3.3.15 and 4.2.15, Lemma 4.7.9, Theorems 4.4.12 and 4.7.10,
Proposition 4.7.11, and Π-closure of `IsSmall`. No other map row or
theory states them (`git grep` for `locally small`, `retract`, `IsSmall`
in `theories/OrderTheory` and `docs/concept-map`). The row's prerequisite,
the present row on bases, is present. Not blocked.

**Obstacles.**

- Universes. "Small" is only visible through universe levels, so a
  statement written without them can typecheck at levels that make it
  trivial. Write L0, L3 and L4 with the named universes above, as the
  scratch file does, and check the result with `Set Printing Universes`
  and `About`: in the scratch build, `dcpo_basis_locally_small` came out
  with the basis's type and `basis_wb` at levels `≤ v`, `v` the index
  universe of `X`. L12's elimination of `merely` into `IsSmall` needs
  `ishprop_issmall`'s constraints (`i < k`, `j <= k`) to hold at the
  dcpo's levels (`pitfalls.md`, Universes: diagnosis and sections,
  "Where a statement is written fixes its levels").
- Nothing classical. All four results are constructive; F4 needs
  `Univalence` only to make `IsSmall` a proposition.
- F2 is stated over `dcpo_basis_data`, without the laws, because L9 uses
  it to prove the laws.

**Split.** Two sessions.

- (b1): L0-L5 and L10-L12: Proposition 4.7.5 (p. 94), Lemma 4.7.9
  (p. 95), Proposition 4.7.11 (p. 96), with Definitions 3.2.12 (p. 55) and
  4.7.1 (p. 93). Files: `OrderTheory/SmallBasis.v` and L10 in
  `Hierarchy/Smallness.v`.
- (b2): L6-L9: Theorem 4.7.10 (p. 95), with Definition 3.3.14 and Lemma
  3.3.15 (p. 59) and Lemma 4.2.15 (p. 84). File
  `OrderTheory/BasisRetract.v`. Needs (b1).

**Faults in the source.** Both were read on the rendered PDF p. 102
(printed p. 95).

- Proof of Theorem 4.7.10: the map induced by Lemma 4.2.15 is written
  `σ : (Σ_{b:B} (β(b) ≪ s(x))) → (Σ_{b:B} (r(β(b)) ≪ y))`; the variable
  is `x`, so the codomain is `Σ_{b:B} (r(β(b)) ≪ x)`.
- Same proof: "`↡_β s(x)` is directed with supremum `x`" should read
  "with supremum `s(x)`"; the next clause, `r(s(x)) = x`, uses the
  corrected form.

**Checked against.** de Jong, PDF pp. 62, 66, 91, 95-97, 100-103
(text), and the rendered PDF pp. 101-103; the statements typechecked at
`f34319d0`.

**Checked against.** De Jong, *Domain Theory in Constructive and Predicative
Univalent Foundations*, arXiv 2301.12405v8, pp. 55, 59, 84, 88–90, 93 (page
text), pp. 94–96 (rendered pages). The Quince declarations named were found
by `git grep` at `5b0ed38c`; the statements typecheck at `f34319d0`, with
their proofs `Admitted` unless a proof is shown, in a scratch file outside
the repository.

## Well-founded relations (c)

Mostly a short hint: the Book's proofs of Theorem 10.3.10, Lemmas 10.3.12
and 10.3.16 and Theorem 10.3.14 are complete; Corollary 10.3.15 has
none, and follows from Quince's structure identity principle. This
row continues Well-founded relations (`OrderTheory/WellFounded`,
`Ordinal`, `Simulation`), whose lemmas it generalizes from ordinals to
relations without transitivity.

**Statements.** HoTT Book, first edition, section 10.3.

- F1. Definition 10.3.9, p. 358: a well-founded relation `<` on a set
  is extensional if `(∀(c : A). (c < a) ⇔ (c < b)) → (a = b)`.
  Well-founded: Definition 10.3.3, p. 357.
- F2. Theorem 10.3.10, p. 358: the type of extensional well-founded
  relations is a set.
- F3. Definition 10.3.11, p. 359 (a simulation); Lemma 10.3.12, p. 359:
  any simulation is injective; Corollary 10.3.13, p. 359: the "merely"
  of Definition 10.3.11(ii) can be dropped.
- F4. Lemma 10.3.16, p. 360: there is at most one simulation between
  two extensional well-founded relations.
- F5. Theorem 10.3.14, p. 359: extensional well-founded relations on a
  set, with simulations as homomorphisms, are a standard notion of
  structure over sets in the sense of §9.8.
- F6. Corollary 10.3.15, p. 360: there is a category whose objects are
  sets with extensional well-founded relations and whose morphisms are
  simulations; the next sentence says "In fact, this category is a
  poset."

Departures, on purpose: a relation is an `Lt A` with the mere-relation
field of the class, as `IsOrdinal` has it; "category" is the Book's
(univalent), so F6 is univalence of `precategory_of_structures` plus
propositional hom-types.

**Route.**

1. R1. `IsExtWellFounded` is `IsOrdinal` without transitivity (L1);
   every ordinal is one.
2. R2. Lemma 10.3.12 by a single well-founded induction on `a` of
   `∀ b, f a = f b → a = b`, as the Book's proof actually
   argues: both directions of extensionality use only the hypothesis at
   elements below `a` (`c < a` one way, the minimality witness `c' < a`
   the other). No inner induction and no transitivity are needed.
   `Simulation`'s `isinjective_simulation` uses transitivity (in its
   inner induction); this lemma replaces that need.
3. R3. Corollary 10.3.13 and Lemma 10.3.16 as in `Simulation`
   (`simulation_minimal_sig`, `path_simulation`), with the new class.
   Their proofs there use no transitivity once R2 is available.
4. R4. Theorem 10.3.10: `equiv_path_typewithrel` turns paths into
   `OrderIso`s; an order isomorphism is a simulation
   (`issimulation_orderiso`), so by L4 two order isomorphisms with the
   same domain and codomain have equal maps, and `OrderIso` is a
   proposition (L6); hence the type is a set (L7), as `ishset_ordinal` does it.
5. R5. Theorem 10.3.14 in `Algebra/` (see the preamble): the notion of
   structure (L9) from `issimulation_idmap` and `issimulation_compose`;
   standard (L10) because the identity a simulation both ways gives
   `a < b ⇔ a ≺ b` by Definition 10.3.11(i), then `path_iff_hprop`
   under `Univalence`. Corollary 10.3.15 (L11, L12):
   `isunivalent_structures` with `isunivalent_hset`, as
   `Algebra/GroupPath` does, and hom-types propositions by L4 and L5.

**Lemmas in build order.**

L1. The class and the record.

```coq
Class IsExtWellFounded (A : Type) `{Lt A} := {
  ewf_hset :: IsHSet A ;
  ewf_mere :: forall a b : A, IsHProp (a < b) ;
  ewf_extensional :: IsExtensional (A := A) lt ;
  ewf_wellfounded :: IsWellFounded (A := A) lt }.

Global Instance isextwellfounded_isordinal {A : Type} `{IsOrdinal A} : IsExtWellFounded A
  := Build_IsExtWellFounded A _ _ _ _ _.

Record ExtWellFounded := {
  ewf_carrier :> Type ;
  ewf_lt :: Lt ewf_carrier ;
  ewf_isextwellfounded :: IsExtWellFounded ewf_carrier }.
```

L2. Lemma 10.3.12; nothing is assumed of `B` but a relation.

```coq
Global Instance isinjective_simulation_ewf {A B : Type} `{IsExtWellFounded A} `{Lt B}
  (f : A -> B) `{!IsSimulation f} : IsInjective f.
```

L3. Corollary 10.3.13.

```coq
Definition simulation_minimal_sig_ewf {A B : Type} `{IsExtWellFounded A} `{Lt B} `{IsHSet B}
  (f : A -> B) `{!IsSimulation f} {a : A} {b : B} (r : b < f a)
  : {a' : A & ((a' < a) * (f a' = b))%type}.
```

L4. Lemma 10.3.16.

```coq
Lemma path_simulation_ewf `{Funext} {A B : Type} `{IsExtWellFounded A} `{IsExtWellFounded B}
  (f g : A -> B) `{!IsSimulation f} `{!IsSimulation g} : f = g.
```

L5, L6. Being a simulation is a proposition (only `B`'s relation needs
to be mere); so are order isomorphisms.

```coq
Global Instance ishprop_issimulation_ewf `{Funext} {A B : Type} `{Lt A} `{IsExtWellFounded B}
  (f : A -> B) : IsHProp (IsSimulation f).
Global Instance ishprop_orderiso_ewf `{Funext} {A B : Type} `{IsExtWellFounded A}
  `{IsExtWellFounded B} : IsHProp (OrderIso A B).
```

L7. Theorem 10.3.10.

```coq
Global Instance ishset_extwellfounded `{Univalence} : IsHSet ExtWellFounded.
```

L8. An ordinal as an extensional well-founded relation, with a test
proved by `idpath`.

```coq
Definition ewf_of_ordinal (A : Ordinal) : ExtWellFounded := Build_ExtWellFounded A _ _.

Example ewf_of_ordinal_nat : ewf_carrier (ewf_of_ordinal ordinal_nat) = nat := idpath.
```

L9. Theorem 10.3.14, the notion of structure; written in full, in a
section with `` Context `{Funext}. ``

```coq
Definition ewf_structure_on (A : HSet) : Type := {R : Lt A & @IsExtWellFounded A R}.

Lemma issimulation_compose_ewf (A B C : HSet) (f : A -> B) (g : B -> C)
  (s : ewf_structure_on A) (t : ewf_structure_on B) (u : ewf_structure_on C)
  : @IsSimulation A B s.1 t.1 f -> @IsSimulation B C t.1 u.1 g
    -> @IsSimulation A C s.1 u.1 (g o f).
Proof. intros hf hg. exact (@issimulation_compose A B C s.1 t.1 u.1 g f hg hf). Qed.

Definition ewf_structure : NotionOfStructure hset_precategory
  := Build_NotionOfStructure hset_precategory ewf_structure_on
       (fun A B f s t => @IsSimulation A B s.1 t.1 f)
       (fun A B f s t => @ishprop_issimulation_ewf _ A B s.1 t.1 t.2 f)
       (fun A s => @issimulation_idmap A s.1)
       (fun A B C f g s t u h k => issimulation_compose_ewf A B C f g s t u h k).
```

L10. Theorem 10.3.14, standardness.

```coq
Global Instance isstandard_ewf_structure `{Univalence} : IsStandardStructure ewf_structure.
```

L11, L12. Corollary 10.3.15: the category, univalent (proved), and a
poset.

```coq
Definition ewf_precategory `{Funext} : PreCategory
  := precategory_of_structures hset_precategory ewf_structure.

Theorem isunivalent_ewf_precategory `{Univalence} : IsUnivalent ewf_precategory.
Proof. exact (isunivalent_structures _ _ isunivalent_hset). Qed.

Global Instance ishprop_hom_ewf_precategory `{Funext} (s d : ewf_precategory)
  : IsHProp (hom s d).
```

**Already in Quince.** `OrderTheory/WellFounded`: `Accessible`,
`IsWellFounded`, `ishprop_iswellfounded`, `wf_ind`. `OrderTheory/Ordinal`:
`IsExtensional`, `ishprop_isextensional`, `IsOrdinal`, `OrderIso`,
`equiv_path_typewithrel` (under `Univalence`). `OrderTheory/Simulation`:
`IsSimulation`, `issimulation_idmap`, `issimulation_compose`,
`issimulation_orderiso`, and for ordinals only `isinjective_simulation`,
`simulation_minimal_sig`, `path_simulation`, `ishprop_issimulation`
(which asks `IsOrdinal` of both sides), `ishprop_orderiso`,
`ishset_ordinal`. `Categories/Structure`: `NotionOfStructure`,
`IsStandardStructure`, `precategory_of_structures`,
`isunivalent_structures`. `Categories/Category`: `hset_precategory`.
`Categories/Univalent`: `IsUnivalent`, `isunivalent_hset`. Quince
lacks everything without transitivity, and F5 and F6 even for ordinals
(`Simulation`'s header says so).

**Obstacles.** None classical. `Univalence` for F2 and standardness;
`Funext` elsewhere. Layer: L9 to L12 import `Categories/`, so they go
to `Algebra/` (preamble). One name, one statement
([standards/naming.md](../standards/naming.md)): the `_ewf` lemmas
generalize `Simulation`'s; a session may instead generalize
`Simulation`'s lemmas in place, through `isextwellfounded_isordinal`,
but must not leave two proofs of the same name. Section `Context`s with
two `Lt A` instances on one carrier (standardness compares `<` and
`≺`) need the instances given by name, as L9 does with `s.1`, `t.1`.

**Split.** Well-founded relations (c) keeps L1 to L8, and a sub-node
Well-founded relations (c2) takes L9 to L12, in the map's pattern of
(b) and (b2).

- (c) L1 to L8: F1 to F4; `OrderTheory/ExtWellFounded.v`.
  Locators pp. 357–360.
- (c2) L9 to L12: F5, F6; `Algebra/ExtWellFoundedStructure.v`, after
  (c). Locators p. 359 (Theorem 10.3.14) and p. 360 (Corollary
  10.3.15).

**Faults in the source.** Lemma 10.3.12's proof, p. 359, states the
outer inductive hypothesis with `b : B` where `b : A` is meant, and
with conclusion `a = b` where `a′ = b` is meant; the inner hypothesis
announced for the double induction is never used (R2). Checked on the
rendered page; the corrected hypothesis is: for all `a′ < a` and all
`b : A`, `f(a′) = f(b)` implies `a′ = b`.

**Checked against.** The HoTT Book, first edition, p. 357 (page text), pp.
358–360 (rendered pages). The Quince declarations named were found by `git
grep` at `5b0ed38c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## The ordinal of ordinals (b)

This row continues The ordinal of ordinals,
`OrderTheory/OrdinalLimit`, whose `le_Ordinal` is the relation, and
uses `Simulation` and `Ordinal`.

**Statements.**

- F1. HoTT Book, first edition, the remark after Lemma 10.3.16, p.
  360: writing `A ≤ B` when there exists a simulation `f : A → B`,
  `A ≤ B` and `B ≤ A` give `A = B`. The Book derives it from Corollary
  10.3.15 (the category of simulations is a poset) and univalence.

**Route.** Not the Book's, which needs row Well-founded relations (c);
this one needs only present declarations.

1. R1. Transitivity (L1) composes simulations.
2. R2. Given `f : A → B` and `g : B → A`, `g ∘ f` and the identity are
   simulations `A → A`, so `path_simulation` makes `g (f a) = a`; the
   same for `f ∘ g` (L2).
3. R3. `f` is then an equivalence; it preserves `<` as a simulation and
   reflects it because `g` preserves it and inverts `f`. So `f` is an
   `OrderIso` (L3), and `path_ordinal` gives `A = B` (L4).

**Lemmas in build order.**

L1. Transitivity of `≤`, defined; a test proved by `idpath` follows.

```coq
Definition le_Ordinal_trans (A B C : Ordinal) : A ≤ B -> B ≤ C -> A ≤ C
  := fun f g => (g.1 o f.1; issimulation_compose g.1 f.1 (IsSimulation0 := g.2) (IsSimulation1 := f.2)).

Example le_Ordinal_trans_refl (A : Ordinal) (a : A)
  : (le_Ordinal_trans A A A (le_Ordinal_refl A) (le_Ordinal_refl A)).1 a = a := idpath.
```

L2. `g (f a) = a` for simulations both ways.

```coq
Lemma le_Ordinal_inverse `{Funext} (A B : Ordinal) (f : A ≤ B) (g : B ≤ A) (a : A)
  : g.1 (f.1 a) = a.
```

L3. They form an order isomorphism.

```coq
Definition le_Ordinal_orderiso `{Funext} (A B : Ordinal) (f : A ≤ B) (g : B ≤ A)
  : OrderIso A B.
```

L4. F1.

```coq
Theorem le_Ordinal_antisym `{Univalence} (A B : Ordinal) : A ≤ B -> B ≤ A -> A = B.
```

**Already in Quince.** `OrderTheory/OrdinalLimit`: `le_Ordinal`
(`{f : A -> B & IsSimulation f}`), `ishprop_le_Ordinal`,
`le_Ordinal_refl`. `OrderTheory/Simulation`: `issimulation_compose`
(whose instance arguments are named `IsSimulation0` and
`IsSimulation1`, as L1 passes them), `path_simulation`.
`OrderTheory/Ordinal`: `OrderIso`, `path_ordinal`. Quince lacks
transitivity and antisymmetry.

**Obstacles.** None classical; `Funext` for L2, L3 and `Univalence` for
L4. Universes: `le_Ordinal` compares ordinals of one universe, as the
Book does.

**Split.** None: one file, `OrderTheory/OrdinalOrder.v`, L1 to L4.

**Faults in the source.** None found on p. 360.

**Checked against.** The HoTT Book, first edition, p. 360 (rendered pages).
The Quince declarations named were found by `git grep` at `5b0ed38c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## The ideal completion (b)

**Skip rule.** de Jong's proof of Theorem 4.10.16 (arXiv 2301.12405v8,
p. 102) is complete, and Quince has the completion it runs on. A session
can follow it with the notes below.

**Statement.** F1 (Theorem 4.10.16, p. 102). For an abstract `V`-basis
`(B, ≺)` (Definition 4.10.1, p. 99) and a monotone `f : B → D` into a
`V`-dcpo, the map `f̄ I := ⊔_{b ∈ I} f b` on ideals is Scott continuous;
if `≺` is reflexive, `f̄ (↓b) = f b`. Monotone means `a ≺ b → f a ⊑ f b`.

**Notes on the proof.**

- Quince's `ideal_completion R` is the sub-DCPO of `subtype_pdcpo B`
  whose suprema are unions: membership in `dcpo_lub J` is mere membership
  in some `ds_map J i`, by conversion, as `isideal_dcpo_lub`'s proof uses.
  The family `{ b : B & in_ideal R b I } → D` is directed by
  `ideal_inhabited`, `ideal_directed` and `hf`.
- `Build_ScottContinuousMap_lub` asks for monotonicity separately; the
  source leaves it implicit. It is immediate from the definition by
  `dcpo_lub_le_cofinal`.
- The reflexive case uses `IdealCompletionAlgebraic.in_principal_ideal_self`
  for `b ∈ ↓b`.
- `DCPOBasisMaps.scm_from_basis` applied to `ideal_completion_basis` is
  not the same map unless `≺` is reflexive: its hypothesis
  `↓b₁ ≪ ↓b₂ → f b₁ ⊑ f b₂` does not follow from monotonicity for
  `≺`, and its value at `I` ranges over the `b` with `↓b ≪ I`, not
  `b ∈ I`. Define `f̄` directly.
- Universes: the index type `{ b : B & in_ideal R b I }` is in `B`'s
  universe, so `D`'s index universe must contain `B`'s; a scratch file
  typechecks with `D` unconstrained otherwise.

**Lemmas** (proposed file `OrderTheory/IdealExtension.v`; context
`` `{Univalence} {B : Type} (R : Relation B) `{!IsAbstractBasis R} {D : DCPO} (f : B -> D) (hf : forall a b, R a b -> f a ⊑ f b) ``).

```coq
Lemma is_directed_ideal_image (I : ideal_completion R)
  : is_directed (dcpo_rel D) (fun b : { b : B & in_ideal R b I } => f b.1).
Definition ideal_image_directed_set (I : ideal_completion R) : DirectedSet (dcpo_rel D)
  := Build_DirectedSet _ _ (is_directed_ideal_image I).
Definition ideal_extension (I : ideal_completion R) : D
  := dcpo_lub (ideal_image_directed_set I).
Lemma ideal_extension_monotone : is_monotone ideal_extension.
Lemma ideal_extension_lub (J : DirectedSet (dcpo_rel (ideal_completion R)))
  : ideal_extension (dcpo_lub J)
    = dcpo_lub (directed_set_image ideal_extension_monotone J).
Definition ideal_extension_scm : ScottContinuousMap (ideal_completion R) D
  := Build_ScottContinuousMap_lub ideal_extension ideal_extension_monotone
       ideal_extension_lub.
Lemma ideal_extension_principal (HR : is_reflexive_abstract_basis R) (b : B)
  : ideal_extension (principal_ideal R b) = f b.
```

**Already in Quince.** `OrderTheory/AbstractBasis.v`: `IsAbstractBasis`,
`IsBasisIdeal` (`ideal_inhabited`, `ideal_directed`, `ideal_lower`),
`is_reflexive_abstract_basis`. `OrderTheory/IdealCompletion.v`:
`ideal_completion`, `in_ideal`, `principal_ideal`, `principal_ideal_le`,
`isideal_dcpo_lub`. `IdealCompletionAlgebraic.v`:
`in_principal_ideal_self`. `ScottContinuousMaps.v`:
`Build_ScottContinuousMap_lub`. `DCPOs.v`: `dcpo_lub_le`, `le_dcpo_lub`,
`dcpo_lub_le_cofinal`. Missing: the extension itself; no other row
states it. Not blocked.

**Faults in the source.** None. The text extraction of p. 102 shows
`⊇` where the rendered page has `⊒`; the rendered page is right.

**Checked against.** De Jong, *Domain Theory in Constructive and Predicative
Univalent Foundations*, arXiv 2301.12405v8, p. 99 (page text), p. 102
(rendered pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## The ideal completion (c)

**Statements.** de Jong, arXiv 2301.12405v8.

- Definition 4.10.17 (p. 103). The dyadics `𝔻 : U₀`, the inductive type
  with `middle : 𝔻`, `left, right : 𝔻 → 𝔻`, and `≺ : 𝔻 → 𝔻 → U₀` by
  recursion on both arguments: `left x ≺ middle`, `middle ≺ right y` and
  `left x ≺ right y` are `1`; `left x ≺ left y` and `right x ≺ right y`
  are `x ≺ y`; the other four cases are `0`.
- F1 (Lemma 4.10.18, p. 103). `𝔻` has decidable equality, so is a set.
- F2 (Lemma 4.10.20, p. 103, with Definition 4.10.19, p. 103). `≺` is
  proposition-valued, transitive, irreflexive, trichotomous, dense and
  without endpoints; the endpoints are witnessed by `left x ≺ x ≺ right x`
  (`(†)`, p. 103).
- F3 (Proposition 4.10.21, p. 104). `(𝔻, ≺)` is an abstract `U₀`-basis
  (Definition 4.10.1, p. 99).
- F4 (Proposition 4.10.22, p. 104). The ideal completion
  `U₀-Idl(𝔻, ≺)` is structurally continuous with small basis `↓(−)`, and
  none of its elements is compact, so it is not algebraic. The proof uses
  Lemma 4.10.10 (pp. 100-101): `I ≪ J` iff `I ⊆ ↓b` for some `b ∈ J`.

Constructive restatement, on purpose: trichotomy is stated as the sum
`(x ≺ y) + (x = y) + (y ≺ x)` (the source's "exactly one of" follows from
it with irreflexivity and transitivity), and density takes the
hypothesis `x ≺ y` that Definition 4.10.19 omits (see Faults).

**Route.**

1. Define `dyadic_tree` and `dy_lt` by `Fixpoint` into `Type0`, with
   `Empty` and `Unit` for `0` and `1`, so that small cases compute (tests
   below). The name `dyadic` is taken (`Topology/Dyadic.dyadic : nat →
   nat → R`).
2. F1: decide equality by double induction, as for any finitely
   branching inductive type; Hedberg's theorem gives the set (Coq-HoTT's
   instance for types with decidable paths, its name not checked here).
3. F2: each property by induction on the first argument and case analysis
   on the second, following the definition table. Mere-ness: every case
   is `Empty`, `Unit` or a recursive call. Transitivity: nine outer cases
   on `(x, y)` and three on `z`; the mixed ones reduce to `Unit` or
   `Empty`. `(†)` by induction. Density: the five cases of the source's
   proof (pp. 103-104).
4. F3: nullary interpolation from `dy_left_lt`; binary, given
   `x ≺ z`, `y ≺ z`, by trichotomy on `x`, `y`: take the larger, then
   density below `z`.
5. F4: continuity is `ideal_completion_is_continuous` at `dy_lt`. For
   no compact element: `I ≪ I` gives `c ∈ I` with `I ⊑ ↓c`
   (`from_way_below_ideal`), so `c ∈ ↓c`, that is `c ≺ c`, against
   irreflexivity. Not algebraic: an algebraic structure gives, at the
   ideal `↓middle`, an inhabited directed family of compact elements,
   hence a compact element.

**Lemmas in build order.**

L1. The type and the order (Definition 4.10.17).

```coq
Inductive dyadic_tree : Type0 :=
  | dy_middle : dyadic_tree
  | dy_left : dyadic_tree -> dyadic_tree
  | dy_right : dyadic_tree -> dyadic_tree.

Fixpoint dy_lt (x y : dyadic_tree) : Type0 :=
  match x, y with
  | dy_middle, dy_middle => Empty
  | dy_middle, dy_left _ => Empty
  | dy_middle, dy_right _ => Unit
  | dy_left _, dy_middle => Unit
  | dy_left x', dy_left y' => dy_lt x' y'
  | dy_left _, dy_right _ => Unit
  | dy_right _, dy_middle => Empty
  | dy_right _, dy_left _ => Empty
  | dy_right x', dy_right y' => dy_lt x' y'
  end.
```

Tests, each closed by computation in a scratch file: `l(0) < 0`,
`0 < r(0)`, `r(l(0)) < r(0)`, `0 ≮ 0`, and the source's first density
case `middle ≺ right(left(middle)) ≺ right(middle)` (p. 103).

```coq
Example dy_lt_left_middle : dy_lt (dy_left dy_middle) dy_middle := tt.
Example dy_lt_middle_right : dy_lt dy_middle (dy_right dy_middle) := tt.
Example dy_lt_right_left : dy_lt (dy_right (dy_left dy_middle)) (dy_right dy_middle) := tt.
Example dy_lt_middle_irrefl : dy_lt dy_middle dy_middle -> Empty := idmap.
Example dy_dense_middle_right
  : dy_lt dy_middle (dy_right (dy_left dy_middle))
    * dy_lt (dy_right (dy_left dy_middle)) (dy_right dy_middle) := (tt, tt).
```

L2. F1 (Lemma 4.10.18).

```coq
Global Instance decidablepaths_dyadic_tree : DecidablePaths dyadic_tree.
```

L3-L9. F2 (Lemma 4.10.20), one lemma a property; L8 and L9 are `(†)`.

```coq
Global Instance ishprop_dy_lt (x y : dyadic_tree) : IsHProp (dy_lt x y).
Global Instance transitive_dy_lt : Transitive dy_lt.
Lemma dy_lt_irrefl (x : dyadic_tree) : ~ dy_lt x x.
Lemma dy_lt_trichotomy (x y : dyadic_tree) : dy_lt x y + (x = y) + dy_lt y x.
Lemma dy_left_lt (x : dyadic_tree) : dy_lt (dy_left x) x.
Lemma dy_lt_right (x : dyadic_tree) : dy_lt x (dy_right x).
Lemma dy_lt_dense (x y : dyadic_tree) (p : dy_lt x y)
  : { z : dyadic_tree & dy_lt x z * dy_lt z y }.
```

L10. F3 (Proposition 4.10.21).

```coq
Global Instance isabstractbasis_dy_lt : IsAbstractBasis dy_lt.
```

L11-L13. F4 (Proposition 4.10.22); L13's proof is shown and typechecks.

```coq
Lemma dyadic_ideal_not_compact `{Univalence} (I : ideal_completion dy_lt)
  : ~ is_compact_el I.
Theorem dyadic_ideal_completion_not_algebraic `{Univalence}
  : ~ is_algebraic_dcpo (ideal_completion dy_lt).
Theorem dyadic_ideal_completion_continuous `{Univalence}
  : is_continuous_dcpo (ideal_completion dy_lt).
Proof.
  exact (ideal_completion_is_continuous dy_lt).
Qed.
```

**Already in Quince.** `OrderTheory/AbstractBasis.v`: `IsAbstractBasis`
(fields `abstract_basis_mere`, `abstract_basis_transitive`,
`abstract_basis_nullary`, `abstract_basis_binary`).
`OrderTheory/IdealCompletion.v`: `ideal_completion`, `principal_ideal`,
`from_way_below_ideal` (the direction of Lemma 4.10.10 that F4 uses),
`way_below_ideal_iff`, `ideal_completion_basis` (Theorem 4.10.11),
`ideal_completion_is_continuous`. `OrderTheory/AlgebraicDCPO.v`:
`is_compact_el` (`x ≪ x`), `algebraic_dcpo_struct`, `is_algebraic_dcpo`.
Missing: the dyadics and everything about them; no other row or theory
has them (`Topology/Dyadic` is the dyadic rationals as reals, unrelated).
The row's prerequisite, the present ideal-completion row, is present. Not
blocked.

**Obstacles.**

- None classical: `≺` is decidable by computation, so trichotomy is a
  sum, and every step is constructive.
- `Type0` keeps `𝔻` in `U₀`, matching the source's universe bookkeeping
  (Proposition 4.10.22 places the completion in
  `U₀-DCPO_{U₁,U₀}`); `ideal_completion dy_lt` then lives one universe
  up, as `IdealCompletion`'s header says.
- The `Fixpoint` matches on both arguments; after `destruct` the goals
  reduce by `cbn` or `simpl`, but `induction x` must generalise `y`
  first (`revert y; induction x; intros [| y | y]`).

**Split.** None: one session, two files, `OrderTheory/Dyadics.v` (L1-L10)
and `OrderTheory/DyadicIdeals.v` (L11-L13).

**Faults in the source.** Both read on the rendered pages.

- Definition 4.10.19 (p. 103, rendered PDF p. 110): density is stated as
  "for every `x, y : X`, there exists some `z : X` such that `x ≺ z ≺ y`",
  with no hypothesis. Read so, no irreflexive transitive relation is dense
  (take `x = y`). The proof of Lemma 4.10.20 assumes `x ≺ y` ("Suppose
  that `x ≺ y`"), and Proposition 4.10.21 uses density only under such a
  hypothesis. Corrected: for every `x ≺ y` there is `z` with
  `x ≺ z ≺ y`, as L9 states.
- Proof of Proposition 4.10.21 (p. 104, rendered PDF p. 111): the third
  case reads "If `x ≺ y`", repeating the second; it should read "If
  `y ≺ x`". The same proof says the absence of endpoints gives "unary
  interpolation", where Definition 4.10.1 (p. 99) calls the property
  nullary interpolation.

**Checked against.** de Jong, PDF pp. 106-111 (text), and the rendered
PDF pp. 109-111; the statements and the five `Example`s typechecked at
`f34319d0`.

**Checked against.** De Jong, *Domain Theory in Constructive and Predicative
Univalent Foundations*, arXiv 2301.12405v8, pp. 100–101 (page text), pp.
103–104 (rendered pages). The Quince declarations named were found by `git
grep` at `5b0ed38c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.
