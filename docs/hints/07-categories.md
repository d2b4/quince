# Hints: 7. Category theory

Hints for the absent original nodes of section 7 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`.

## Adjoint functor theorems

**Landed.** Part (a), 2026-10-23: `Categories/Continuity` (`map_cone`,
`PreservesLimit`, `PreservesLimits`, `HasLimits`, `adj_left_cone`,
`right_adjoint_preserves_limit` under `Funext`,
`right_adjoint_preserveslimits`) and `Categories/WeaklyInitial`
(`EqualizerOf`, `parallel_graph`, `parallel_diagram`, `parallel_cone`,
`isequalizer_limit`, `equalizer_of_limit`, `IsWeaklyInitialFamily`,
`family_graph`, `family_diagram`, `hom_limit_family_hprop`,
`isinitial_limit_family`), with the shapes below, except that the record is `EqualizerOf`:
`SyntheticHomotopy/Equalizer` declares `Equalizer`. `adj_left_pre` and
`adj_right_post` already existed, in `Categories/AdjunctionMate`, with
`adj_left_post` and `adj_right_pre`. Part (b), 2026-10-23:
`Categories/Under` (`functor_point`, `under`, `under_ob`, `under_pr`,
`under_mor`, `isreflection_isinitial`, `reflection_of_initial`,
`under_limit` and `haslimits_under`, both under `Funext`) and
`Categories/GeneralAdjoint` (`SolutionSet`, `solution_family`,
`isweaklyinitial_solution`, `solution_limit`,
`isinitial_solution_limit`, `gaft_reflection`,
`general_adjoint_functor`, `solution_set_of_adjunction`, and
`general_adjoint_functor_iff`, Leinster's Theorem 6.3.10 as stated).
`under_limit` takes the limit in `C` and its preservation as arguments,
as below. Not landed: `ishprop_reflection` and
`general_adjoint_functor_univalent` (step 6, last sentence), which need
a lemma transporting a reflection's arrow along `isotoid`. Part (c1),
2026-10-23, step 7: `Categories/LimitMonic` (`ismonic_equalizer`,
`ismonic_pullback`, `cospan_graph`, `wide_cospan`, `cospan_diagram`,
`square_cone`, `ispullback_limit`, `ismonic_wide_pullback`, which also
takes the members' monicity) and `Categories/SpecialInitial`
(`IsCoseparating`, `SubobjectFamily`, `WellPowering`, `product_graph`,
`product_diagram`, `product_cone`, `saft_product`, `saft_meet`,
`ismonic_saft_meet`, `saft_meet_below`, `hom_saft_meet_hprop`,
`cosep_diagram`, `cosep_cone`, `ismonic_cosep_map`, `saft_reindex`,
`isinitial_saft_meet`), with the shapes below; none needs `Funext`.
Riehl's Lemma 4.7.11 and the proof of Theorem 4.7.10 were read in the
2nd edition's author's PDF, printed p. 179. Part (c2), 2026-10-23,
step 8: `Categories/SpecialAdjoint` (`path_under_mor`,
`ismonic_under_reflect`, `under_square_cone`, `ismonic_under_pr2`,
`wellpowering_under`, `iscoseparating_under`, `saft_reflection`,
`special_adjoint_functor`), with the shapes below, except that
`saft_reflection` and the theorem take the hypotheses as section
variables, `ismonic_under_reflect` and `iscoseparating_under` need no
limits, and `ismonic_under_pr2` takes the kernel pair under `d` by
`haslimits_under` instead of mapping one along `G`. Theorem 4.7.10 was
read on printed p. 178.

**Statements.** Leinster, *Basic Category Theory*, arXiv:1612.09375v2
(the text of Cambridge Studies in Advanced Mathematics 143, 2014), read
in its LaTeX source and PDF:

- Corollary 2.3.7, p. 63: `G : B → A` has a left adjoint exactly when
  every comma category `(A ⇒ G)` has an initial object.
- Theorem 6.3.1, p. 158: a right adjoint preserves limits.
- Definition 6.3.9 and Theorem 6.3.10 (general adjoint functor
  theorem), p. 162: a weakly initial set is a set `S` of objects such
  that every object receives a map from some member of `S`. If `B` is
  complete and locally small and every `(A ⇒ G)` has a weakly initial
  set, then `G` has a left adjoint exactly when it preserves limits.
- Appendix A, p. 172: Lemma A.1, a complete, locally small category with
  a weakly initial set has an initial object, namely the limit of the
  full subcategory on that set; Lemma A.2, if `G` preserves limits, the
  projection `(A ⇒ G) → B` creates limits, so each `(A ⇒ G)` is
  complete when `B` is.
- Theorem 6.3.13, p. 163, states the special theorem with "certain
  further conditions" only, and refers to Mac Lane, *Categories for
  the Working Mathematician*, section V.8, which this hint did not read.

Riehl, *Category Theory in Context*, 2nd ed., the author's PDF dated
2026-08-31, section 4.7 (by the second edition's preface, which inserts a new
section 4.6, this is the first edition's section 4.6; not checked in
the first edition):

- Lemma 4.7.1, p. 175, as Leinster's Corollary 2.3.7; Lemma 4.7.2,
  p. 176, as Lemma A.2.
- Theorem 4.7.3 (general adjoint functor theorem), p. 176: a continuous
  `U : A → S` with `A` locally small and complete, satisfying the
  solution set condition (for each `s` a set of maps `fᵢ : s → U aᵢ`
  through which every `f : s → U a` factors as `fᵢ` then `U h`), has a
  left adjoint. Lemma 4.7.5, p. 177, is Lemma A.1.
- Definitions 4.7.7 to 4.7.9, p. 178: coseparating sets, subobjects,
  intersections. Theorem 4.7.10 (special adjoint functor theorem),
  p. 178: a continuous `U : A → S` between locally small categories,
  with `A` complete, having a small coseparating set, and admitting
  intersections of every collection of subobjects of an object, has a
  left adjoint. Lemma 4.7.11, p. 179: such an `A` has an initial object,
  the intersection of all subobjects of the product of the coseparating
  set.

**Route.**

1. Continuity. Map a cone along a functor (`map_cone`, next to
   `Chain.map_diagram`); a functor preserves a limit when it sends every
   limit cone over that diagram to a limit cone. A right adjoint does
   this for every diagram: transpose a cone over `G ∘ D` with apex `c`
   to a cone over `D` with apex `F c` by `adj_left`, factor it through
   the limit, and transpose back. Two naturality lemmas of `adj_left`
   and `adj_right` carry the cone condition across.
2. Equalizers from limits: the limit of the two-edge pregraph is an
   equalizer.
3. The initial-object lemma (Lemma A.1), on Leinster's route. Take the
   limit `0` of the family's full-subcategory diagram, whose pregraph
   has the family's indices as vertices and all morphisms between
   members as edges. For `f, g : 0 → c`, equalize them by `i : E → 0`;
   weak initiality gives some `h : sᵢ → E`. Then `i h pᵢ` is an
   endomorphism of `0` that commutes with every leg, because `pⱼ i h`
   is an edge of the diagram; `lim_unique` makes it the identity, so
   `f = g`. Thus `hom 0 c` is a proposition, and the mere map from weak
   initiality becomes its centre. Riehl's proof of Lemma 4.7.5 instead
   chooses a map out of the family for every object; avoid it, since
   that is choice over a large type.
4. The category under `d`. Define it as `comma (functor_point d) G`,
   the comma of the functor from `unit_precategory` at `d`, rather
   than as a new precategory. An initial object there is a reflection
   of `d` along `G`, and `Reflection.reflections_adjunction` turns
   reflections at every `d` into the left adjoint (Corollary 2.3.7).
5. Limits under `d` (Lemma A.2). For a diagram in the category under
   `d`, take the limit `L` of its projection to `C`. The structure maps
   of the diagram's objects form a cone with apex `d` over `G` of the
   projection, because the edges are comma morphisms. `G` sends `L` to a
   limit, which gives the arrow `d → G L`; that arrow and the legs of
   `L` form the limit under `d`.
6. The general theorem: a solution set at `d` is a weakly initial family
   under `d`, so steps 3 and 5 give an initial object, step 4 the
   adjoint. The converse: the unit gives a one-element solution set,
   and step 1 gives continuity. For univalent `C`, `Reflection G d` is
   a proposition (`iso_reflection` and `isotoid`), so merely given
   solution sets suffice.
7. The special theorem. The initial-object lemma (Riehl's Lemma 4.7.11)
   is the first part:
   - Let `p` be the product of the coseparating family `k`, and `i` the
     limit of the wide cospan of the well-powering's monos into `p`.
     Its leg `i ↣ p` is monic.
   - Uniqueness: the equalizer `E` of `f, g : i → c` is monic, so
     `E → i → p` is a subobject. It is merely isomorphic to a
     representative, so `i` maps into `E` over `p`. Cancelling the mono
     `i ↣ p` makes `i → E → i` the identity, and `f = g`. Riehl argues
     by "a smaller subobject, contradicting minimality", but the step
     is direct: no excluded middle.
   - Existence (mere, then made the centre as in step 3): the map
     `ν : c → ∏_{(j, h : c → kⱼ)} kⱼ` is monic because `k` is
     coseparating. Its pullback along `p → ∏_{(j,h)} kⱼ`, the projection
     `pⱼ` in the component `(j, h)`, is a subobject of `p` that maps to
     `c`. `i` lies below it.
8. Transfer to the category under `d` (Riehl's proof of Theorem 4.7.10):
   - It is complete by step 5.
   - The family `(k j, f)` over `f : d → G (k j)` is coseparating: a map
     `y → k j` in `C` is a morphism under `d` once `y`'s structure map
     is composed with it.
   - Monos under `d` are the maps whose `C`-part is monic. Reflection is
     faithfulness. For preservation, a mono's kernel pair under `d` is
     the identity square, and `G` preserves the kernel pair in `C`.
   - The well-powering under `(c, f)` is indexed by a representative
     `t` of `c` and a factorisation of `f` through `G (sub_arrow t)`.

**Lemmas in build order.** Declarations marked "proposed" do not exist
at `05b6a89`. They are this hint's shapes, checked by typechecking only.

```coq
(* (a) Categories/Continuity, importing Diagram and Chain; the two
   naturality lemmas belong in Categories/Adjunction *)
Definition map_cone {J : PreGraph} {C D : PreCategory} (F : Functor C D) {Dg : Diagram J C} {c : C}
  (K : Cone Dg c) : Cone (map_diagram F Dg) (F c)
  := Build_Cone J D (map_diagram F Dg) (F c) (fun v => fmor F (cone_mor K v))
       (fun u v e => (fmor_comp F _ _)^ @ ap (fmor F) (cone_comm K e)).                (* proposed *)
Definition PreservesLimit {J : PreGraph} {C D : PreCategory} (F : Functor C D) (Dg : Diagram J C)
  : Type := forall (c : C) (K : Cone Dg c), IsLimCone K -> IsLimCone (map_cone F K).   (* proposed *)
Definition PreservesLimits@{uo uh vo vh +} {C : PreCategory@{uo uh}} {D : PreCategory@{vo vh}}
  (F : Functor C D) : Type
  := forall (J : PreGraph@{uh uh}) (Dg : Diagram J C), PreservesLimit F Dg.            (* proposed *)
Definition HasLimits@{uo uh +} (C : PreCategory@{uo uh}) : Type
  := forall (J : PreGraph@{uh uh}) (Dg : Diagram J C), Limit Dg.                      (* proposed *)
Lemma adj_left_pre {C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction F G)
  {c c' : C} {d : D} (h : hom c' c) (g : hom c (G d))
  : adj_left A (cat_comp h g) = cat_comp (fmor F h) (adj_left A g).
Lemma adj_right_post {C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction F G)
  {c : C} {d d' : D} (f : hom (F c) d) (k : hom d d')
  : adj_right A (cat_comp f k) = cat_comp (adj_right A f) (fmor G k).
Theorem right_adjoint_preserves_limit {C D : PreCategory} {F : Functor C D} {G : Functor D C}
  (A : Adjunction F G) {J : PreGraph} (Dg : Diagram J D) : PreservesLimit G Dg.

(* (a) equalizers from limits, and the initial-object lemma *)
Record Equalizer {C : PreCategory} {a b : C} (f g : hom a b) := {
  eq_ob : C ; eq_arrow : hom eq_ob a ; eq_is : IsEqualizer f g eq_arrow }.             (* proposed *)
Definition parallel_graph : PreGraph
  := Build_PreGraph Bool (fun u v => if u then (if v then Empty else Bool) else Empty). (* proposed *)
Definition parallel_diagram {C : PreCategory} {a b : C} (f g : hom a b) : Diagram parallel_graph C
  := Build_Diagram parallel_graph C (fun u => if u then a else b)
       (fun u v => match u, v with
                   | true, false => fun e => if e then f else g
                   | true, true => Empty_rec
                   | false, _ => Empty_rec end).                                       (* proposed *)
Definition equalizer_of_limit {C : PreCategory} {a b : C} {f g : hom a b}
  (L : Limit (parallel_diagram f g)) : Equalizer f g.
Definition IsWeaklyInitialFamily {C : PreCategory} {I : Type} (s : I -> C) : Type
  := forall c : C, merely {i : I & hom (s i) c}.                                       (* proposed *)
Definition family_graph {C : PreCategory} {I : Type} (s : I -> C) : PreGraph
  := Build_PreGraph I (fun i j => hom (s i) (s j)).                                    (* proposed *)
Definition family_diagram {C : PreCategory} {I : Type} (s : I -> C) : Diagram (family_graph s) C
  := Build_Diagram (family_graph s) C s (fun i j f => f).                              (* proposed *)
Lemma hom_limit_family_hprop {C : PreCategory} {I : Type} (s : I -> C) (w : IsWeaklyInitialFamily s)
  (L : Limit (family_diagram s)) (E : forall (c : C) (f g : hom (lim_ob L) c), Equalizer f g)
  (c : C) : IsHProp (hom (lim_ob L) c).
Theorem isinitial_limit_family {C : PreCategory} {I : Type} (s : I -> C) (w : IsWeaklyInitialFamily s)
  (L : Limit (family_diagram s)) (E : forall (c : C) (f g : hom (lim_ob L) c), Equalizer f g)
  : IsInitial (lim_ob L).

(* (b) the category under d, and the general theorem *)
Definition functor_point {D : PreCategory} (d : D) : Functor unit_precategory D
  := Build_Functor unit_precategory D (fun _ => d) (fun _ _ _ => cat_id d)
       (fun _ => idpath) (fun _ _ _ _ _ => (id_left _)^).                              (* proposed *)
Definition under {C D : PreCategory} (G : Functor C D) (d : D) : PreCategory
  := comma (functor_point d) G.                                                        (* proposed *)
Definition under_ob {C D : PreCategory} (G : Functor C D) {d : D} {c : C} (f : hom d (G c))
  : under G d := (tt; (c; f)).                                                         (* proposed *)
Lemma isreflection_isinitial {C D : PreCategory} (G : Functor C D) {d : D} {c : C}
  (eta : hom d (G c)) : IsReflection G eta <-> IsInitial (under_ob G eta).
Theorem under_limit {C D : PreCategory} (G : Functor C D) (d : D) {J : PreGraph}
  (Dg : Diagram J (under G d))
  (L : Limit (map_diagram (comma_pr2 (functor_point d) G) Dg))
  (pres : PreservesLimit G (map_diagram (comma_pr2 (functor_point d) G) Dg))
  : Limit Dg.

Section GAFT.
  Universes uo uh vo.
  Context {C : PreCategory@{uo uh}} {D : PreCategory@{vo uh}} (G : Functor C D).
  Corollary haslimits_under (lim : HasLimits C) (cont : PreservesLimits G) (d : D)
    : HasLimits@{_ uh _ _} (under G d).
  Record SolutionSet (d : D) := {
    sol_index : Type@{uh} ;
    sol_ob : sol_index -> C ;
    sol_arrow : forall i, hom d (G (sol_ob i)) ;
    sol_weak : forall (c : C) (f : hom d (G c)),
      merely {i : sol_index & {k : hom (sol_ob i) c & cat_comp (sol_arrow i) (fmor G k) = f}} }.
                                                                                       (* proposed *)
  Lemma isweaklyinitial_solution (d : D) (S : SolutionSet d)
    : IsWeaklyInitialFamily (C := under G d) (fun i => under_ob G (sol_arrow d S i)).
  Definition gaft_reflection (lim : HasLimits C) (cont : PreservesLimits G)
    (sol : forall d, SolutionSet d) (d : D) : Reflection G d.
  Theorem general_adjoint_functor (lim : HasLimits C) (cont : PreservesLimits G)
    (sol : forall d, SolutionSet d)
    : Adjunction (reflections_functor (gaft_reflection lim cont sol)) G.
  Definition solution_set_of_adjunction {F : Functor D C} (A : Adjunction F G) (d : D)
    : SolutionSet d.
  Global Instance ishprop_reflection `{Funext} (U : IsUnivalent C) (d : D)
    : IsHProp (Reflection G d).
  Theorem general_adjoint_functor_univalent `{Funext} (U : IsUnivalent C)
    (lim : HasLimits C) (cont : PreservesLimits G) (sol : forall d, merely (SolutionSet d))
    (d : D) : Reflection G d.
End GAFT.

(* (c) the special theorem: monics from limits *)
Lemma ismonic_equalizer {C : PreCategory} {a b E : C} {f g : hom a b} {e : hom E a}
  (h : IsEqualizer f g e) : IsMonic e.
Lemma ismonic_pullback {C : PreCategory} {a b c P : C} {f : hom a c} {g : hom b c}
  {p1 : hom P a} {p2 : hom P b} (h : IsPullback f g p1 p2) (m : IsMonic g) : IsMonic p1.
Definition cospan_graph (T : Type) : PreGraph
  := Build_PreGraph (option T)
       (fun u v => match u, v with Some _, None => Unit | _, _ => Empty end).          (* proposed *)
Definition wide_cospan {C : PreCategory} {c : C} {T : Type} (a : T -> C)
  (m : forall t, hom (a t) c) : Diagram (cospan_graph T) C
  := Build_Diagram (cospan_graph T) C (fun u => match u with Some t => a t | None => c end)
       (fun u v => match u, v with
                   | Some t, None => fun _ => m t
                   | Some _, Some _ => Empty_rec
                   | None, _ => Empty_rec end).                                        (* proposed *)
Definition cospan_diagram {C : PreCategory} {a b c : C} (f : hom a c) (g : hom b c)
  : Diagram (cospan_graph Bool) C
  := wide_cospan (fun u : Bool => if u then a else b)
       (fun u => if u as u' return hom (if u' then a else b) c then f else g).        (* proposed *)
Lemma ispullback_limit {C : PreCategory} {a b c : C} (f : hom a c) (g : hom b c)
  (L : Limit (cospan_diagram f g))
  : IsPullback f g (cone_mor (lim_cone L) (Some true)) (cone_mor (lim_cone L) (Some false)).
Lemma ismonic_wide_pullback {C : PreCategory} {c : C} {T : Type} (a : T -> C)
  (m : forall t, hom (a t) c) (L : Limit (wide_cospan a m))
  : IsMonic (cone_mor (lim_cone L) None).

(* (c) coseparating families and well-powerings *)
Definition IsCoseparating {C : PreCategory} {I : Type} (k : I -> C) : Type
  := forall (x y : C) (f g : hom x y),
     (forall (i : I) (h : hom y (k i)), cat_comp f h = cat_comp g h) -> f = g.        (* proposed *)
Record SubobjectFamily@{uo uh +} {C : PreCategory@{uo uh}} (c : C) := {
  sub_index : Type@{uh} ;
  sub_ob : sub_index -> C ;
  sub_arrow : forall t, hom (sub_ob t) c ;
  sub_monic : forall t, IsMonic (sub_arrow t) ;
  sub_all : forall (a : C) (m : hom a c), IsMonic m ->
    merely {t : sub_index & {u : Iso a (sub_ob t) & cat_comp (iso_mor u) (sub_arrow t) = m}} }.
                                                                                       (* proposed *)
Section Special.
  Universes uo uh.
  Context {C : PreCategory@{uo uh}}.
  Definition WellPowering : Type := forall c : C, SubobjectFamily@{uo uh _} c.        (* proposed *)
  Definition product_graph (I : Type@{uh}) : PreGraph@{uh uh}
    := Build_PreGraph I (fun _ _ => Empty).                                            (* proposed *)
  Definition product_diagram {I : Type@{uh}} (k : I -> C) : Diagram (product_graph I) C
    := Build_Diagram (product_graph I) C k (fun _ _ e => Empty_rec e).                 (* proposed *)
  Context (lim : HasLimits C) (W : WellPowering) {I : Type@{uh}} (k : I -> C)
    (cs : IsCoseparating k).
  Definition saft_product : C := lim_ob (lim _ (product_diagram k)).
  Definition saft_meet : C
    := lim_ob (lim _ (wide_cospan (sub_ob _ (W saft_product)) (sub_arrow _ (W saft_product)))).
  Lemma saft_meet_below (a : C) (m : hom a saft_product) (mm : IsMonic m)
    : merely {u : hom saft_meet a
              & cat_comp u m = cone_mor (lim_cone (lim _ (wide_cospan (sub_ob _ (W saft_product))
                                                    (sub_arrow _ (W saft_product))))) None}.
  Lemma hom_saft_meet_hprop (c : C) : IsHProp (hom saft_meet c).
  Definition cosep_diagram (c : C) : Diagram (product_graph {j : I & hom c (k j)}) C
    := product_diagram (fun jh : {j : I & hom c (k j)} => k jh.1).
  Definition cosep_cone (c : C) : Cone (cosep_diagram c) c
    := Build_Cone _ _ (cosep_diagram c) c (fun jh => jh.2) (fun _ _ e => Empty_rec e).
  Lemma ismonic_cosep_map (c : C) : IsMonic (lim_arrow (lim _ (cosep_diagram c)) (cosep_cone c)).
  Theorem isinitial_saft_meet : IsInitial saft_meet.
End Special.

(* (c) transfer to the category under d *)
Section SAFT.
  Universes uo uh vo.
  Context {C : PreCategory@{uo uh}} {D : PreCategory@{vo uh}} (G : Functor C D)
    (lim : HasLimits C) (cont : PreservesLimits G).
  Lemma ismonic_under_reflect (d : D) {x y : under G d} (m : hom x y)
    : IsMonic (snd m.1) -> IsMonic m.
  Lemma ismonic_under_pr2 (d : D) {x y : under G d} (m : hom x y)
    : IsMonic m -> IsMonic (snd m.1).
  Definition wellpowering_under (W : WellPowering (C := C)) (d : D)
    : WellPowering@{_ uh _ _} (C := under G d).
  Lemma iscoseparating_under {I : Type@{uh}} (k : I -> C) (cs : IsCoseparating k) (d : D)
    : IsCoseparating (C := under G d)
        (fun jf : {j : I & hom d (G (k j))} => under_ob G jf.2).
  Definition saft_reflection (W : WellPowering (C := C)) {I : Type@{uh}} (k : I -> C)
    (cs : IsCoseparating k) (d : D) : Reflection G d.
  Theorem special_adjoint_functor (W : WellPowering (C := C)) {I : Type@{uh}} (k : I -> C)
    (cs : IsCoseparating k)
    : Adjunction (reflections_functor (saft_reflection W k cs)) G.
End SAFT.
```

The scratch files imported `HoTT Basics Types Truncations.Core`, Hierarchy
`Operations Notations`, Combinatorics `Graph`, and Categories `Category Iso
Univalent Functor NaturalTransformation Adjunction Diagram Terminal
Equalizer Comma Reflection Chain MonicEpi`.

**Already in Quince.**

- `Reflection.Reflection`, `IsReflection`, `refl_map`, `refl_unique`,
  `reflections_functor` and `reflections_adjunction` are Corollary
  2.3.7's backward direction; `reflection_of_adjunction` is the forward
  one and gives `solution_set_of_adjunction`; `iso_reflection` with
  `Univalent.isotoid` gives `ishprop_reflection`.
- `Diagram.Limit`, `IsLimCone`, `lim_arrow`, `lim_arrow_comm`,
  `cone_pre`, and `lim_unique`, which is Leinster's Exercise 5.1.36(a)
  (limit cones are jointly monic), the key step of Lemma A.1.
- `Chain.map_diagram`, the diagram half of `map_cone`.
- `Comma.comma`, `comma_pr2` and `path_comma_mor`, for `under` and its
  morphisms; `Category.unit_precategory` for `functor_point`;
  `Category.induced_precategory` is the full subcategory whose
  underlying pregraph `family_graph` is.
- `Terminal.IsInitial`; `Equalizer.IsEqualizer` and `IsPullback`;
  `MonicEpi.IsMonic`, `ismonic_comp`, `ismonic_cancel`, `ismonic_iso`;
  `Adjunction.adj_left`, `adj_right`, `adj_hom_equiv`.
- Not in Quince at `05b6a89`, searched by `grep` over `theories/`:
  mapping a cone along a functor, limit preservation, completeness, an
  equalizer record, weakly initial families, a functor out of the unit
  precategory, coseparators, subobject families, and the monicity of
  equalizers and of pullbacks of monics.

**Obstacles.**

- Size is a matter of universes. "Locally small" and "small limits" are
  one universe `uh`: `C : PreCategory@{uo uh}`, shapes
  `PreGraph@{uh uh}`, index types in `Type@{uh}`. The precategory of
  sets instantiates `general_adjoint_functor` (checked). The category
  under `d` must have its hom universe pinned to `uh`, as
  `HasLimits@{_ uh _ _}` does above. Unpinned, Rocq generalises the
  comma's hom universe to a fresh `u ≥ uh`, and the statement then asks
  `C` for limits of larger shapes than `HasLimits C` supplies (seen when
  typechecking `haslimits_under`).
- `D`'s homs are in `uh` too. A morphism under `d` carries a path in
  `hom d (G c')`, so its type lives in `D`'s hom universe. Riehl's
  Theorem 4.7.3 does not ask `S` to be locally small, but here it must
  be, unless `PropResizing` lowers the path type, which is a
  proposition. Riehl's Theorem 4.7.10 asks it anyway.
- Universe names cannot be `o`, the composition notation (`pitfalls.md`).
- Limits are structure, not property. In a precategory, `Limit Dg` is
  not a proposition, so `HasLimits` chooses one limit per diagram, and
  the theorem returns a chosen adjoint. The solution set's
  factorisation, and weak initiality, are mere (`merely`). They cost
  nothing, because `hom 0 c` is shown to be a proposition before a map
  is extracted. For univalent `C` the corollary takes merely given
  solution sets. Taking merely given limits as well needs `Limit Dg` to
  be a proposition for univalent `C`, which is not in Quince.
- Riehl's Definition 4.7.7 states coseparation negatively: `f ≠ g`
  gives an `h` with `hf ≠ hg`. Passing from that to the positive form
  needs `f = g` to be ¬¬-stable, which is excluded middle. State the
  positive form (`IsCoseparating`), which Riehl's proof of 4.7.11 uses
  ("ν is a monomorphism") and which is classically equivalent.
- Riehl asks for intersections of every collection of subobjects, a
  quantifier over large families. The hint takes a well-powering
  instead, a small family of monos representing every subobject up to
  isomorphism over the base. Riehl's remark on p. 179 notes that
  completeness then gives the intersections. Mac Lane V.8, to which
  Leinster points, was not read. The proof uses only one direction of
  the isomorphism, a map from the representative.
- `IsContinuous` is a Topology class name; "one name, one statement"
  rules it out, hence `PreservesLimits`.
- `map_diagram` and `map_cocone` live in `Chain`, so `Continuity`
  imports `Chain`. Moving all three into `Diagram` is cleaner and
  touches `Chain` and `Adamek`.
- No step needs `ExcludedMiddle` or choice. `Funext` enters only
  through `ishprop_reflection`.
- Leinster's text is CC BY-NC-SA, and Riehl's PDF is free for personal
  use. Read both for statements and routes only; the node is original,
  so its proofs are written fresh.

**Split.** Three batches:

- (a) `Categories/Continuity`, with the two naturality lemmas in
  `Adjunction`, and `Categories/WeaklyInitial`, for the equalizer of a
  limit and Lemma A.1.
- (b) `Categories/Under` (`functor_point`, `under`, Lemma A.2) and
  `Categories/AdjointFunctorGeneral`, needing (a).
- (c) `Categories/Coseparator` (monics from limits, coseparating
  families, well-powerings, Lemma 4.7.11) and
  `Categories/AdjointFunctorSpecial`, needing (b).

**Checked against.** Leinster, arXiv:1612.09375v2: Corollary 2.3.7 (p. 63),
Theorem 6.3.1 (p. 158), Definition 6.3.9 and Theorem 6.3.10 (p. 162),
Theorem 6.3.13 (p. 163), Lemmas A.1 and A.2 (p. 172), in the LaTeX
source and the rendered pages. Riehl, 2nd ed., author's PDF of
2026-08-31: Lemmas 4.7.1 to 4.7.11 and Theorems 4.7.3 and 4.7.10
(pp. 175–179), in the text and the rendered pages. The
first-edition numbering, section 4.6, is inferred from the second
edition's preface, not read. Mac Lane V.8 was not read. The statements
typechecked at `05b6a89`.
