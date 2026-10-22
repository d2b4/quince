(** An abelian precategory is an abelian epi-stable wild category. With
    paths as 2-cells it is a strong wild 1-category ([WildPreCategory]),
    enriched in abelian groups through its preadditive structure
    ([WildAbEnriched]); the pullback of [AbelianPullback], the kernel of
    the difference map out of a direct sum, is a wild pullback, and the
    pullback of an epi is epi there. So the diagram lemmas of
    [WildFourLemma], [WildThreeByThree], [WildDiagramLemmas] and
    [WildBabyDragon] hold in every abelian precategory.

    The notions agree: with paths as 2-cells, [IsEpi] and [IsMonic] are
    [Epic] and [Monic] by definition, and a pair is exact in the sense
    of [Exact], the map into the kernel being epi, exactly when it is
    exact by generalized elements in the sense of [WildAbEpiStable],
    since both are the existence of covers ([exact_cover],
    [exact_of_covers]).

    Original: this file relates Quince's two developments of exactness,
    section 7's abelian precategories (after UniMath) and the abelian
    epi-stable wild categories (after Coq-HoTT WildCat.AbEpiStable).

    Contents:
    1. Pullbacks
    2. Abelian epi-stable structure
    3. Epis, monos and exact pairs

    Layer: Categories.
    Dependencies: Categories Category, ZeroObject, MonicEpi, Preadditive,
    PreadditiveKernel, Additive, Abelian, AbelianPullback, Exact,
    Equalizer, WildCore, WildGroupoid, WildPaths, WildPreCategory,
    WildPullbacks, WildEpiStable, WildAbGroup0Gpd, WildAbEnriched,
    WildAbEpiStable; Hierarchy Operations, Notations; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Categories Require Import Category ZeroObject MonicEpi Preadditive
  PreadditiveKernel Additive Abelian AbelianPullback Exact Equalizer WildCore WildGroupoid
  WildPaths WildPreCategory WildPullbacks WildEpiStable WildAbGroup0Gpd WildAbEnriched
  WildAbEpiStable.

Local Open Scope wild_scope.
Local Open Scope hierarchy_scope.

Section AbelianEpiStable.

  Local Existing Instances is2graph_paths is1cat_isprecategory.

  Context (A : Abelian).

  (** * 1. Pullbacks *)

  (** The pullback of [AbelianPullback]: its corecursor and beta laws
      are the centre of the contractible type of factorizations, and two
      maps agreeing on both projections are both in that type. *)
  Definition catpullback_abelian {a b c : A} (f : hom a c) (g : hom b c)
    : CatPullback f g.
  Proof.
    pose proof (ispullback_pb A f g) as P.
    snapply (Build_CatPullback f g (pb_ob A f g) (pb_pr1 A f g) (pb_pr2 A f g)
               (pb_comm A f g)).
    - intros z [h [k p]]. exact (@center _ (snd P z h k p)).1.
    - intros z [h [k p]]. exact (fst (@center _ (snd P z h k p)).2).
    - intros z [h [k p]]. exact (snd (@center _ (snd P z h k p)).2).
    - intros z j k p q; cbn in *.
      refine (ap pr1 (@path_contr _ (snd P z _ _ _) (j; (p, q)) (k; (idpath, idpath)))).
      exact (assoc' _ _ _ @ ap (cat_comp k) (pb_comm A f g) @ assoc _ _ _).
  Defined. (* data: a pullback, computed with *)

  Example cat_pb_abelian {a b c : A} (f : hom a c) (g : hom b c)
    : @cat_pb A _ _ _ _ _ a b c f g (catpullback_abelian f g) = pb_ob A f g
    := idpath.

  Global Instance haspullbacks_abelian : HasPullbacks A
    := fun a b c f g => catpullback_abelian f g.

  Example cat_pb_pr2_abelian {a b c : A} (f : hom a c) (g : hom b c)
    : @cat_pb_pr2 A _ _ _ _ _ a b c f g (has_pullbacks f g) = pb_pr2 A f g
    := idpath.

  (** * 2. Abelian epi-stable structure *)

  (** With paths as 2-cells, [IsEpi] and [IsMonic] are [Epic] and
      [Monic]. *)
  Definition epic_isepi {a b : A} (f : hom a b) (e : IsEpi f) : Epic f := e.

  Definition isepi_epic {a b : A} (f : hom a b) `{e : !Epic f} : IsEpi f := e.

  Definition monic_ismonic {a b : A} (f : hom a b) (m : IsMonic f) : Monic f := m.

  Definition ismonic_monic {a b : A} (f : hom a b) `{m : !Monic f} : IsMonic f := m.

  Example epic_id_abelian (a : A) : epic_isepi (cat_id a) (isepi_id a) = isepi_id a
    := idpath.

  Example monic_id_abelian (a : A) : ismonic_monic (cat_id a) (m := ismonic_id a) = ismonic_id a
    := idpath.

  Global Instance isepistable_abelian : IsEpiStable A.
  Proof.
    snapply Build_IsEpiStable.
    - exact _.
    - intros a b c f g e. exact (epic_isepi _ (isepi_pb_pr2 A f g (isepi_epic f))).
  Defined. (* data: an epi-stable structure, computed with *)

  Global Instance isabepistable_abelian : IsAbEpiStable A := {}.

  (** The zero of the enrichment is the preadditive zero. *)
  Example zero_abelian (x z : A) : (0 : hom x z) = pa_zero A x z
    := idpath.

  (** * 3. Epis, monos and exact pairs *)

  Lemma zero_arrow_abelian (x z : A) : zero_arrow (ad_zero A) x z = 0.
  Proof. exact (zero_arrow_unit (ad_zero A) x z). Qed.

  Definition catisabexact_isexact {x y z : A} (f : hom x y) (g : hom y z) (E : IsExact A f g)
    : CatIsAbExact f g.
  Proof.
    snapply Build_CatIsAbExact.
    - exact (exact_zero E @ zero_arrow_abelian x z).
    - intros P b p.
      pose (K := exact_cover E b (p @ (zero_arrow_abelian P z)^)).
      exact (cover_ob K; ((cover_epi K; epic_isepi _ (cover_isepi K));
               (cover_lift K; cover_comm K))).
  Defined. (* data: an exact pair, computed with *)

  Example isabcomplex_isexact {x y z : A} (f : hom x y) (g : hom y z) (E : IsExact A f g)
    : isabcomplex (CatIsAbExact := catisabexact_isexact f g E)
      = exact_zero E @ zero_arrow_abelian x z
    := idpath.

  Example isabexact_isexact_ob {x y z P : A} (f : hom x y) (g : hom y z) (E : IsExact A f g)
    (b : hom P y) (p : cat_comp b g $== 0)
    : (@isabexact _ _ _ _ _ _ _ _ _ _ f g (catisabexact_isexact f g E) P b p).1
      = cover_ob (exact_cover E b (p @ (zero_arrow_abelian P z)^))
    := idpath.

  Theorem isexact_catisabexact {x y z : A} (f : hom x y) (g : hom y z)
    `{E : !CatIsAbExact f g}
    : IsExact A f g.
  Proof.
    snapply exact_of_covers.
    - exact (isabcomplex (CatIsAbExact := E) @ (zero_arrow_abelian x z)^).
    - intros d b p.
      destruct (isabexact (CatIsAbExact := E) d b (p @ zero_arrow_abelian d z))
        as [P' [e [b' l]]].
      exact {| cover_ob := P' ; cover_epi := hom_epi e ; cover_lift := b' ;
               cover_isepi := isepi_epic (hom_epi e) ; cover_comm := l |}.
  Qed.

End AbelianEpiStable.
