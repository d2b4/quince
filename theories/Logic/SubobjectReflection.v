(** The subobject fibration reflected in the codomain fibration. The
    inclusion [sub_incl] of monos into arrows lies over the base and
    keeps cartesian morphisms ([iscartesian_sub_incl]): a morphism of
    the subobject fibration that is cartesian is a pullback square.
    A fibred left adjoint to it is given here by its universal arrows
    ([SubReflection]): for every arrow [f : a -> b] a subobject [L f]
    of [b] and a vertical unit [f -> L f] through which every arrow
    morphism from [f] to a monic factors uniquely; it gives a functor
    ([refl_functor]) and an adjunction with vertical unit and counit
    ([refl_adjunction], [refl_counit_vertical]), and it is fibred when
    that functor keeps cartesian morphisms ([IsFibredReflection]).
    Images give a reflection ([image_reflection]), fibred exactly when
    they are stable ([isfibred_image_reflection_iff]); a reflection
    gives images ([reflection_images]), stable when it is fibred. So a
    category with a terminal object and pullbacks is regular exactly
    when the inclusion has a fibred left adjoint
    ([regular_iff_fibred_reflection]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Theorem 4.4.4, pp. 258-260: for [B] with finite
    limits, "(i) The category B is regular" is equivalent to "(ii) The
    inclusion functor Sub(B) ↪ B^→ (obtained by choosing
    representatives) has a fibred left adjoint", an equivalence the
    proof leaves "as an exercise"; Definition 1.8.6, pp. 83-84 (a
    fibred adjunction: fibred functors with vertical unit and counit
    satisfying the triangle identities); and the proof of Lemma 1.8.9,
    pp. 86-88, which builds the left adjoint from vertical universal
    arrows. Differences: subobjects are not quotiented, so the
    inclusion is that of Jacobs's [Mono(B)] and needs no choice of
    representatives; the left adjoint is given by its vertical
    universal arrows, from which the functor and the adjunction are
    built, rather than as a functor over [B]; "finite limits" is a
    terminal object and chosen pullbacks.

    Contents:
    1. The inclusion
    2. Reflections and the adjunction they give
    3. The reflection of images
    4. Images from a reflection
    5. Theorem 4.4.4, (i) <-> (ii)

    Layer: Logic.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction Comma
  Equalizer Terminal CartesianMorphism CodomainFibration.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectStable
  RegularCategory SubobjectFibration.
Local Open Scope hierarchy_scope.

(** * 1. The inclusion *)

Section Inclusion.

  Context {C : PreCategory}.

  (** A subobject [S] of [I] as the arrow [sub_mor S]. *)
  Definition sub_incl_ob (X : sub_total C) : arrow_category C
    := (sub_dom X.2; (X.1; sub_mor X.2)).

  (** A morphism as its square: the factorisation on top, the base
      map below. *)
  Definition sub_incl_mor {X Y : sub_total C} (m : hom X Y)
    : hom (sub_incl_ob X) (sub_incl_ob Y)
    := arrow_mor m.2.1 m.1 m.2.2.

  Definition sub_incl : Functor (sub_total C) (arrow_category C).
  Proof.
    snapply (Build_Functor _ _ sub_incl_ob (fun X Y m => sub_incl_mor m)).
    - intro X. apply path_arrow_mor. reflexivity.
    - intros X Y Z m n. apply path_arrow_mor. reflexivity.
  Defined. (* data: a functor computed with *)

  (** A cartesian morphism of the subobject fibration is a pullback
      square. *)
  Lemma ispullback_sub_cartesian {I J : C} {S : Subobject I} {T : Subobject J}
    (f : @hom (sub_total C) _ (I; S) (J; T)) (H : IsCartesian (sub_proj C) f)
    : IsPullback (sub_mor T) f.1 f.2.1 (sub_mor S).
  Proof.
    refine (f.2.2, _). intros d x y e.
    pose (z := subcartesian_of_iscartesian f H d y (x; e)).
    srefine (contr_inhabited_hprop _ _).
    - apply hprop_allpath. intros [w [wp ws]] [w' [wp' ws']].
      apply path_sigma_hprop. exact (sub_monic S _ w w' (ws @ ws'^)).
    - refine (z.1; (_, z.2)). apply (sub_monic T).
      refine (assoc' _ _ _ @ ap (cat_comp z.1) f.2.2 @ assoc _ _ _ @ _).
      exact (ap (fun k => cat_comp k f.1) z.2 @ e^).
  Qed.

  (** The inclusion is a fibred functor. *)
  Lemma iscartesian_sub_incl {I J : C} {S : Subobject I} {T : Subobject J}
    (f : @hom (sub_total C) _ (I; S) (J; T)) (H : IsCartesian (sub_proj C) f)
    : IsCartesian codomain_functor (fmor sub_incl f).
  Proof. exact (iscartesian_pullback f.2.2 (ispullback_sub_cartesian f H)). Qed.

End Inclusion.

Arguments sub_incl C : clear implicits.

(** Over the base: the codomain of the arrow is the object. *)
Example sub_incl_over {C : PreCategory} (X : sub_total C)
  : codomain_functor (sub_incl C X) = sub_proj C X := idpath.

Example sub_incl_over_mor {C : PreCategory} {X Y : sub_total C} (m : hom X Y)
  : fmor codomain_functor (fmor (sub_incl C) m) = fmor (sub_proj C) m := idpath.

(** * 2. Reflections and the adjunction they give *)

Section Reflection.

  Context (C : PreCategory).

  (** The left adjoint by its universal arrows: a subobject [L x] of
      the codomain of [x], a unit over the identity, and a unique
      factorisation of every arrow morphism into a monic. *)
  Record SubReflection := {
    refl_sub : forall x : arrow_category C, Subobject x.2.1 ;
    refl_unit : forall x : arrow_category C,
      hom x (sub_incl C ((x.2.1; refl_sub x) : sub_total C)) ;
    refl_unit_vertical : forall x : arrow_category C,
      fmor codomain_functor (refl_unit x) = cat_id x.2.1 ;
    refl_universal : forall (x : arrow_category C) (Y : sub_total C)
      (g : hom x (sub_incl C Y)),
      Contr {m : hom ((x.2.1; refl_sub x) : sub_total C) Y
             & cat_comp (refl_unit x) (fmor (sub_incl C) m) = g} }.

End Reflection.

Arguments refl_sub {C} _ _.
Arguments refl_unit {C} _ _.
Arguments refl_unit_vertical {C} _ _.
Arguments refl_universal {C} _ _ _ _.

Section Universal.

  Context {C : PreCategory} {x : arrow_category C} {S : Subobject x.2.1}
    (η : hom x (sub_incl C ((x.2.1; S) : sub_total C)))
    (v : fmor codomain_functor η = cat_id x.2.1).

  (** Through a vertical unit, a factorisation lies over the arrow
      morphism's base map. *)
  Lemma vertical_factor_base {Y : sub_total C} {g : hom x (sub_incl C Y)}
    (m : hom ((x.2.1; S) : sub_total C) Y) (e : cat_comp η (fmor (sub_incl C) m) = g)
    : m.1 = snd g.1.
  Proof.
    refine ((id_left m.1)^ @ ap (fun k => cat_comp k m.1) v^ @ _).
    exact (ap (fun h => snd h.1) e).
  Qed.

  (** So a factorisation, once it exists, is unique. *)
  Lemma contr_vertical_factor {Y : sub_total C} {g : hom x (sub_incl C Y)}
    (m : {m : hom ((x.2.1; S) : sub_total C) Y & cat_comp η (fmor (sub_incl C) m) = g})
    : Contr {m : hom ((x.2.1; S) : sub_total C) Y & cat_comp η (fmor (sub_incl C) m) = g}.
  Proof.
    srefine (contr_inhabited_hprop _ _).
    - apply hprop_allpath. intros [n e] [n' e']. apply path_sigma_hprop.
      apply path_sub_total_hom. exact (vertical_factor_base n e @ (vertical_factor_base n' e')^).
    - exact m.
  Qed.

End Universal.

Section Functor.

  Context {C : PreCategory} (R : SubReflection C).

  (** The object [(b, L x)] of the total category. *)
  Definition refl_ob (x : arrow_category C) : sub_total C := (x.2.1; refl_sub R x).

  (** The factorisation of [g] through the unit. *)
  Definition refl_factor {x : arrow_category C} {Y : sub_total C} (g : hom x (sub_incl C Y))
    : hom (refl_ob x) Y
    := (@center _ (refl_universal R x Y g)).1.

  Definition refl_factor_comm {x : arrow_category C} {Y : sub_total C}
    (g : hom x (sub_incl C Y))
    : cat_comp (refl_unit R x) (fmor (sub_incl C) (refl_factor g)) = g
    := (@center _ (refl_universal R x Y g)).2.

  Definition refl_factor_base {x : arrow_category C} {Y : sub_total C}
    (g : hom x (sub_incl C Y)) : (refl_factor g).1 = snd g.1
    := vertical_factor_base _ (refl_unit_vertical R x) _ (refl_factor_comm g).

  (** On a morphism [g : x -> y], the codomain part of [g], the
      factorisation of [g] followed by the unit at [y] showing that it
      is a morphism. *)
  Definition refl_mor {x y : arrow_category C} (g : hom x y) : hom (refl_ob x) (refl_ob y)
    := (snd g.1;
        factors_path (refl_factor (cat_comp g (refl_unit R y))).2
          (ap (cat_comp (sub_mor (refl_sub R x)))
              (refl_factor_base (cat_comp g (refl_unit R y)) @ ap (cat_comp (snd g.1)) (refl_unit_vertical R y)
               @ id_right _))).

  Lemma refl_mor_factor {x y : arrow_category C} (g : hom x y)
    : refl_mor g = refl_factor (cat_comp g (refl_unit R y)).
  Proof.
    apply path_sub_total_hom. symmetry.
    exact (refl_factor_base (cat_comp g (refl_unit R y)) @ ap (cat_comp (snd g.1)) (refl_unit_vertical R y) @ id_right _).
  Qed.

  Definition refl_functor : Functor (arrow_category C) (sub_total C).
  Proof.
    snapply (Build_Functor _ _ refl_ob (fun x y g => refl_mor g)).
    - intro x. apply path_sub_total_hom. reflexivity.
    - intros x y w g h. apply path_sub_total_hom. reflexivity.
  Defined. (* data: a functor computed with *)

  Definition refl_unit_nat : NatTrans (functor_identity _) (functor_compose refl_functor (sub_incl C)).
  Proof.
    snapply Build_NatTrans.
    - exact (refl_unit R).
    - intros x y g. cbn.
      exact ((refl_factor_comm _)^ @ ap (fun m => cat_comp _ (fmor (sub_incl C) m)) (refl_mor_factor g)^).
  Defined. (* data: its components are the units *)

  (** The counit at [(I, S)]: the factorisation of the identity of
      [sub_mor S]. *)
  Definition refl_counit_nat
    : NatTrans (functor_compose (sub_incl C) refl_functor) (functor_identity _).
  Proof.
    snapply Build_NatTrans.
    - intro Y. exact (refl_factor (cat_id (sub_incl C Y))).
    - intros X Y m. apply path_sub_total_hom. cbn.
      refine (ap (cat_comp m.1) (refl_factor_base (cat_id (sub_incl C Y))) @ _).
      refine (id_right _ @ (id_left _)^ @ _).
      exact (ap (fun k => cat_comp k m.1) (refl_factor_base (cat_id (sub_incl C X)))^).
  Defined. (* data: its components are factorisations *)

  Definition refl_adjunction : Adjunction refl_functor (sub_incl C).
  Proof.
    snapply Build_Adjunction.
    - exact refl_unit_nat.
    - exact refl_counit_nat.
    - intro x. apply path_sub_total_hom. cbn.
      refine (ap (cat_comp _) (refl_factor_base (cat_id (sub_incl C (refl_ob x))))
              @ id_right _ @ _).
      exact (refl_unit_vertical R x).
    - intro Y. exact (refl_factor_comm _).
  Defined. (* data: unit and counit *)

  (** The counit is vertical too. *)
  Lemma refl_counit_vertical (Y : sub_total C)
    : fmor (sub_proj C) (adj_counit refl_adjunction Y) = cat_id Y.1.
  Proof. exact (refl_factor_base _). Qed.

End Functor.

Example refl_functor_fobj {C : PreCategory} (R : SubReflection C) (x : arrow_category C)
  : refl_functor R x = ((x.2.1; refl_sub R x) : sub_total C) := idpath.

Example refl_functor_base {C : PreCategory} (R : SubReflection C) {x y : arrow_category C}
  (g : hom x y) : (fmor (refl_functor R) g).1 = fmor codomain_functor g := idpath.

Example refl_adjunction_unit {C : PreCategory} (R : SubReflection C) (x : arrow_category C)
  : adj_unit (refl_adjunction R) x = refl_unit R x := idpath.

(** A fibred reflection: its functor keeps cartesian morphisms. *)
Definition IsFibredReflection {C : PreCategory} (R : SubReflection C) : Type
  := forall (x y : arrow_category C) (g : hom x y),
       IsCartesian codomain_functor g -> IsCartesian (sub_proj C) (fmor (refl_functor R) g).

Definition FibredReflection (C : PreCategory) : Type
  := {R : SubReflection C & IsFibredReflection R}.

Example isfibredreflection_unfold {C : PreCategory} (R : SubReflection C)
  (F : IsFibredReflection R) {x y : arrow_category C} (g : hom x y)
  (H : IsCartesian codomain_functor g)
  : IsCartesian (sub_proj C) (fmor (refl_functor R) g) := F x y g H.

(** * 3. The reflection of images *)

Section ImageReflection.

  Context {C : PreCategory} (PB : Pullbacks C) (IM : Images C).

  (** The unit: [x.2.2] factors through its image. *)
  Definition image_unit (x : arrow_category C)
    : hom x (sub_incl C ((x.2.1; im_sub (IM _ _ x.2.2)) : sub_total C))
    := arrow_mor (im_factor (IM _ _ x.2.2)).1 (cat_id x.2.1)
         ((im_factor (IM _ _ x.2.2)).2 @ (id_right _)^).

  (** If [x.2.2 · u] factors through [T], so does [im x.2.2 · u]. *)
  Definition image_factor (x : arrow_category C) (Y : sub_total C) (g : hom x (sub_incl C Y))
    : hom ((x.2.1; im_sub (IM _ _ x.2.2)) : sub_total C) Y
    := sub_total_mor (snd g.1)
         (pull_factors PB (snd g.1) (im_least _ _ (factors_pull PB (snd g.1) (fst g.1; g.2)))).

  Lemma image_factor_comm (x : arrow_category C) (Y : sub_total C) (g : hom x (sub_incl C Y))
    : cat_comp (image_unit x) (fmor (sub_incl C) (image_factor x Y g)) = g.
  Proof.
    apply path_arrow_mor. apply path_prod'; cbn.
    - apply (sub_monic Y.2).
      refine (assoc' _ _ _ @ ap (cat_comp _) (image_factor x Y g).2.2 @ assoc _ _ _ @ _).
      exact (ap (fun k => cat_comp k (snd g.1)) (im_factor (IM _ _ x.2.2)).2 @ g.2^).
    - exact (id_left _).
  Qed.

  Definition image_reflection : SubReflection C.
  Proof.
    snapply (Build_SubReflection C (fun x => im_sub (IM _ _ x.2.2)) image_unit).
    - intro x. reflexivity.
    - intros x Y g. apply (contr_vertical_factor (image_unit x) idpath).
      exact (image_factor x Y g; image_factor_comm x Y g).
  Defined. (* data: the reflection is the image *)

  (** Stable images give a fibred reflection: along a pullback square,
      the pullback of the image lies below the image. *)
  Lemma isfibred_image_reflection (st : StableImages PB IM)
    : IsFibredReflection image_reflection.
  Proof.
    intros [a [b f]] [a' [b' f']] [[k v] sq] H.
    apply (snd (iscartesian_sub_iff _ PB)). cbn.
    refine (sub_le_trans (st _ _ _ v f') _).
    apply (im_least _).
    pose (P := pullback_iscartesian sq H).
    pose (c := @center _ (snd P _ (pb_pr2 (PB _ _ _ v f')) (pb_pr1 (PB _ _ _ v f'))
                            (pb_square _)^)).
    exact (factors_path (factors_precomp c.1 (im_factor (IM _ _ f))) (snd c.2)).
  Qed.

End ImageReflection.

Example image_reflection_sub {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
  (x : arrow_category C) : refl_sub (image_reflection PB IM) x = im_sub (IM _ _ x.2.2)
  := idpath.

(** * 4. Images from a reflection *)

Section ReflectionImages.

  Context {C : PreCategory} (R : SubReflection C).

  (** The image of [f] is its reflection: [f] factors through it by the
      unit, and below every monic [f] factors through by the
      universal property. *)
  Definition reflection_image {a b : C} (f : hom a b) : ImageOf f
    := Build_ImageOf (refl_sub R (a; (b; f)))
         (fst (refl_unit R (a; (b; f))).1;
          (refl_unit R (a; (b; f))).2 @ ap (cat_comp f) (refl_unit_vertical R (a; (b; f)))
          @ id_right f)
         (fun S h =>
            let g : hom ((a; (b; f)) : arrow_category C) (sub_incl C ((b; S) : sub_total C))
              := arrow_mor h.1 (cat_id b) (h.2 @ (id_right f)^) in
            sub_le_of_vertical (refl_factor R g)
              (refl_factor_base R g)).

  Definition reflection_images : Images C := fun a c u => reflection_image u.

  (** A pullback square read the other way round. *)
  Lemma ispullback_swap {a b c P : C} {f : hom a c} {g : hom b c} {p1 : hom P a} {p2 : hom P b}
    (H : IsPullback f g p1 p2) : IsPullback g f p2 p1.
  Proof.
    refine ((fst H)^, _). intros d h k e.
    refine (contr_equiv' _ (equiv_functor_sigma_id (fun _ => equiv_prod_symm _ _))).
    exact (snd H d k h e^).
  Qed.

  (** A fibred reflection gives stable images. *)
  Lemma reflection_stable (PB : Pullbacks C) (F : IsFibredReflection R)
    : StableImages PB reflection_images.
  Proof.
    intros l i j w u.
    pose (g := @arrow_mor C _ l i j (pb_pr1 (PB _ _ _ w u)) u (pb_pr2 (PB _ _ _ w u)) w
                 (pb_square _)^).
    pose (H := iscartesian_pullback (pb_square (PB _ _ _ w u))^ (ispullback_swap (pb_ispullback (PB _ _ _ w u)))).
    exact (fst (iscartesian_sub_iff _ PB) (F _ _ g H)).
  Qed.

End ReflectionImages.

Example reflection_image_sub {C : PreCategory} (R : SubReflection C) {a b : C} (f : hom a b)
  : im_sub (reflection_image R f) = refl_sub R ((a; (b; f)) : arrow_category C) := idpath.

(** The reflection of images is fibred exactly when they are stable. *)
Theorem isfibred_image_reflection_iff {C : PreCategory} (PB : Pullbacks C) (IM : Images C)
  : IsFibredReflection (image_reflection PB IM) <-> StableImages PB IM.
Proof.
  split.
  - exact (reflection_stable (image_reflection PB IM) PB).
  - exact (isfibred_image_reflection PB IM).
Qed.

(** * 5. Theorem 4.4.4, (i) <-> (ii) *)

(** With a terminal object and pullbacks, a category is regular exactly
    when the inclusion of monos into arrows has a fibred left
    adjoint. *)
Theorem regular_iff_fibred_reflection {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C)
  : IsRegular C <-> FibredReflection C.
Proof.
  split.
  - intro R. exact (image_reflection (reg_pullbacks R) (reg_images R);
                    isfibred_image_reflection _ _ (reg_stable R)).
  - intros [R F]. exact (Build_IsRegular z tz PB (reflection_images R) (reflection_stable R PB F)).
Qed.

(** The subsets of a set: its images give the fibred reflection. *)
Definition hset_fibred_reflection `{Funext} : FibredReflection hset_precategory
  := (image_reflection hset_pullbacks hset_images;
      isfibred_image_reflection _ _ hset_stable_images).

Example hset_fibred_reflection_sub `{Funext} {A B : HSet} (f : A -> B)
  : refl_sub hset_fibred_reflection.1 ((A; (B; f)) : arrow_category hset_precategory)
    = hset_image f := idpath.
