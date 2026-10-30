(** Images from regular-epi/mono factorisations. A factorisation of
    [u : a -> c] as a regular epi followed by a monic
    ([RegEpiMonoFactorisation]) makes its monic the image of [u]
    ([image_of_factorisation]): a factorisation of [u] through a
    subobject [S] is a commuting square from the regular epi to [S]'s
    monic, whose diagonal shows the image below [S]. A choice of such
    factorisations gives images ([images_of_factorisations]), and these
    are stable when regular epis are stable under pullback
    ([stable_images_of_factorisations]): the pullback of [u]'s monic
    along [w] is covered by a pullback of [u]'s regular epi, which maps
    into the pullback of [u] along [w], so the lift against the image of
    that pullback's projection shows [w^*(Im u) ≤ Im v]. A terminal
    object, pullbacks, such factorisations and pullback-stable regular
    epis therefore make a regular category
    ([regular_of_factorisations]). In sets the factorisation is through
    the subset of points merely hit ([hset_factorisations]).

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), Definition 4.4.2 (pp. 257), for images and their
    stability, with the factorisation of UniMath
    CategoryTheory.RegularAndExact.RegularCategory
    ([regular_epi_mono_factorization], [regular_category_im]) as the
    input; the lifting argument is written fresh.

    Contents:
    1. Factorisations and images
    2. Stability
    3. Sets

    Layer: Logic.
    Dependencies: Subobject, SubobjectPullback, SubobjectImage,
    SubobjectStable, RegularCategory, RegularEpi; Categories Category,
    MonicEpi, Terminal; Hierarchy Operations, Notations, Orders; HoTT
    Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.Categories Require Import Category MonicEpi Terminal.
From Quince.Logic Require Import Subobject SubobjectPullback SubobjectImage SubobjectStable
  RegularCategory RegularEpi.
Local Open Scope hierarchy_scope.

(** * 1. Factorisations and images *)

Record RegEpiMonoFactorisation {C : PreCategory} {a c : C} (u : hom a c) := {
  fac_mid : C ;
  fac_epi : hom a fac_mid ;
  fac_mono : hom fac_mid c ;
  fac_regular : IsRegularEpi fac_epi ;
  fac_monic : IsMonic fac_mono ;
  fac_comm : cat_comp fac_epi fac_mono = u }.

Arguments Build_RegEpiMonoFactorisation {C a c u} fac_mid fac_epi fac_mono fac_regular
  fac_monic fac_comm.
Arguments fac_mid {C a c u} _.
Arguments fac_epi {C a c u} _.
Arguments fac_mono {C a c u} _.
Arguments fac_regular {C a c u} _.
Arguments fac_monic {C a c u} _.
Arguments fac_comm {C a c u} _.

(** The monic as a subobject. *)
Definition fac_sub {C : PreCategory} {a c : C} {u : hom a c} (F : RegEpiMonoFactorisation u)
  : Subobject c
  := Build_Subobject (fac_mid F) (fac_mono F) (fac_monic F).

Example fac_sub_mor {C : PreCategory} {a c : C} {u : hom a c} (F : RegEpiMonoFactorisation u)
  : sub_mor (fac_sub F) = fac_mono F := idpath.

Definition image_of_factorisation {C : PreCategory} {a c : C} {u : hom a c}
  (F : RegEpiMonoFactorisation u) : ImageOf u.
Proof.
  refine (Build_ImageOf (fac_sub F) (fac_epi F; fac_comm F) _).
  intros S [k p].
  pose (L := regular_epi_lift (fac_epi F) (sub_mor S) k (fac_mono F) (fac_regular F)
               (sub_monic S) (fac_comm F @ p^)).
  exact (L.1; snd L.2).
Defined. (* data: the image and its factorisation are used *)

Example image_of_factorisation_sub {C : PreCategory} {a c : C} {u : hom a c}
  (F : RegEpiMonoFactorisation u) : im_sub (image_of_factorisation F) = fac_sub F := idpath.

(** A choice of factorisations gives images. *)
Definition images_of_factorisations {C : PreCategory}
  (F : forall (a c : C) (u : hom a c), RegEpiMonoFactorisation u) : Images C
  := fun a c u => image_of_factorisation (F a c u).

Example images_of_factorisations_sub {C : PreCategory}
  (F : forall (a c : C) (u : hom a c), RegEpiMonoFactorisation u) {a c : C} (u : hom a c)
  : im_sub (images_of_factorisations F a c u) = fac_sub (F a c u) := idpath.

(** * 2. Stability *)

Lemma stable_images_of_factorisations {C : PreCategory} (PB : Pullbacks C)
  (F : forall (a c : C) (u : hom a c), RegEpiMonoFactorisation u)
  (st : RegularEpiPullbackStable PB)
  : StableImages PB (images_of_factorisations F).
Proof.
  intros l i j w u.
  pose (Fu := F _ _ u).
  (* [w^*(Im u)], with projections [p1] to [l] and [p2] to [Im u]. *)
  pose (R := PB _ _ _ w (fac_mono Fu)).
  (* The pullback of [u]'s regular epi along [p2]. *)
  pose (Q := PB _ _ _ (pb_pr2 R) (fac_epi Fu)).
  pose (P := PB _ _ _ w u).
  pose (Fv := F _ _ (pb_pr1 P)).
  assert (sq : cat_comp (cat_comp (pb_pr1 Q) (pb_pr1 R)) w = cat_comp (pb_pr2 Q) u).
  { refine (assoc' _ _ _ @ ap (cat_comp (pb_pr1 Q)) (pb_square R) @ assoc _ _ _ @ _).
    refine (ap (fun z => cat_comp z (fac_mono Fu)) (pb_square Q) @ assoc' _ _ _ @ _).
    exact (ap (cat_comp (pb_pr2 Q)) (fac_comm Fu)). }
  pose (r := pb_lift P _ _ sq).
  pose (L := regular_epi_lift (pb_pr1 Q) (fac_mono Fv) (cat_comp r (fac_epi Fv)) (pb_pr1 R)
               (st _ _ _ (pb_pr2 R) (fac_epi Fu) (fac_regular Fu)) (fac_monic Fv)
               ((pb_lift_pr1 P _ _ sq)^ @ ap (cat_comp r) (fac_comm Fv)^ @ assoc _ _ _)).
  exact (L.1; snd L.2).
Qed.

(** A terminal object, pullbacks, factorisations and pullback-stable
    regular epis. *)
Definition regular_of_factorisations {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (F : forall (a c : C) (u : hom a c), RegEpiMonoFactorisation u)
  (st : RegularEpiPullbackStable PB) : IsRegular C
  := Build_IsRegular z tz PB (images_of_factorisations F)
       (stable_images_of_factorisations PB F st).

Example regular_of_factorisations_images {C : PreCategory} {z : C} (tz : IsTerminal z)
  (PB : Pullbacks C) (F : forall (a c : C) (u : hom a c), RegEpiMonoFactorisation u)
  (st : RegularEpiPullbackStable PB)
  : reg_images (regular_of_factorisations tz PB F st) = images_of_factorisations F := idpath.

(** * 3. Sets *)

Section Sets.

  Context `{Funext}.

  (** Through the points merely hit. *)
  Definition hset_factorisations (A B : HSet) (u : A -> B)
    : @RegEpiMonoFactorisation hset_precategory A B u.
  Proof.
    snrefine (Build_RegEpiMonoFactorisation (C := hset_precategory)
                (sub_dom (hset_image u)) (fun x => (u x; tr (x; idpath)))
                (sub_mor (hset_image u)) _ (sub_monic (hset_image u)) idpath).
    apply hset_regular_epi_surj. intros [y m].
    refine (Trunc_functor (-1) (fun xq : hfiber u y => (xq.1; _)) m).
    srapply path_sigma_hprop. exact xq.2.
  Defined. (* data: the factorisation is computed with *)

  Definition hset_regular_factorisations : IsRegular hset_precategory
    := regular_of_factorisations (C := hset_precategory) isterminal_unit hset_pullbacks
         hset_factorisations hset_regular_epi_pb_stable.

End Sets.

Example hset_factorisations_point `{Funext} {A B : HSet} (u : A -> B) (x : A)
  : fac_epi (hset_factorisations A B u) x = (u x; tr (x; idpath)) := idpath.

Example hset_regular_factorisations_terminal `{Funext}
  : reg_terminal hset_regular_factorisations = unit_hset := idpath.
