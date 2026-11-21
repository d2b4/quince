(** Sections of families over the circle. The dependent universal
    property of the circle: a section of [P : Circle -> Type] is a point
    [b] of [P base] with a path [transport P loop b = b]
    ([equiv_circle_ind]), every section being circle induction on its
    own value and [apD] at [loop] ([circle_ind_eta]). For the family of
    descent data [(X, e)] (SyntheticHomotopy/CircleDescent), the
    sections are the fixed points of [e]
    ([equiv_circle_sections_fixed_points]).

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.sections-descent-circle
    ([fixpoint-descent-data-circle], [ev-fixpoint-descent-data-circle],
    [is-equiv-ev-fixpoint-descent-data-circle]); Fredrik Bakke, Egbert
    Rijke, Vojtěch Štěpančík and the agda-unimath contributors. The
    dependent universal property, which upstream takes from
    synthetic-homotopy-theory.universal-property-circle, is proved here
    for the kernel's [Circle] from [Circle_ind_beta_loop], as Coq-HoTT's
    [Coeq_ind_eta_homotopic] (Colimits/Coeq) does for coequalizers.
    Upstream states the equivalence for any free loop with the
    dependent universal property and any family with descent data;
    here the circle is the kernel's [Circle] and the family is
    [circle_family D].

    Contents:
    1. The dependent universal property of the circle
    2. Sections as fixed points

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.sections-descent-circle
    (`fixpoint-descent-data-circle`, `ev-fixpoint-descent-data-circle`,
    `is-equiv-ev-fixpoint-descent-data-circle`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 266 upstream lines; reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Spaces.Circle.
From Quince.SyntheticHomotopy Require Import CircleDescent.

(** * 1. The dependent universal property of the circle *)

(** A section is circle induction on its value at [base] and its
    dependent action on [loop]. *)
Definition circle_ind_eta {P : Circle -> Type} (s : forall x, P x)
  : s == Circle_ind P (s base) (apD s loop).
Proof.
  snapply Circle_ind.
  1: reflexivity.
  lhs napply transport_paths_FlFr_D.
  lhs napply (whiskerL _ (Circle_ind_beta_loop _ _ _)).
  lhs napply (whiskerR (concat_p1 _)).
  napply concat_Vp.
Qed.

Definition circle_ind_uncurried (P : Circle -> Type)
  : {b : P base & transport P loop b = b} -> forall x, P x
  := fun d => Circle_ind P d.1 d.2.

Example circle_ind_uncurried_base (P : Circle -> Type) (b : P base)
  (l : transport P loop b = b)
  : circle_ind_uncurried P (b; l) base = b
  := idpath.

Instance isequiv_circle_ind_uncurried `{Funext} (P : Circle -> Type)
  : IsEquiv (circle_ind_uncurried P).
Proof.
  snapply isequiv_adjointify.
  - exact (fun s => (s base; apD s loop)).
  - intro s; symmetry; apply path_forall, circle_ind_eta.
  - intros [b l]; apply (path_sigma' _ idpath); apply Circle_ind_beta_loop.
Defined. (* computes: [equiv_circle_ind_inverse] reduces through it *)

Definition equiv_circle_ind `{Funext} (P : Circle -> Type)
  : {b : P base & transport P loop b = b} <~> (forall x, P x)
  := Build_Equiv _ _ (circle_ind_uncurried P) _.

Example equiv_circle_ind_inverse `{Funext} (P : Circle -> Type) (s : forall x, P x)
  : (equiv_circle_ind P)^-1 s = (s base; apD s loop)
  := idpath.

(** * 2. Sections as fixed points *)

(** The fixed points of the automorphism of descent data. *)
Definition circle_descent_fixed_points (D : CircleDescentData)
  := {x : D.1 & D.2 x = x}.

Example circle_descent_fixed_points_id (X : Type) (x : X)
  : circle_descent_fixed_points (X; equiv_idmap)
  := (x; idpath).

Definition equiv_circle_sections_fixed_points `{Univalence} (D : CircleDescentData)
  : circle_descent_fixed_points D <~> (forall x, circle_family D x)
  := equiv_circle_ind (circle_family D)
       oE equiv_functor_sigma_id
            (fun x => equiv_concat_l (transport_circle_family_loop D x) x).

Example equiv_circle_sections_fixed_points_base `{Univalence} (D : CircleDescentData)
  (x : D.1) (l : D.2 x = x)
  : equiv_circle_sections_fixed_points D (x; l) base = x
  := idpath.
