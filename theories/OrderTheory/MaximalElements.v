(** Maximal and strongly maximal elements of a DCPO.  Classically an
    element is maximal when nothing lies strictly above it; the
    constructive notion is strong maximality: for every [u ≪ v],
    either [u ≪ x] or [v] is Hausdorff separated from [x].  Strongly
    maximal elements are sharp, are maximal in a continuous DCPO, and
    are apart exactly when they are separated.

    Translated from UniMath.OrderTheory.DCPOs.Elements.Maximal
    (Niels van der Weide), sections 1 and 5 to 10, into the Coq-HoTT
    foundation.  Sections 2 to 4 are in HausdorffSeparated.v.

    Contents:
    1. Maximal elements [is_maximal]
    2. Strongly maximal elements [is_strongly_maximal],
       [strongly_maximal]
    3. Strongly maximal elements are sharp
    4. The apartness on strongly maximal elements
    5. In a continuous DCPO, strongly maximal elements are maximal
    6. Strong maximality through a basis
    7. Apart strongly maximal elements are separated

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, WayBelow,
    ScottTopology, IntrinsicApartness, ContinuousDCPO, DCPOBasis,
    SharpElements, HausdorffSeparated, HoTT Basics, Types, Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs WayBelow ScottTopology IntrinsicApartness
  ContinuousDCPO DCPOBasis SharpElements HausdorffSeparated.

Local Open Scope dcpo_scope.

(** * 1. Maximal elements *)

Definition is_maximal `{Funext} {X : DCPO} (x : X) : Type :=
  forall y : X, x ⊑ y -> y ⊑ x.

Global Instance ishprop_is_maximal `{Funext} {X : DCPO} (x : X) : IsHProp (is_maximal x).
Proof.
  unfold is_maximal. exact _.
Qed.

(** * 2. Strongly maximal elements *)

Definition is_strongly_maximal `{Funext} {X : DCPO} (x : X) : Type :=
  forall u v : X, u ≪ v -> hor (u ≪ x) (is_hausdorff_separated v x).

Global Instance ishprop_is_strongly_maximal `{Funext} {X : DCPO} (x : X)
  : IsHProp (is_strongly_maximal x).
Proof.
  unfold is_strongly_maximal. exact _.
Qed.

Definition strongly_maximal `{Funext} (X : DCPO) : Type :=
  { x : X & is_strongly_maximal x }.

Definition path_strongly_maximal `{Funext} {X : DCPO} {x y : strongly_maximal X}
    (p : x.1 = y.1) : x = y := path_sigma_hprop x y p.

Global Instance ishset_strongly_maximal `{Funext} (X : DCPO) : IsHSet (strongly_maximal X).
Proof.
  unfold strongly_maximal. exact _.
Qed.

Section StronglyMaximal.

  Context `{Funext} {X : DCPO}.

  (** * 3. Strongly maximal elements are sharp *)

  Lemma is_sharp_is_strongly_maximal {x : X} (Hx : is_strongly_maximal x) : is_sharp x.
  Proof.
    intros u v p. refine (Trunc_rec _ (Hx u v p)). intros [q | q].
    - exact (tr (inl q)).
    - exact (tr (inr (is_hausdorff_separated_not_le q))).
  Qed.

  (** * 4. The apartness on strongly maximal elements *)

  Definition is_strongly_maximal_tight_apart (CX : continuous_dcpo_struct X) {x y : X}
      (Hx : is_strongly_maximal x) (Hy : is_strongly_maximal y) (p : ~ apart x y)
    : x = y :=
    is_sharp_tight_apart CX (is_sharp_is_strongly_maximal Hx)
      (is_sharp_is_strongly_maximal Hy) p.

  Definition is_strongly_maximal_cotransitive_apart (CX : continuous_dcpo_struct X)
      {x y z : X} (Hz : is_strongly_maximal z) (p : apart x y)
    : hor (apart x z) (apart y z) :=
    is_sharp_cotransitive_apart CX (is_sharp_is_strongly_maximal Hz) p.

  (** * 5. In a continuous DCPO, strongly maximal elements are maximal *)

  Lemma is_maximal_is_strongly_maximal (CX : continuous_dcpo_struct X) {x : X}
      (Hx : is_strongly_maximal x)
    : is_maximal x.
  Proof.
    intros y p. apply (continuous_le_via_approximation_from CX). intros z q.
    refine (Trunc_rec _ (Hx z y q)). intros [r | r].
    - exact r.
    - destruct (is_hausdorff_separated_not_le (symm_is_hausdorff_separated r) p).
  Qed.

  Lemma path_strongly_maximal_le (CX : continuous_dcpo_struct X)
      {x y : strongly_maximal X} (p : x.1 ⊑ y.1)
    : x = y.
  Proof.
    apply path_strongly_maximal. apply (dcpo_antisymm X).
    - exact p.
    - exact (is_maximal_is_strongly_maximal CX x.2 _ p).
  Qed.

  (** Two strongly maximal elements with a common upper bound are equal. *)
  Lemma path_strongly_maximal_bound (CX : continuous_dcpo_struct X)
      {x y : strongly_maximal X} (z : X) (p : x.1 ⊑ z) (q : y.1 ⊑ z)
    : x = y.
  Proof.
    apply path_strongly_maximal.
    refine (dcpo_antisymm X _ _ p (is_maximal_is_strongly_maximal CX x.2 _ p) @ _).
    exact (dcpo_antisymm X _ _ q (is_maximal_is_strongly_maximal CX y.2 _ q))^.
  Qed.

  (** * 6. Strong maximality through a basis *)

  Lemma is_strongly_maximal_from_basis (B : dcpo_basis X) {x : X}
      (HB : forall i j : B, B i ≪ B j -> hor (B i ≪ x) (is_hausdorff_separated (B j) x))
    : is_strongly_maximal x.
  Proof.
    intros u v p.
    refine (Trunc_rec _ (basis_unary_interpolation B p)). intros [i [q1 q2]].
    refine (Trunc_rec _ (basis_unary_interpolation B q2)). intros [j [r1 r2]].
    refine (Trunc_rec _ (HB i j r1)). intros [s | s].
    - exact (tr (inl (trans_way_below q1 s))).
    - exact (tr (inr (is_hausdorff_separated_le (way_below_le r2) s))).
  Qed.

  Definition is_strongly_maximal_iff_basis (B : dcpo_basis X) (x : X)
    : is_strongly_maximal x
      <~> (forall i j : B, B i ≪ B j -> hor (B i ≪ x) (is_hausdorff_separated (B j) x)) :=
    equiv_iff_hprop (fun Hx i j p => Hx (B i) (B j) p) (is_strongly_maximal_from_basis B).

  (** * 7. Apart strongly maximal elements are separated *)

  Lemma strongly_maximal_apart_separated (CX : continuous_dcpo_struct X) {x y : X}
      (Hx : is_strongly_maximal x) (Hy : is_strongly_maximal y) (p : apart x y)
    : is_hausdorff_separated x y.
  Proof.
    revert p. refine (Trunc_rec _). intros [p | p].
    - refine (Trunc_rec _ (not_specializes_to_approximant CX p)). intros [b [q1 q2]].
      refine (Trunc_rec _ (Hy b x q1)). intros [r | r].
      + destruct (q2 (way_below_le r)).
      + exact r.
    - refine (Trunc_rec _ (not_specializes_to_approximant CX p)). intros [b [q1 q2]].
      refine (Trunc_rec _ (Hx b y q1)). intros [r | r].
      + destruct (q2 (way_below_le r)).
      + exact (symm_is_hausdorff_separated r).
  Qed.

End StronglyMaximal.
