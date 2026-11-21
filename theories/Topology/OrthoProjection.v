(** The orthogonal projection onto a closed subspace of a Hilbert
    space. The orthogonal complement of a subset [M] of a real inner
    product space is the subspace of vectors orthogonal to all of [M].
    A point [y] of a subspace [M] is nearest to [x] exactly when
    [x - y] lies in the complement; then [y = x] when [x] lies in [M],
    Pythagoras [‖x‖² = ‖y‖² + ‖x - y‖²] holds, and a map nearest at
    every point is idempotent and commutes with subtraction. A
    decomposition [a + b] with [a] in [M] and [b] in its complement is
    unique. In a Hilbert space,
    for [M] closed, the nearest point of [NearestExists] gives the
    projection [ortho_proj x]: it lies in [M], [x - ortho_proj x] is
    orthogonal to [M], so [x] is [ortho_proj x + (x - ortho_proj x)],
    and [ortho_proj x] is the one point of [M] with that property; the
    projection fixes [M], is idempotent and linear, and satisfies
    Pythagoras' [‖x‖² = ‖P x‖² + ‖x - P x‖²], so [‖P x‖ ≤ ‖x‖].

    The projection inherits [NearestExists]'s section hypotheses,
    [ExcludedMiddle] and countable choice for families of sets
    ([HasTrChoice 0 nat]); sections 1 to 3 use no choice and no
    completeness.

    Original; the statements are the textbook ones (Kreyszig,
    Introductory Functional Analysis with Applications, sections 3.3
    and 3.4, theorem 3.3-4 and the projection of 3.3), with FormalML's
    ProbTheory/OrthoProject ([ortho_projection_hilbert], Apache-2.0, at
    8ee433dc: the unique nearest point of a complete subspace of a
    pre-Hilbert space, where here the subspace is closed in a Hilbert
    space) and Mathlib's [Submodule.starProjection] (at 56a00585, the
    projection as a map of the whole space; the [orthogonalProjection]
    read before is deprecated there and maps into the subspace) read
    for the statement shapes; FormalML's CertRL/LM/hilbert is LGPL-3
    and was not used.

    Contents:
    1. The orthogonal complement
    2. Nearest points of a subspace
    3. Orthogonal decompositions are unique
    4. The orthogonal projection onto a closed subspace
    5. Linearity
    6. Pythagoras

    Layer: Topology.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Operations Notations Monoid Group OrderedSquares Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Algebra Require Import Subgroup Module Submodule Convex.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space Metric Compact InnerNorm Hilbert Parallelogram
  NearestPoint NearestExists.

Local Open Scope hierarchy_scope.

(** * 1. The orthogonal complement *)

Section Complement.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Definition orthogonal_complement `{ua : Univalence} (M : V -> HProp) : V -> HProp
    := fun v => Build_HProp (forall z : V, M z -> ip v z = 0).

  Example orthogonal_complement_at `{ua : Univalence} (M : V -> HProp) (v : V)
    : orthogonal_complement M v = Build_HProp (forall z : V, M z -> ip v z = 0)
    := idpath.

  Global Instance issubmodule_orthogonal_complement `{lem : ExcludedMiddle} `{ua : Univalence}
      (M : V -> HProp)
    : IsSubmodule (R := R) (orthogonal_complement M).
  Proof.
    refine (issubmodule_criterion (R := R) _ _ _ _).
    - intros z _. exact (inner_zero_l ip z).
    - intros u v hu hv z mz. rewrite (inner_plus_l ip), (hu z mz), (hv z mz). cring_paths.
    - intros r v hv z mz. rewrite (inner_scalar_l ip), (hv z mz). cring_paths.
  Qed.

  Context (M : V -> HProp) `{!IsSubmodule (R := R) M}.

  (** * 2. Nearest points of a subspace

      A point [y] of [M] is nearest to [x] exactly when [x - y] is
      orthogonal to [M]. *)

  Theorem nearest_subspace_iff `{lem : ExcludedMiddle} `{ua : Univalence} (x y : V)
    : IsNearest ip M x y <-> prod (M y) (orthogonal_complement M (x - y)).
  Proof.
    split.
    - intros h. refine (fst h, fun w hw => _).
      pose proof (inner_of_nearest ip M (submodule_convex R M) x y h (y + w)
                    (subgroup_op M _ _ (fst h) hw)) as h1.
      pose proof (inner_of_nearest ip M (submodule_convex R M) x y h (y - w)
                    (subgroup_op_inv M _ _ (fst h) hw)) as h2.
      assert (e1 : ip (x - y) ((y + w) - y) = ip (x - y) w) by (inner_expand ip; cring_paths).
      assert (e2 : ip (x - y) ((y - w) - y) = - ip (x - y) w) by (inner_expand ip; cring_paths).
      rewrite e1 in h1. rewrite e2 in h2.
      apply Rle_antisym; [exact h1 | linarith].
    - intros [my p]. refine (nearest_of_inner ip M x y my (fun z mz => _)).
      rewrite (p (z - y) (subgroup_op_inv M z y mz my)). exact (Rle_refl 0).
  Qed.

  (** So [y = x] when [x] lies in [M], Pythagoras holds, and a map
      nearest everywhere is idempotent and commutes with subtraction. *)

  Lemma nearest_subspace_of_mem `{lem : ExcludedMiddle} `{ua : Univalence} (x y : V)
      (h : IsNearest ip M x y) (mx : M x)
    : y = x.
  Proof. exact (nearest_unique ip M (submodule_convex R M) x y x h (nearest_self ip M x mx)). Qed.

  Theorem nearest_subspace_pythagoras `{lem : ExcludedMiddle} `{ua : Univalence} (x y : V)
      (h : IsNearest ip M x y)
    : ip x x = ip y y + ip (x - y) (x - y).
  Proof.
    pose proof (snd (fst (nearest_subspace_iff x y) h) y (fst h)) as e.
    rewrite (inner_plus_l ip), (inner_neg_l ip) in e.
    rewrite (inner_minus_self ip x), (inner_sym ip x y) in *.
    pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
    apply Rle_antisym; linarith.
  Qed.

  Corollary nearest_subspace_le `{lem : ExcludedMiddle} `{ua : Univalence} (x y : V)
      (h : IsNearest ip M x y)
    : ip y y ≤ ip x x.
  Proof.
    pose proof (nearest_subspace_pythagoras x y h). pose proof (inner_self_nonneg ip (x - y)).
    linarith.
  Qed.

  Lemma nearest_map_idem `{lem : ExcludedMiddle} `{ua : Univalence} (P : V -> V)
      (hP : forall x, IsNearest ip M x (P x)) (x : V)
    : P (P x) = P x.
  Proof. exact (nearest_subspace_of_mem _ _ (hP (P x)) (fst (hP x))). Qed.

  Lemma nearest_map_minus `{lem : ExcludedMiddle} `{ua : Univalence} (P : V -> V)
      (hP : forall x, IsNearest ip M x (P x)) (x z : V)
    : P (x - z) = P x - P z.
  Proof.
    refine (nearest_unique ip M (submodule_convex R M) _ _ _ (hP (x - z))
              (snd (nearest_subspace_iff _ _) (_, fun w hw => _))).
    - exact (subgroup_op_inv M _ _ (fst (hP x)) (fst (hP z))).
    - pose proof (snd (fst (nearest_subspace_iff _ _) (hP x)) w hw) as e.
      pose proof (snd (fst (nearest_subspace_iff _ _) (hP z)) w hw) as e'.
      inner_expand ip. inner_expand ip.
      rewrite (inner_plus_l ip), (inner_neg_l ip) in e, e'.
      pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
      pose proof (Rle_of_eq _ _ e'). pose proof (Rle_of_eq _ _ e'^).
      apply Rle_antisym; linarith.
  Qed.

  (** * 3. Orthogonal decompositions are unique *)

  Theorem orthogonal_decomposition_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b a' b' : V) (ma : M a) (ma' : M a')
    (pb : orthogonal_complement M b) (pb' : orthogonal_complement M b') (e : a + b = a' + b')
    : prod (a = a') (b = b').
  Proof.
    assert (ea : a = a').
    { pose proof (subgroup_op_inv M a a' ma ma') as mw.
      apply (group_eq_of_op_inv (op := plus)). apply (inner_self_zero ip).
      pose proof (ap (fun v => ip v (a - a')) e) as e'. simpl in e'.
      rewrite !(inner_plus_l ip), (pb _ mw), (pb' _ mw) in e'.
      rewrite (inner_plus_l ip), (inner_neg_l ip).
      pose proof (Rle_of_eq _ _ e'). pose proof (Rle_of_eq _ _ e'^).
      apply Rle_antisym; linarith. }
    refine (ea, _). destruct ea.
    exact (group_cancel_l (op := plus) a b b' e).
  Qed.

End Complement.

(** * 4. The orthogonal projection onto a closed subspace *)

Section Projection.

  #[local] Instance open_V' `{lem : ExcludedMiddle} `{ua : Univalence}
      {V : Type} `{H0 : !Plus V} {H2 : Neg V} (ip : V -> V -> R)
      : Open V := open_metric (inner_dist ip).

  Definition ortho_proj `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M) (x : V) : V
    := (nearest_point ip M (submodule_convex R M) kM (tr ((0 : V); subgroup_unit M)) x).1.

  Lemma ortho_proj_nearest `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      (x : V) : IsNearest ip M x (ortho_proj ip M kM x).
  Proof. exact (nearest_point ip M (submodule_convex R M) kM (tr ((0 : V); subgroup_unit M)) x).2. Qed.

  Lemma ortho_proj_mem `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      (x : V) : M (ortho_proj ip M kM x).
  Proof. exact (fst (ortho_proj_nearest ip M kM x)). Qed.

  Lemma ortho_proj_perp `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      (x : V) : orthogonal_complement ip M (x - (ortho_proj ip M kM) x).
  Proof. exact (snd (fst (nearest_subspace_iff ip M x _) (ortho_proj_nearest ip M kM x))). Qed.

  (** [ortho_proj x] is the one point [y] of [M] with [x - y] orthogonal to [M]. *)
  Lemma ortho_proj_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      (x y : V) (my : M y) (p : orthogonal_complement ip M (x - y))
    : ortho_proj ip M kM x = y.
  Proof.
    exact (nearest_unique ip M (submodule_convex R M) x _ _ (ortho_proj_nearest ip M kM x)
             (snd (nearest_subspace_iff ip M x y) (my, p))).
  Qed.

  Theorem orthogonal_decomposition `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M) (x : V)
    : prod (prod (M (ortho_proj ip M kM x)) (orthogonal_complement ip M (x - (ortho_proj ip M kM) x)))
        (ortho_proj ip M kM x + (x - (ortho_proj ip M kM) x) = x).
  Proof. exact ((ortho_proj_mem ip M kM x, (ortho_proj_perp ip M kM) x), abgroup_op_inv_cancel (op := plus) _ x). Qed.

  Lemma ortho_proj_of_mem `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      (x : V) (mx : M x) : ortho_proj ip M kM x = x.
  Proof. exact (nearest_subspace_of_mem ip M x _ (ortho_proj_nearest ip M kM x) mx). Qed.

  Example ortho_proj_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      : ortho_proj ip M kM 0 = 0 := ortho_proj_of_mem ip M kM 0 (subgroup_unit M).

  Lemma ortho_proj_idem `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      (x : V) : ortho_proj ip M kM (ortho_proj ip M kM x) = (ortho_proj ip M kM) x.
  Proof. exact (nearest_map_idem ip M (ortho_proj ip M kM) (ortho_proj_nearest ip M kM) x). Qed.

  (** * 5. Linearity *)

  Theorem ortho_proj_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      (x x' : V) : ortho_proj ip M kM (x + x') = (ortho_proj ip M kM) x + (ortho_proj ip M kM) x'.
  Proof.
    refine (ortho_proj_unique ip M kM _ _ (subgroup_op M _ _ (ortho_proj_mem ip M kM x) (ortho_proj_mem ip M kM x'))
              (fun z mz => _)).
    pose proof (ortho_proj_perp ip M kM x z mz) as e. pose proof (ortho_proj_perp ip M kM x' z mz) as e'.
    inner_expand ip. inner_expand ip.
    rewrite (inner_plus_l ip), (inner_neg_l ip) in e, e'.
    pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
    pose proof (Rle_of_eq _ _ e'). pose proof (Rle_of_eq _ _ e'^).
    apply Rle_antisym; linarith.
  Qed.

  Theorem ortho_proj_scalar `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      (c : R) (x : V) : ortho_proj ip M kM (scalar c x) = scalar c (ortho_proj ip M kM x).
  Proof.
    refine (ortho_proj_unique ip M kM _ _ (submodule_scalar (R := R) M c _ (ortho_proj_mem ip M kM x)) (fun z mz => _)).
    pose proof (ortho_proj_perp ip M kM x z mz) as e.
    inner_expand ip. rewrite (inner_plus_l ip), (inner_neg_l ip) in e.
    refine ((_ : _ = c * (ip x z - ip (ortho_proj ip M kM x) z)) @ _).
    - cring_paths.
    - rewrite e. cring_paths.
  Qed.

  (** * 6. Pythagoras *)

  Theorem ortho_proj_pythagoras `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M) (x : V)
    : ip x x = ip (ortho_proj ip M kM x) (ortho_proj ip M kM x) + ip (x - (ortho_proj ip M kM) x) (x - (ortho_proj ip M kM) x).
  Proof. exact (nearest_subspace_pythagoras ip M x _ (ortho_proj_nearest ip M kM x)). Qed.

  Corollary ortho_proj_norm_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice0 : HasTrChoice 0 nat} {V : Type} `{H0 : Plus V} `{H1 : Zero V}
      `{H2 : Neg V} `{H3 : Scalar R V} (ip : V -> V -> R) `{IsHilbert0 : !IsHilbert V ip}
      (M : V -> HProp) `{IsSubmodule0 : !IsSubmodule (R := R) M} (kM : closed M)
      (x : V) : inner_norm ip (ortho_proj ip M kM x) ≤ inner_norm ip x.
  Proof.
    apply le_of_square_le; [exact (inner_norm_nonneg ip x) |].
    rewrite !(inner_norm_square ip).
    exact (nearest_subspace_le ip M x _ (ortho_proj_nearest ip M kM x)).
  Qed.

End Projection.
