(** The orthogonal projection onto a closed subspace of a Hilbert
    space. The orthogonal complement of a subset [M] of a real inner
    product space is the subspace of vectors orthogonal to all of [M].
    A point [y] of a subspace [M] is nearest to [x] exactly when
    [x - y] lies in the complement, and a decomposition [a + b] with
    [a] in [M] and [b] in its complement is unique. In a Hilbert space,
    for [M] closed, the nearest point of [NearestExists] gives the
    projection [ortho_proj x]: it lies in [M], [x - ortho_proj x] is
    orthogonal to [M], so [x] is [ortho_proj x + (x - ortho_proj x)],
    and [ortho_proj x] is the one point of [M] with that property; the
    projection fixes [M], is idempotent and linear, and satisfies
    Pythagoras' [‖x‖² = ‖P x‖² + ‖x - P x‖²], so [‖P x‖ ≤ ‖x‖].

    The projection inherits [NearestExists]'s section hypotheses,
    [ExcludedMiddle] and countable choice for families of sets
    ([HasTrChoice 0 nat]); sections 1 to 3 use neither.

    Original; the statements are the textbook ones (Kreyszig,
    Introductory Functional Analysis with Applications, sections 3.3
    and 3.4, theorem 3.3-4 and the projection of 3.3), with FormalML's
    ProbTheory/OrthoProject ([ortho_projection_hilbert], Apache-2.0)
    and Mathlib's [orthogonalProjection] read for the statement
    shapes; FormalML's CertRL/LM/hilbert is LGPL-3 and was not used.

    Contents:
    1. The orthogonal complement
    2. Nearest points of a subspace
    3. Orthogonal decompositions are unique
    4. The orthogonal projection onto a closed subspace
    5. Linearity
    6. Pythagoras

    Layer: Topology.
    Dependencies: Space, Metric, Compact, CompleteMetric,
    InnerNorm, Hilbert, Parallelogram, NearestPoint, NearestExists; LinearAlgebra InnerProduct;
    Algebra Subgroup, Module, Submodule,
    Convex;
    Numbers Linarith; Reals Axioms, Ring, Order, Inequalities; Hierarchy
    Operations, Notations, Orders, Monoid, Ring, Field, OrderedRing,
    OrderedField, OrderedSquares, HPropLattice, Subsets; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Projective.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Group Ring Field OrderedRing
  OrderedField OrderedSquares HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Algebra Require Import Subgroup Module Submodule Convex.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space Metric Compact CompleteMetric InnerNorm
  Hilbert Parallelogram NearestPoint NearestExists.

Local Open Scope hierarchy_scope.

(** * 1. The orthogonal complement *)

Section Complement.

  Context `{Funext} {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Definition orthogonal_complement (M : V -> HProp) : V -> HProp
    := fun v => Build_HProp (forall z : V, M z -> ip v z = 0).

  Example orthogonal_complement_at (M : V -> HProp) (v : V)
    : orthogonal_complement M v = Build_HProp (forall z : V, M z -> ip v z = 0)
    := idpath.

  Global Instance issubmodule_orthogonal_complement (M : V -> HProp)
    : IsSubmodule (R := R) (orthogonal_complement M).
  Proof.
    refine (issubmodule_criterion (R := R) _ _ _ _).
    - intros z _. exact (inner_zero_l ip z).
    - intros u v hu hv z mz. rewrite (inner_plus_l ip), (hu z mz), (hv z mz). ring_paths.
    - intros r v hv z mz. rewrite (inner_scalar_l ip), (hv z mz). ring_paths.
  Qed.

  Context (M : V -> HProp) `{!IsSubmodule (R := R) M}.

  (** * 2. Nearest points of a subspace

      A point [y] of [M] is nearest to [x] exactly when [x - y] is
      orthogonal to [M]. *)

  Theorem nearest_subspace_iff (x y : V)
    : IsNearest ip M x y <-> prod (M y) (orthogonal_complement M (x - y)).
  Proof.
    split.
    - intros h. refine (fst h, fun w hw => _).
      pose proof (inner_of_nearest ip M (submodule_convex R M) x y h (y + w)
                    (subgroup_op M _ _ (fst h) hw)) as h1.
      pose proof (inner_of_nearest ip M (submodule_convex R M) x y h (y - w)
                    (subgroup_op_inv M _ _ (fst h) hw)) as h2.
      assert (e1 : ip (x - y) ((y + w) - y) = ip (x - y) w) by (inner_expand ip; ring_paths).
      assert (e2 : ip (x - y) ((y - w) - y) = - ip (x - y) w) by (inner_expand ip; ring_paths).
      rewrite e1 in h1. rewrite e2 in h2.
      apply Rle_antisym; [exact h1 | linarith].
    - intros [my p]. refine (nearest_of_inner ip M x y my (fun z mz => _)).
      rewrite (p (z - y) (subgroup_op_inv M z y mz my)). exact (Rle_refl 0).
  Qed.

  (** * 3. Orthogonal decompositions are unique *)

  Theorem orthogonal_decomposition_unique (a b a' b' : V) (ma : M a) (ma' : M a')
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

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}.

  #[local] Instance open_V' : Open V := open_metric (inner_dist ip).

  Context (M : V -> HProp) `{!IsSubmodule (R := R) M} (kM : closed M).

  Definition ortho_proj (x : V) : V
    := (nearest_point ip M (submodule_convex R M) kM (tr ((0 : V); subgroup_unit M)) x).1.

  Lemma ortho_proj_nearest (x : V) : IsNearest ip M x (ortho_proj x).
  Proof. exact (nearest_point ip M (submodule_convex R M) kM (tr ((0 : V); subgroup_unit M)) x).2. Qed.

  Lemma ortho_proj_mem (x : V) : M (ortho_proj x).
  Proof. exact (fst (ortho_proj_nearest x)). Qed.

  Lemma ortho_proj_perp (x : V) : orthogonal_complement ip M (x - ortho_proj x).
  Proof. exact (snd (fst (nearest_subspace_iff ip M x _) (ortho_proj_nearest x))). Qed.

  (** [ortho_proj x] is the one point [y] of [M] with [x - y] orthogonal to [M]. *)
  Lemma ortho_proj_unique (x y : V) (my : M y) (p : orthogonal_complement ip M (x - y))
    : ortho_proj x = y.
  Proof.
    exact (nearest_unique ip M (submodule_convex R M) x _ _ (ortho_proj_nearest x)
             (snd (nearest_subspace_iff ip M x y) (my, p))).
  Qed.

  Lemma plus_minus_cancel (a x : V) : a + (x - a) = x.
  Proof.
    refine (ap (plus a) (abgroup_comm x (- a)) @ sg_assoc (op := plus) _ _ _ @ _).
    exact (ap (fun v => v + x) (group_inv_r (op := plus) a) @ monoid_unit_l (op := plus) x).
  Qed.

  Theorem orthogonal_decomposition (x : V)
    : prod (prod (M (ortho_proj x)) (orthogonal_complement ip M (x - ortho_proj x)))
        (ortho_proj x + (x - ortho_proj x) = x).
  Proof. exact ((ortho_proj_mem x, ortho_proj_perp x), plus_minus_cancel _ x). Qed.

  Lemma ortho_proj_of_mem (x : V) (mx : M x) : ortho_proj x = x.
  Proof.
    refine (ortho_proj_unique x x mx (fun z _ => _)).
    rewrite (group_inv_r (op := plus) x). exact (inner_zero_l ip z).
  Qed.

  Example ortho_proj_zero : ortho_proj 0 = 0 := ortho_proj_of_mem 0 (subgroup_unit M).

  Lemma ortho_proj_idem (x : V) : ortho_proj (ortho_proj x) = ortho_proj x.
  Proof. exact (ortho_proj_of_mem _ (ortho_proj_mem x)). Qed.

  (** * 5. Linearity *)

  Theorem ortho_proj_plus (x x' : V) : ortho_proj (x + x') = ortho_proj x + ortho_proj x'.
  Proof.
    refine (ortho_proj_unique _ _ (subgroup_op M _ _ (ortho_proj_mem x) (ortho_proj_mem x'))
              (fun z mz => _)).
    pose proof (ortho_proj_perp x z mz) as e. pose proof (ortho_proj_perp x' z mz) as e'.
    inner_expand ip. inner_expand ip.
    rewrite (inner_plus_l ip), (inner_neg_l ip) in e, e'.
    pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
    pose proof (Rle_of_eq _ _ e'). pose proof (Rle_of_eq _ _ e'^).
    apply Rle_antisym; linarith.
  Qed.

  Theorem ortho_proj_scalar (c : R) (x : V) : ortho_proj (scalar c x) = scalar c (ortho_proj x).
  Proof.
    refine (ortho_proj_unique _ _ (submodule_scalar (R := R) M c _ (ortho_proj_mem x)) (fun z mz => _)).
    pose proof (ortho_proj_perp x z mz) as e.
    inner_expand ip. rewrite (inner_plus_l ip), (inner_neg_l ip) in e.
    refine ((_ : _ = c * (ip x z - ip (ortho_proj x) z)) @ _).
    - ring_paths.
    - rewrite e. ring_paths.
  Qed.

  (** * 6. Pythagoras *)

  Theorem ortho_proj_pythagoras (x : V)
    : ip x x = ip (ortho_proj x) (ortho_proj x) + ip (x - ortho_proj x) (x - ortho_proj x).
  Proof.
    pose proof (ortho_proj_perp x _ (ortho_proj_mem x)) as e.
    rewrite (inner_plus_l ip), (inner_neg_l ip) in e.
    rewrite (inner_minus_self ip x), (inner_sym ip x (ortho_proj x)) in *.
    pose proof (Rle_of_eq _ _ e). pose proof (Rle_of_eq _ _ e^).
    apply Rle_antisym; linarith.
  Qed.

  Corollary ortho_proj_norm_le (x : V) : inner_norm ip (ortho_proj x) ≤ inner_norm ip x.
  Proof.
    apply le_of_square_le; [exact (inner_norm_nonneg ip x) |].
    rewrite !(inner_norm_square ip).
    pose proof (Rle_of_eq _ _ (ortho_proj_pythagoras x)^).
    pose proof (inner_self_nonneg ip (x - ortho_proj x)).
    linarith.
  Qed.

End Projection.
