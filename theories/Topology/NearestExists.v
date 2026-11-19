(** The nearest point of a closed convex subset of a Hilbert space. A
    closed convex inhabited subset [C] of a Hilbert space has a nearest
    point to every [x] ([nearest_point]), unique by [NearestPoint]: the
    distances from [x] to [C] have an infimum [ρ]; points [z n] of [C]
    within [1 / (n + 1)] of it form a Cauchy sequence, since by the
    midpoint identity [‖z m - z n‖² ≤ (4ρ + 2)(1/(m+1) + 1/(n+1))]
    ([approx_close]); its limit lies in [C] because closed subsets of
    a metric space contain the limits of their sequences
    ([ClosedLimit.closed_lim]), and is within [ρ] of [x]
    ([ClosedLimit.lim_dist_le]).

    The proof chooses the sequence from the mere existence of each
    term, so it takes countable choice for families of sets, the
    [HasTrChoice 0 nat] (Hierarchy/Projective), as a section
    hypothesis, beside [ExcludedMiddle] for the infimum and for
    [closed_lim].

    Original; the statement is the textbook one (Kreyszig,
    Introductory Functional Analysis with Applications, section 3.3,
    theorem 3.3-1), with FormalML's ProbTheory/OrthoProject
    ([ortho_projection_hilbert], Apache-2.0, at 8ee433dc) read for its
    shape. Upstream states existence and uniqueness together, for a
    complete subspace of a pre-Hilbert space; here the subset is
    convex rather than a subspace but closed in a complete space, so a
    complete convex subset of an incomplete inner product space is not
    covered, and uniqueness is [NearestPoint]'s. The proof upstream is
    in FormalML's CertRL/LM/hilbert, which is LGPL-3 and was not used.

    Contents:
    1. Points near the infimum are near each other
    2. Nearest points exist

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedSquares Projective CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Algebra Require Import Module Convex.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space Metric Compact CompleteMetric ClosedLimit InnerNorm
  Hilbert Parallelogram NearestPoint DistSet.

Local Open Scope hierarchy_scope.

(** * 1. Points near the infimum are near each other *)

Section Approx.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** Two points of [C] close to the infimum are close to each other. *)
  Lemma approx_close `{lem : ExcludedMiddle} `{ua : Univalence}
      (C : V -> HProp) (cC : IsConvex R C) (x : V) (rho : R) (hr : 0 ≤ rho)
    (lb : forall z, C z -> rho ≤ inner_dist ip x z) (z z' : V) (cz : C z) (cz' : C z')
    (a b : R) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (dz : inner_dist ip x z < rho + a) (dz' : inner_dist ip x z' < rho + b)
    : ip (z - z') (z - z') ≤ (2 * 2 * rho + 2) * (a + b).
  Proof.
    pose proof (midpoint_identity ip x z z') as m.
    pose proof (square_le _ _ hr (lb _ (convex_midpoint C cC z z' cz cz'))) as hm.
    pose proof (square_le _ _ (dist_nonneg (inner_dist ip) x z) (Rlt_le_incl _ _ dz)) as hz.
    pose proof (square_le _ _ (dist_nonneg (inner_dist ip) x z') (Rlt_le_incl _ _ dz')) as hz'.
    unfold inner_dist in hm, hz, hz'. rewrite (inner_norm_square ip) in hm, hz, hz'.
    pose proof (Rmult_le_compat_l _ _ _ ha ha1) as ha2.
    pose proof (Rmult_le_compat_l _ _ _ hb hb1) as hb2.
    pose proof (Rle_of_eq _ _ m) as ma. pose proof (Rle_of_eq _ _ m^) as mb.
    pose proof (Rle_of_eq _ _ (ltac:(cring_paths) : (rho + a) * (rho + a) = rho * rho + 2 * (rho * a) + a * a))
      as ea.
    pose proof (Rle_of_eq _ _ (ltac:(cring_paths) : (rho + b) * (rho + b) = rho * rho + 2 * (rho * b) + b * b))
      as eb.
    refine (Rle_rewrite_r (_ : 2 * 2 * (rho * a) + 2 * 2 * (rho * b) + 2 * a + 2 * b = _) _).
    - cring_paths.
    - clear - lem ua ma mb hm hz hz' ha2 hb2 ea eb. linarith.
  Qed.

  (** The bound of [approx_close] at [a = 1 / (m + 1)] and [b = 1 / (n + 1)] falls below
      any [e * e] for [m] and [n] large. *)
  Lemma approx_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      (rho : R) (hr : 0 ≤ rho) (e : R) (he : 0 < e)
    : merely {N : nat & forall m n, (N <= m)%nat -> (N <= n)%nat
                        -> (2 * 2 * rho + 2) * (/ INR (S m) + / INR (S n)) < e * e}.
  Proof.
    assert (hK : 0 < 2 * 2 * rho + 2) by linarith.
    pose proof (Rinv_INR_lt (e * e / (2 * (2 * 2 * rho + 2)))
                  (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ he he)
                     (Rmult_lt_0_compat _ _ Rlt_0_2 hK))) as hN.
    strip_truncations. destruct hN as [N hN]. refine (tr (N; fun m n hm hn => _)).
    refine (Rlt_rewrite_r (_ : (2 * 2 * rho + 2) * (2 * (e * e / (2 * (2 * 2 * rho + 2))))
                                 = e * e)
              (Rmult_lt_compat_l _ _ _ hK _)).
    - cfield_paths. repeat split; first [exact (Rlt_neq _ hK) | exact (Rlt_neq _ Rlt_0_2)].
    - pose proof (hN m hm). pose proof (hN n hn). linarith.
  Qed.

  (** Points [u n] of [C] within [ρ + 1 / (n + 1)] of [x] form a Cauchy sequence. *)
  Lemma approx_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (C : V -> HProp) (cC : IsConvex R C) (x : V) (rho : R) (hr : 0 ≤ rho)
    (lb : forall z, C z -> rho ≤ inner_dist ip x z) (u : nat -> V) (cu : forall n, C (u n))
    (du : forall n, inner_dist ip x (u n) < rho + / INR (S n))
    : IsCauchy (inner_dist ip) u.
  Proof.
    intros e he. pose proof (approx_bound rho hr e he) as hN.
    strip_truncations. destruct hN as [N hN]. refine (tr (N; fun m n hm hn => _)).
    pose proof (approx_close C cC x rho hr lb (u m) (u n) (cu m) (cu n) _ _
                  (Rlt_le_incl _ _ (Rinv_INR_S_pos m)) (Rinv_INR_S_le_1 m)
                  (Rlt_le_incl _ _ (Rinv_INR_S_pos n)) (Rinv_INR_S_le_1 n)
                  (du m) (du n)) as hc.
    destruct (Rle_lt_dec e (inner_dist ip (u m) (u n))) as [le | lt]; [| exact lt].
    pose proof (square_le _ _ (Rlt_le_incl _ _ he) le) as h2.
    unfold inner_dist in h2. rewrite (inner_norm_square ip) in h2.
    elim (Rlt_irrefl (e * e) (Rle_lt_trans _ _ _ (Rle_trans _ _ _ h2 hc) (hN m n hm hn))).
  Qed.

End Approx.

(** * 2. Nearest points exist *)

Section Exists.

  Context `{Funext} `{HasTrChoice 0 nat} {V : Type} `{Plus V} `{Zero V} `{Neg V} `{Scalar R V}
    (ip : V -> V -> R).

  #[local] Instance open_V `{lem : ExcludedMiddle} `{ua : Univalence}
      : Open V := open_metric (inner_dist ip).

  (** The distance from [x] to [C] is approached from above: DistSet's infimum at the
      inner-product distance. *)
  Definition dist_inf `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsHilbert0 : !IsHilbert V ip} (C : V -> HProp) (x : V) (ne : merely {z : V & C z})
    : {rho : R & prod (prod (0 ≤ rho) (forall z, C z -> rho ≤ inner_dist ip x z))
                 (forall e, 0 < e -> merely {z : V & prod (C z) (inner_dist ip x z < rho + e)})}
    := dist_set_inf (inner_dist ip) C ne x.

  Theorem nearest_point `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsHilbert0 : !IsHilbert V ip} (C : V -> HProp) (cC : IsConvex R C) (kC : closed C)
    (ne : merely {z : V & C z}) (x : V)
    : {y : V & IsNearest ip C x y}.
  Proof.
    destruct (dist_inf C x ne) as [rho [[hr lb] near]].
    pose (B := fun n : nat => {z : V & prod (C z) (inner_dist ip x z < rho + / INR (S n))}).
    pose proof (ishset_metric (inner_dist ip)).
    pose proof (ishprop_nearest ip C cC x).
    assert (hB : forall n, IsHSet (B n)) by (intro n; exact _).
    refine (Trunc_rec (fun f : forall n, B n => _)
              (hasochoice B hB (fun n => near _ (Rinv_INR_S_pos n)))).
    pose (u := fun n => (f n).1).
    destruct (lim_complete (inner_dist ip) u
                (approx_cauchy ip C cC x rho hr lb u (fun n => fst (f n).2) (fun n => snd (f n).2)))
      as [y ly].
    refine (y; (closed_lim (inner_dist ip) C kC u (fun n => fst (f n).2) y ly, _)).
    intros z cz. refine (Rle_trans _ _ _ _ (lb z cz)).
    exact (lim_dist_le (inner_dist ip) x rho u (fun n => snd (f n).2) y ly).
  Qed.

End Exists.
