(** A convex continuous functional on a Hilbert space is weakly lower
    semicontinuous. For [u n ⇀ x] and [eps > 0], the sublevel set
    [C = {J ≤ J x - eps}] is convex ([convex_sublevel]) and closed
    ([closed_sublevel]), and [x] lies outside it. If [C] is empty there
    is nothing to show. Otherwise [C] has a nearest point [y] to [x]
    ([nearest_point]), and the hyperplane through [y] orthogonal to
    [x - y] separates them: [⟨x - y, z - y⟩ ≤ 0] on [C]
    ([inner_of_nearest]), while [⟨x - y, x - y⟩ > 0]. Since
    [⟨x - y, u n⟩ → ⟨x - y, x⟩], eventually [⟨x - y, u n - y⟩ > 0], so
    [u n] is outside [C]: [J (u n) > J x - eps].

    Original, for Garguichevich, Gariboldi, Marangunic and Pallara,
    "Direct Methods in the Calculus of Variations", MAT Serie A 13
    (2006), section 1, Theorem 1.7 (i), p. 7, one direction: a convex
    lower semicontinuous functional on a Banach space is weakly lower
    semicontinuous, proved there by Hahn–Banach (a closed convex set is
    weakly closed). In a Hilbert space the separating functional is
    [⟨x - y, -⟩] for the nearest point [y], so no Hahn–Banach is used;
    continuity stands in for lower semicontinuity. Under
    [ExcludedMiddle] and [HasTrChoice 0 nat], through [nearest_point].

    Contents:
    1. Convex sublevel sets
    2. Weak lower semicontinuity, and the direct method for convex
       functionals

    Layer: Differential.
    Dependencies: Differential WeakLimit, DirectMethod; Topology
    Metric, Compact, InnerNorm, Hilbert, RealContinuous, MetricClosed,
    NearestPoint, NearestExists; LinearAlgebra InnerProduct; Algebra
    Module, Convex; Analysis Sequences; Numbers Linarith; Reals Axioms,
    Derived, Ring, Order, Inequalities, Abs, Dist; Hierarchy Operations,
    Notations, OrderedRing, Projective; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedRing Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Sequences.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Metric Compact InnerNorm Hilbert RealContinuous
  MetricClosed NearestPoint NearestExists.
From Quince.Differential Require Import WeakLimit DirectMethod.

Local Open Scope hierarchy_scope.

Section ConvexWeakLSC.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}
    (J : V -> R)
    (hconv : forall (t : R) (x y : V), 0 ≤ t -> t ≤ 1
       -> J (scalar t x + scalar (1 - t) y) ≤ t * J x + (1 - t) * J y)
    (hcont : forall x : V, continuous_real_at (inner_dist ip) J x).

  (** * 1. Convex sublevel sets *)

  Lemma convex_sublevel (c : R) : IsConvex R (fun x => Build_HProp (J x ≤ c)).
  Proof.
    intros x y t cx cy ht ht1; cbn in *.
    refine (Rle_trans _ _ _ (hconv t x y ht ht1) _).
    assert (h1 : 0 ≤ 1 - t) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ ht cx) as hx.
    pose proof (Rmult_le_compat_l _ _ _ h1 cy) as hy.
    refine (Rle_trans _ _ _ (Rplus_le_compat _ _ _ _ hx hy) _).
    apply Rle_of_eq; ring_paths.
  Qed.

  (** * 2. Weak lower semicontinuity, and the direct method for convex
         functionals *)

  Theorem convex_continuous_weakly_lsc : IsWeaklyLSC ip J.
  Proof.
    intros u x hx eps heps.
    pose (C := fun z : V => Build_HProp (J z ≤ J x - eps)).
    assert (out : forall n, ~ C (u n) -> J x - eps ≤ J (u n)).
    { intros n nc. destruct (Rle_lt_dec (J (u n)) (J x - eps)) as [a | a].
      - exact (Empty_rec (nc a)).
      - exact (Rlt_le_incl _ _ a). }
    destruct (LEM (merely {z : V & C z}) _) as [ne | emp].
    2: { apply tr; exists 0%nat; intros n _. apply out; intro c.
         exact (emp (tr (u n; c))). }
    destruct (nearest_point ip C (convex_sublevel _)
                (closed_sublevel (inner_dist ip) J
                   (snd (continuous_real_iff (inner_dist ip) J) hcont) (J x - eps))
                ne x) as [y hy].
    (* [x] is not in [C], so it is not its nearest point [y]. *)
    pose (δ := ip (x - y) (x - y)).
    assert (hδ : 0 < δ).
    { destruct (Rle_lt_dec δ 0) as [le | lt]; [| exact lt].
      pose proof (inner_self_nonneg ip (x - y)) as nn.
      pose proof (inner_self_zero ip _ (Rle_antisym _ _ le nn)) as z0.
      assert (xy : x = y).
      { apply (dist_eq (d := inner_dist ip)). unfold inner_dist. rewrite z0.
        exact (inner_norm_zero ip). }
      pose proof (fst hy) as cy. rewrite <- xy in cy. cbn in cy.
      apply Empty_rec. linarith. }
    assert (sep : forall z, C z -> ip (x - y) z ≤ ip (x - y) y).
    { intros z cz. pose proof (inner_of_nearest ip C (convex_sublevel _) x y hy z cz) as h.
      rewrite (inner_plus_r ip), (inner_neg_r ip) in h. linarith. }
    assert (ex : δ = ip (x - y) x - ip (x - y) y)
      by (unfold δ; rewrite (inner_plus_r ip), (inner_neg_r ip); reflexivity).
    pose proof (hx (x - y) (δ / 2) (Rdiv_pos _ _ hδ Rlt_0_2)) as hN.
    strip_truncations; destruct hN as [N hN].
    apply tr; exists N; intros n hn. apply out; intro cn.
    pose proof (sep _ cn) as s1.
    destruct (Rdist_lt_bounds _ _ _ (hN n hn)) as [b1 b2].
    assert (e2 : δ / 2 + δ / 2 = δ) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    linarith.
  Qed.

  (** With [direct_method]: a convex continuous coercive functional on
      a separable Hilbert space has a minimiser. *)
  Theorem convex_direct_method (e : nat -> V) (he : IsDenseSeq ip e)
    (hc : IsCoerciveFunctional ip J) (x0 : V)
    : merely {x : V & forall z, J x ≤ J z}.
  Proof.
    exact (direct_method ip e he J convex_continuous_weakly_lsc hc x0).
  Qed.

End ConvexWeakLSC.
