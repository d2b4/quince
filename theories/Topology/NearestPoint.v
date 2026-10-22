(** Nearest points of a convex subset of a real inner product space. A
    point [y] of [C] is nearest to [x] ([IsNearest ip C x y]) when no
    point of [C] is closer to [x]. For [C] convex, [x] has at most one
    nearest point in [C] ([nearest_unique]): for two of them, [y] and
    [y'], the midpoint identity of [Parallelogram] gives
    [‖y - y'‖² + 4‖x - m‖² = 4‖x - y‖²] at their midpoint [m], which
    is no nearer. And [y] is nearest exactly when
    [ip (x - y) (z - y) ≤ 0] for every [z] in [C]: one way by
    expanding [‖x - z‖²], the other by comparing [y] with the points
    [t z + (1 - t) y] of [C] for small [t]. Existence, in a Hilbert
    space, is [NearestExists].

    Original; the statements are the textbook ones (Kreyszig,
    Introductory Functional Analysis with Applications, section 3.3,
    theorem 3.3-1 and lemma 3.3-2), with Mathlib's
    [norm_eq_iInf_iff_real_inner_le_zero] read for the shape of the
    characterisation.

    Contents:
    1. Two real inequalities
    2. Nearest points are unique
    3. The angle at a nearest point

    Layer: Topology.
    Dependencies: Metric, InnerNorm, Parallelogram; LinearAlgebra InnerProduct;
    Analysis Sequences; Algebra Module, Convex; Numbers Linarith; Reals Axioms,
    Ring, Order, Inequalities; Hierarchy Operations, Notations, Orders,
    Monoid, Ring, Field, OrderedRing, OrderedField, OrderedSquares; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Group Ring Field OrderedRing
  OrderedField OrderedSquares.
From Quince.Reals Require Import Axioms Ring Order Inequalities.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Sequences.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Metric InnerNorm Parallelogram.

Local Open Scope hierarchy_scope.

(** * 1. Two real inequalities *)

Lemma square_le (a b : R) (ha : 0 ≤ a) (p : a ≤ b) : a * a ≤ b * b.
Proof.
  exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ ha p)
           (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ ha p) p)).
Qed.

Lemma Rle_of_eq (a b : R) (e : a = b) : a ≤ b.
Proof. destruct e. exact (Rle_refl a). Qed.

(** * 2. Nearest points are unique *)

Section Nearest.

  Context `{Funext} {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Definition IsNearest (C : V -> HProp) (x y : V) : Type
    := prod (C y) (forall z : V, C z -> inner_dist ip x y ≤ inner_dist ip x z).

  Example nearest_self (C : V -> HProp) (x : V) (cx : C x) : IsNearest C x x.
  Proof.
    refine (cx, fun z _ => _). rewrite (dist_self (d := inner_dist ip) x).
    exact (dist_nonneg (inner_dist ip) x z).
  Qed.

  Lemma nearest_unique (C : V -> HProp) (cC : IsConvex R C) (x y y' : V)
    (h : IsNearest C x y) (h' : IsNearest C x y')
    : y = y'.
  Proof.
    destruct h as [cy ly], h' as [cy' ly'].
    pose (r := inner_dist ip x y).
    assert (e : inner_dist ip x y' = r) by exact (Rle_antisym _ _ (ly' y cy) (ly y' cy')).
    pose proof (midpoint_identity ip x y y') as m.
    pose proof (square_le _ _ (inner_norm_nonneg ip _) (ly _ (convex_midpoint C cC y y' cy cy')))
      as hm.
    unfold inner_dist in hm, e, r.
    rewrite (inner_norm_square ip (x - y)), (inner_norm_square ip (x - midpoint y y')) in hm.
    assert (e2 : ip (x - y') (x - y') = ip (x - y) (x - y)).
    { rewrite <- (inner_norm_square ip (x - y')), <- (inner_norm_square ip (x - y)).
      exact (ap (fun t => t * t) e). }
    rewrite e2 in m.
    apply (group_eq_of_op_inv (op := plus)). apply (inner_self_zero ip).
    apply Rle_antisym; [| exact (inner_self_nonneg ip (y - y'))].
    pose proof (Rle_of_eq _ _ m) as ma. pose proof (Rle_of_eq _ _ m^) as mb.
    clear -ma mb hm. linarith.
  Qed.

  Global Instance ishprop_nearest (C : V -> HProp) (cC : IsConvex R C) (x : V)
    : IsHProp {y : V & IsNearest C x y}.
  Proof.
    apply hprop_allpath. intros [y h] [y' h'].
    refine (path_sigma_hprop (y; h) (y'; h') (nearest_unique C cC x y y' h h')).
  Defined. (* data: an instance whose fields are computed with *)

  (** * 3. The angle at a nearest point *)
  Lemma nearest_of_inner (C : V -> HProp) (x y : V) (cy : C y)
    (h : forall z, C z -> ip (x - y) (z - y) ≤ 0)
    : IsNearest C x y.
  Proof.
    refine (cy, fun z cz => _).
    apply le_of_square_le; [exact (inner_norm_nonneg ip _) |].
    unfold inner_dist. rewrite !(inner_norm_square ip).
    pose proof (h z cz) as hz. pose proof (inner_self_nonneg ip (z - y)) as q.
    assert (e : ip (x - z) (x - z)
                = ip (x - y) (x - y) - 2 * ip (x - y) (z - y) + ip (z - y) (z - y)).
    { inner_expand ip. rewrite ?(inner_sym ip y x), ?(inner_sym ip z x), ?(inner_sym ip z y).
      ring_paths. }
    pose proof (Rle_of_eq _ _ e^). clear -hz q X. linarith.
  Qed.

  Lemma inner_of_nearest (C : V -> HProp) (cC : IsConvex R C) (x y : V) (h : IsNearest C x y)
    (z : V) (cz : C z)
    : ip (x - y) (z - y) ≤ 0.
  Proof.
    destruct h as [cy ly].
    pose proof (inner_self_nonneg ip (z - y)) as hq.
    assert (key : forall t, 0 < t -> t ≤ 1
                  -> 2 * ip (x - y) (z - y) ≤ t * ip (z - y) (z - y)).
    { intros t ht ht1.
      pose proof (square_le _ _ (inner_norm_nonneg ip _)
                    (ly _ (cC z y t cz cy (Rlt_le_incl _ _ ht) ht1))) as hs.
      unfold inner_dist in hs. rewrite !(inner_norm_square ip) in hs.
      assert (e : ip (x - (scalar t z + scalar (1 - t) y)) (x - (scalar t z + scalar (1 - t) y))
                  = ip (x - y) (x - y) - t * (2 * ip (x - y) (z - y))
                    + t * (t * ip (z - y) (z - y))).
      { inner_expand ip. inner_expand ip.
        rewrite ?(inner_sym ip y x), ?(inner_sym ip z x), ?(inner_sym ip z y). ring_paths. }
      rewrite e in hs.
      apply le_of_sub_nonneg. refine (nonneg_of_mult_pos_l t _ ht _).
      refine (Rle_rewrite_r (ltac:(ring_paths)
                : t * (t * ip (z - y) (z - y)) - t * (2 * ip (x - y) (z - y))
                  = t * (t * ip (z - y) (z - y) - 2 * ip (x - y) (z - y))) _).
      clear -hs. linarith. }
    assert (two : 2 * ip (x - y) (z - y) ≤ 0).
    { apply Rle_0_epsilon. intros eps he.
      pose (D := eps + ip (z - y) (z - y) + 1).
      assert (hD : 0 < D) by (unfold D; linarith).
      pose proof (Rdiv_pos _ _ he hD) as ht.
      pose proof (Rdiv_pos _ _ (Rmult_lt_0_compat eps (eps + 1) he ltac:(linarith)) hD) as h1.
      pose proof (Rle_of_eq _ _ (ltac:(unfold D; field_paths; exact (Rlt_Req_neq' _ hD))
                                  : eps * (eps + 1) / D = eps - eps / D * ip (z - y) (z - y)))
        as e1.
      pose proof (Rdiv_pos _ _ (ltac:(linarith) : 0 < ip (z - y) (z - y) + 1) hD) as h2.
      pose proof (Rle_of_eq _ _ (ltac:(unfold D; field_paths; exact (Rlt_Req_neq' _ hD))
                                  : (ip (z - y) (z - y) + 1) / D = 1 - eps / D)) as e2.
      pose proof (key (eps / D) ht ltac:(linarith)) as k.
      clear -k h1 e1. linarith. }
    linarith.
  Qed.

End Nearest.
