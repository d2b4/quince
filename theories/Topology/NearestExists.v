(** The nearest point of a closed convex subset of a Hilbert space. A
    closed convex inhabited subset [C] of a Hilbert space has a nearest
    point to every [x] ([nearest_point]), unique by [NearestPoint]: the
    distances from [x] to [C] have an infimum [ρ]; points [z n] of [C]
    within [1 / (n + 1)] of it form a Cauchy sequence, since by the
    midpoint identity [‖z m - z n‖² ≤ (4ρ + 2)(1/(m+1) + 1/(n+1))]
    ([approx_close]); its limit lies in [C] because closed subsets of
    a metric space contain the limits of their sequences
    ([closed_lim]), and is within [ρ] of [x].

    The proof chooses the sequence from the mere existence of each
    term, so it takes countable choice for families of sets, the
    kernel's [HasTrChoice 0 nat] (Coq-HoTT's Projective), as a section
    hypothesis, beside [ExcludedMiddle] for the infimum and for
    [closed_lim].

    Original; the statement is the textbook one (Kreyszig,
    Introductory Functional Analysis with Applications, section 3.3,
    theorem 3.3-1), with FormalML's ProbTheory/OrthoProject
    ([ortho_projection_hilbert], Apache-2.0) read for its shape; the
    proof upstream is in FormalML's CertRL/LM/hilbert, which is LGPL-3
    and was not used.

    Contents:
    1. Reciprocals of successors
    2. Closed subsets contain their limits
    3. Points near the infimum are near each other
    4. Nearest points exist

    Layer: Topology.
    Dependencies: Space, Filter, FilterConstructions, FilterLimit,
    Metric, MetricLimit, Compact, CompleteMetric,
    InnerNorm, Hilbert, Parallelogram, NearestPoint; LinearAlgebra InnerProduct; Analysis
    Sequences, IntervalCover; Algebra Module, Convex; Numbers Linarith; Reals
    Axioms, Ring, Order, Inequalities, Archimedean, Completeness;
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField, OrderedSquares, HPropLattice, Subsets;
    HoTT Basics, Types, Truncations, ExcludedMiddle, Projective,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Projective
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field OrderedRing
  OrderedField OrderedSquares HPropLattice Subsets.
From Quince.Reals Require Import Axioms Ring Order Inequalities Archimedean Completeness.
From Quince.Algebra Require Import Module Convex.
From Quince.Analysis Require Import Sequences IntervalCover.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space Filter FilterConstructions FilterLimit Metric
  MetricLimit Compact CompleteMetric InnerNorm Hilbert Parallelogram NearestPoint.

Local Open Scope hierarchy_scope.

(** * 1. Reciprocals of successors *)

Lemma Rinv_INR_S_pos (n : nat) : 0 < / INR (S n).
Proof. exact (Rinv_pos _ (INR_S_pos n)). Qed.

Lemma Rinv_INR_S_le_1 (n : nat) : / INR (S n) ≤ 1.
Proof.
  pose proof (INR_le 0 n (leq_zero_l n)) as h. change (0 ≤ INR n) in h.
  refine (Rle_rewrite_r (_ : / 1 = 1) (Rinv_le_contravar 1 (INR (S n)) Rlt_0_1 _)).
  - field_paths. exact (Rlt_Req_neq' _ Rlt_0_1).
  - change (1 ≤ 1 + INR n). linarith.
Qed.

Lemma Rinv_INR_S_le (m n : nat) (p : (m <= n)%nat) : / INR (S n) ≤ / INR (S m).
Proof. exact (Rinv_le_contravar _ _ (INR_S_pos m) (INR_le (S m) (S n) (leq_succ p))). Qed.

(** * 2. Closed subsets contain their limits *)

Section Closed.

  Context `{ExcludedMiddle} `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.

  Lemma closed_lim (K : X -> HProp) (kK : closed K) (u : nat -> X) (hu : forall n, K (u n))
    (y : X) (l : is_lim u eventually y)
    : K y.
  Proof.
    destruct (LEM (K y) _) as [k | n]; [exact k |].
    pose proof (is_lim_open u eventually y l (complement K) kK n) as h.
    strip_truncations. destruct h as [N h].
    elim (h N (leq_refl N) (hu N)).
  Qed.

  (** Conversely, under countable choice, a set holding the limits of its sequences is
      closed: a point outside it with points of it in every ball [1/(n + 1)] is a limit. *)
  (** Its proof's universes are made part of the lemma's universe instance rather than
      global, so that it bounds no universe of [X]. *)
  #[local] Unset Private Polymorphic Universes.
  Lemma closed_of_lim `{HasTrChoice 0 nat} (K : X -> HProp)
    (h : forall (u : nat -> X) (y : X), (forall n, K (u n)) -> is_lim u eventually y -> K y)
    : closed K.
  Proof.
    apply (snd (open_metric_iff d _)). intros x nx.
    destruct (LEM (merely {n : nat & subset (ball d x (/ INR (S n))) (complement K)}) _)
      as [b | nb].
    - strip_truncations. destruct b as [n s]. exact (tr (/ INR (S n); (Rinv_INR_S_pos n, s))).
    - pose (B := fun n => {z : X & (ball d x (/ INR (S n)) z * K z)%type}).
      pose proof (ishset_metric d).
      assert (hB : forall n, IsHSet (B n)) by (intros n; exact _).
      assert (pick : forall n, merely (B n)).
      { intros n. destruct (LEM (merely (B n)) _) as [m | nm]; [exact m |].
        elim nb. exact (tr (n; fun z bz kz => nm (tr (z; (bz, kz))))). }
      refine (Trunc_rec (fun f : forall n, B n => _) (hasochoice B hB pick)).
      refine (Empty_rec (nx (h (fun n => (f n).1) x (fun n => snd (f n).2) _))).
      apply (snd (is_lim_sequence_metric_iff d _ x)). intros e he.
      pose proof (archimedes_inv e he) as an. strip_truncations. destruct an as [N hN].
      refine (tr (N; fun n hn => _)).
      exact (Rlt_le_trans _ _ _ (fst (f n).2) (Rle_trans _ _ _ (Rinv_INR_S_le N n hn)
                                                 (Rlt_le_incl _ _ hN))).
  Qed.

End Closed.

(** Under excluded middle a proposition is equivalent to [Unit] or [Empty], so it has a
    copy in the lowest universe; [dist_inf] uses it to apply the completeness axiom, whose
    predicates live in one fixed universe, to sets of distances indexed by a large [V]. *)
Definition resize_hprop `{ExcludedMiddle} (P : HProp) : HProp
  := match LEM P _ with inl _ => Build_HProp Unit | inr _ => Build_HProp Empty end.

Lemma resize_hprop_iff `{ExcludedMiddle} (P : HProp) : resize_hprop P <-> P.
Proof.
  unfold resize_hprop. destruct (LEM P _) as [p | n].
  - exact (fun _ => p, fun _ => tt).
  - exact (Empty_rec, fun p => n p).
Qed.

Example resize_hprop_unit `{ExcludedMiddle} : resize_hprop (Build_HProp Unit).
Proof. exact (snd (resize_hprop_iff _) tt). Qed.

(** * 3. Points near the infimum are near each other *)

Section Approx.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  (** Two points of [C] close to the infimum are close to each other. *)
  Lemma approx_close (C : V -> HProp) (cC : IsConvex R C) (x : V) (rho : R) (hr : 0 ≤ rho)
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
    pose proof (Rle_of_eq _ _ (ltac:(ring_paths) : (rho + a) * (rho + a) = rho * rho + 2 * (rho * a) + a * a))
      as ea.
    pose proof (Rle_of_eq _ _ (ltac:(ring_paths) : (rho + b) * (rho + b) = rho * rho + 2 * (rho * b) + b * b))
      as eb.
    refine (Rle_rewrite_r (_ : 2 * 2 * (rho * a) + 2 * 2 * (rho * b) + 2 * a + 2 * b = _) _).
    - ring_paths.
    - clear -ma mb hm hz hz' ha2 hb2 ea eb. linarith.
  Qed.

End Approx.

(** * 4. Nearest points exist *)

Section Exists.

  Context `{Funext} `{ExcludedMiddle} `{HasTrChoice 0 nat} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsHilbert V ip}.

  #[local] Instance open_V : Open V := open_metric (inner_dist ip).

  (** The distance from [x] to [C] is approached from above. The set of distances is
      resized by [resize_hprop] before the completeness axiom is applied to it, so that
      [V] may live in any universe, such as a quotient of function spaces. *)
  Lemma dist_inf (C : V -> HProp) (x : V) (ne : merely {z : V & C z})
    : {rho : R & prod (prod (0 ≤ rho) (forall z, C z -> rho ≤ inner_dist ip x z))
                 (forall e, 0 < e -> merely {z : V & prod (C z) (inner_dist ip x z < rho + e)})}.
  Proof.
    pose (E0 := fun r : R => Build_HProp (merely {z : V & prod (C z) (r = - inner_dist ip x z)})).
    pose (E := fun r : R => resize_hprop (E0 r)).
    assert (inE : forall z, C z -> E (- inner_dist ip x z)).
    { intros z cz. exact (snd (resize_hprop_iff _) (tr (z; (cz, idpath)))). }
    assert (ubE : is_upper_bound E 0).
    { intros r hr. apply (fst (resize_hprop_iff _)) in hr.
      strip_truncations. destruct hr as [z [_ e]]. rewrite e.
      pose proof (dist_nonneg (inner_dist ip) x z). linarith. }
    destruct (completeness E (tr (0; ubE))
                (Trunc_functor (-1) (fun zc => (- inner_dist ip x zc.1; inE zc.1 zc.2)) ne))
      as [m [ub least]].
    refine (- m; ((_, _), _)).
    - pose proof (least 0 ubE). linarith.
    - intros z cz. pose proof (ub _ (inE z cz)). linarith.
    - intros e he. pose proof (lub_approx E m e (ub, least) he) as a.
      strip_truncations. destruct a as [r [er lr]]. apply (fst (resize_hprop_iff _)) in er.
      strip_truncations. destruct er as [z [cz ez]]. refine (tr (z; (cz, _))).
      rewrite ez in lr. linarith.
  Qed.

  Theorem nearest_point (C : V -> HProp) (cC : IsConvex R C) (kC : closed C)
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
    assert (cu : IsCauchy (inner_dist ip) u).
    { intros e he.
      assert (hK : 0 < 2 * 2 * rho + 2) by linarith.
      pose proof (Rinv_INR_lt (e * e / (2 * (2 * 2 * rho + 2)))
                    (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ he he)
                       (Rmult_lt_0_compat _ _ Rlt_0_2 hK))) as hN.
      strip_truncations. destruct hN as [N hN]. refine (tr (N; fun m n hm hn => _)).
      pose proof (approx_close ip C cC x rho hr lb (u m) (u n) (fst (f m).2) (fst (f n).2) _ _
                    (Rlt_le_incl _ _ (Rinv_INR_S_pos m)) (Rinv_INR_S_le_1 m)
                    (Rlt_le_incl _ _ (Rinv_INR_S_pos n)) (Rinv_INR_S_le_1 n)
                    (snd (f m).2) (snd (f n).2)) as hc.
      assert (hs : (2 * 2 * rho + 2) * (/ INR (S m) + / INR (S n)) < e * e).
      { refine (Rlt_rewrite_r (_ : (2 * 2 * rho + 2) * (2 * (e * e / (2 * (2 * 2 * rho + 2))))
                                   = e * e)
                  (Rmult_lt_compat_l _ _ _ hK _)).
        - field_paths. split; [exact (Rlt_Req_neq' _ hK) | exact (Rlt_Req_neq' _ Rlt_0_2)].
        - pose proof (hN m hm). pose proof (hN n hn). linarith. }
      destruct (Rle_lt_dec e (inner_dist ip (u m) (u n))) as [le | lt]; [| exact lt].
      pose proof (square_le _ _ (Rlt_le_incl _ _ he) le) as h2.
      unfold inner_dist in h2. rewrite (inner_norm_square ip) in h2.
      elim (Rlt_irrefl (e * e) (Rle_lt_trans _ _ _ (Rle_trans _ _ _ h2 hc) hs)). }
    destruct (lim_complete (inner_dist ip) u cu) as [y ly].
    refine (y; (closed_lim (inner_dist ip) C kC u (fun n => (fst (f n).2)) y ly, _)).
    intros z cz. refine (Rle_trans _ _ _ _ (lb z cz)).
    destruct (Rle_lt_dec (inner_dist ip x y) rho) as [le | lt]; [exact le |].
    assert (he : 0 < inner_dist ip x y - rho) by linarith.
    pose proof (fst (is_lim_sequence_metric_iff (inner_dist ip) u y) ly _ (Rhalf_pos _ he)) as h1.
    pose proof (Rinv_INR_lt _ (Rhalf_pos _ he)) as h2.
    strip_truncations. destruct h1 as [N1 h1], h2 as [N2 h2].
    pose (n := nat_max N1 N2).
    pose proof (h1 n (leq_nat_max_l N1 N2)). pose proof (h2 n (leq_nat_max_r N1 N2)).
    pose proof ((snd (f n).2)). pose proof (dist_tri x (u n) y).
    pose proof (Rle_of_eq _ _ (dist_sym (u n) y)).
    apply Empty_rec. refine (Rlt_irrefl (inner_dist ip x y) _). unfold u in *. linarith.
  Qed.

End Exists.
