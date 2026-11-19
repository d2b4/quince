(** Normed modules over scalars with an absolute value, and Banach
    spaces. An absolute value on a ring [K] is [abs : K -> R] that is
    non-negative, vanishes only at [0], is multiplicative and satisfies
    the triangle inequality ([IsAbsValue]). A norm on a [K]-module [V]
    is [nrm : V -> R] that is non-negative, vanishes only at [0], scales
    by [abs] and satisfies the triangle inequality ([IsNormedModule]);
    the real normed spaces are the case [abs = Rabs], written [IsNormed].
    The norm is an explicit argument, as the distance of a metric and
    the inner product are, since one space carries many norms. The
    distance [norm_dist nrm u v = nrm (u - v)] is a metric, and a
    Banach module is a normed module complete in it ([IsBanachModule],
    with [IsBanach] the real case). Instances are in NormedInstances.

    [IsRing] does not ask for [1 ≠ 0], so [abs (- 1) = 1] fails over the
    trivial ring, where [abs 1 = 0]. What the signs need holds over every
    ring: [abs (- 1) * n = n] whenever [abs 1 * n = n]
    ([absval_neg_one_scale]).

    An absolute value takes every positive value on [R] and [C], but not
    on every ring, and rescaling a vector to a given norm needs it
    ([IsAbsSurjective]).

    Original; Axler, *Measure, Integration & Real Analysis*, Springer
    GTM 282 (2020), author's PDF dated 12 June 2026, 6.33, 6.36 and 6.37
    (over [R] or [C]), for the statements.

    Contents:
    1. Absolute values
    2. Normed modules
    3. The metric
    4. Banach modules
    5. Examples

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Topology Require Import Metric CompleteMetric.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Absolute values *)

Class IsAbsValue {K : Type} `{Plus K, Mult K, Zero K} (abs : K -> R) := {
  absval_nonneg : forall x : K, 0 ≤ abs x ;
  absval_zero : abs 0 = 0 ;
  absval_eq_zero : forall x : K, abs x = 0 -> x = 0 ;
  absval_mult : forall x y : K, abs (x * y) = abs x * abs y ;
  absval_triangle : forall x y : K, abs (x + y) ≤ abs x + abs y }.

Class IsAbsSurjective {K : Type} (abs : K -> R)
  := absval_surjective : forall t : R, 0 < t -> merely {c : K & abs c = t}.

(** * 2. Normed modules *)

Class IsNormedModule {K : Type} (V : Type) `{Plus K, Mult K, One K}
  `{Plus V, Zero V, Neg V, Scalar K V} (abs : K -> R) (nrm : V -> R) := {
  normed_module :: IsLeftModule K V ;
  normed_nonneg : forall v : V, 0 ≤ nrm v ;
  normed_zero : forall v : V, nrm v = 0 -> v = 0 ;
  normed_scalar : forall (c : K) (v : V), nrm (scalar c v) = abs c * nrm v ;
  normed_triangle : forall u v : V, nrm (u + v) ≤ nrm u + nrm v }.

End Classical.

Notation IsNormed V nrm := (IsNormedModule V Rabs nrm).

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Definition norm_dist {V : Type} `{Plus V, Neg V} (nrm : V -> R) (u v : V) : R := nrm (u - v).

Section Normed.

  Context {K : Type} `{IsRing K} (abs : K -> R) `{!IsAbsValue abs}.

  (** [a = abs (- 1)] has [a * a = abs 1], so
      [(a + 1) * (a * n) = abs 1 * n + a * n = (a + 1) * n], and
      [a + 1 > 0] cancels. *)
  Lemma absval_neg_one_scale (n : R) (h : abs 1 * n = n) : abs (- (1 : K)) * n = n.
  Proof.
    pose proof (absval_nonneg (abs := abs) (- (1 : K))) as a.
    assert (e : abs (- (1 : K)) * abs (- (1 : K)) = abs 1).
    { refine ((absval_mult _ _)^ @ ap abs _).
      refine (ring_neg_mult_l _ _ @ ap neg (ring_neg_mult_r _ _) @ ring_neg_neg _ @ _).
      exact (monoid_unit_l (op := mult) _). }
    assert (p : 0 < abs (- (1 : K)) + 1) by linarith.
    assert (q : (abs (- (1 : K)) + 1) * (abs (- (1 : K)) * n) = (abs (- (1 : K)) + 1) * n).
    { transitivity ((abs (- (1 : K)) * abs (- (1 : K))) * n + abs (- (1 : K)) * n); [cring_paths |].
      rewrite e, h. cring_paths. }
    apply Rle_antisym; apply (Rmult_le_reg_l _ _ _ p); right; [exact q | exact q^].
  Qed.

  Lemma absval_neg (x : K) : abs (- x) = abs x.
  Proof.
    assert (e : abs (- x) = abs (- (1 : K)) * abs x).
    { refine (ap abs _ @ absval_mult _ _).
      refine (_ @ (ring_neg_mult_l _ _)^).
      exact (ap neg (monoid_unit_l (op := mult) _)^). }
    refine (e @ absval_neg_one_scale _ _).
    refine ((absval_mult _ _)^ @ ap abs (monoid_unit_l (op := mult) _)).
  Qed.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar K V} (nrm : V -> R)
    `{!IsNormedModule V abs nrm}.

  Lemma normed_norm_zero : nrm 0 = 0.
  Proof.
    pose proof (normed_scalar (abs := abs) (nrm := nrm) 0 0) as e.
    rewrite absval_zero, scalar_zero_l in e. refine (e @ _). cring_paths.
  Qed.

  Lemma normed_neg (v : V) : nrm (- v) = nrm v.
  Proof.
    pose proof (normed_scalar (abs := abs) (nrm := nrm) 1 v) as e1.
    rewrite scalar_one in e1.
    pose proof (normed_scalar (abs := abs) (nrm := nrm) (- (1 : K)) v) as e2.
    rewrite scalar_neg_l, scalar_one in e2.
    exact (e2 @ absval_neg_one_scale _ e1^).
  Qed.

  Lemma normed_minus_sym (u v : V) : nrm (u - v) = nrm (v - u).
  Proof.
    refine ((normed_neg _)^ @ ap nrm _).
    refine (group_inv_op (op := plus) u (- v) @ _).
    exact (ap (fun w => w + - u) (group_inv_inv (op := plus) v)).
  Qed.

  Lemma normed_minus_split (u v w : V) : nrm (u - w) ≤ nrm (u - v) + nrm (v - w).
  Proof.
    refine (Rle_trans _ _ _ _ (normed_triangle (abs := abs) _ _)). right.
    apply (ap nrm).
    refine (_ @ sg_assoc (op := plus) _ _ _).
    refine (ap (plus u) _).
    refine ((monoid_unit_l (op := plus) _)^ @ ap (fun x => x + - w) (group_inv_l (op := plus) v)^
            @ (sg_assoc (op := plus) _ _ _)^).
  Qed.

  Lemma normed_triangle_inv (u v : V) : Rabs (nrm u - nrm v) ≤ nrm (u - v).
  Proof.
    pose proof (normed_triangle (abs := abs) (nrm := nrm) (u - v) v) as a.
    assert (e : (u - v) + v = u).
    { refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus u) (group_inv_l (op := plus) v) @ _).
      exact (monoid_unit_r (op := plus) u). }
    rewrite e in a.
    pose proof (normed_triangle (abs := abs) (nrm := nrm) (v - u) u) as b.
    assert (e' : (v - u) + u = v).
    { refine ((sg_assoc (op := plus) _ _ _)^ @ ap (plus v) (group_inv_l (op := plus) u) @ _).
      exact (monoid_unit_r (op := plus) v). }
    rewrite e', <- (normed_minus_sym u v) in b.
    apply Rabs_le; linarith.
  Qed.

  (** * 3. The metric *)

  Global Instance ismetric_norm_dist : IsMetric (norm_dist nrm).
  Proof.
    split.
    - intro u. exact (ap nrm (group_inv_r (op := plus) u) @ normed_norm_zero).
    - intros u v e.
      exact (group_eq_of_op_inv (op := plus) u v (normed_zero (abs := abs) (nrm := nrm) (u - v) e)).
    - exact normed_minus_sym.
    - exact normed_minus_split.
  Qed.

End Normed.

(** * 4. Banach modules *)

Class IsBanachModule {K : Type} (V : Type) `{Plus K, Mult K, Zero K, One K, Neg K}
  `{Plus V, Zero V, Neg V, Scalar K V} (abs : K -> R) `{!IsRing K} `{!IsAbsValue abs}
  (nrm : V -> R) := {
  banach_normed :: IsNormedModule V abs nrm ;
  banach_complete :: IsComplete (norm_dist nrm) }.

End Classical.

Notation IsBanach V nrm := (IsBanachModule V Rabs nrm).

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 5. Examples

    On the reals, the distance of the absolute value is [Rdist]. *)

Example norm_dist_Rabs (x y : R) : norm_dist Rabs x y = Rdist x y := idpath.

End Classical.
