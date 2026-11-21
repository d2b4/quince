(** The continuous functional calculus of a self-adjoint [T] with
    [0 ≤ T ≤ I] on a real Hilbert space. For [f] continuous on [[0, 1]],
    [cfc f hc v] is the limit of [B_{n+1} f (T) v], the Bernstein
    approximants of [f] applied to [T]; the sequence is Cauchy because
    [‖p(T) v − q(T) v‖ ≤ sup_{[0, 1]} |p − q| ‖v‖] for polynomial
    functions ([poly_op_dist]) and the approximants converge uniformly
    ([bernstein_uniform]). Then [‖cfc f v − p(T) v‖ ≤ sup |f − p| ‖v‖]
    for every polynomial function [p] ([cfc_approx]), from which: [cfc]
    agrees with [poly_op] on polynomial functions ([cfc_poly]), is bounded
    by the sup norm ([cfc_bound]), additive in [f] ([cfc_plus]), linear
    in [v] ([ismodulehom_cfc]) and self-adjoint ([cfc_selfadjoint]).

    Written here, after the route of the hint for section 27's bounded
    self-adjoint operators (step 6). Schnaubelt's notes (KIT, 2025),
    Theorem 4.11, as that hint records its reading of them, state the
    calculus on the spectrum and prove it through the spectral radius;
    here the calculus is on [[0, 1]] and the bound is the sup over
    [[0, 1]].

    Contents:
    1. Uniform convergence of the Bernstein approximants
    2. Differences of polynomial functions of [T]
    3. The calculus
    4. Its first properties
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import AbsTriangle.
From Quince.Reals Require Import Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import Space.
From Quince.Topology Require Import Metric.
From Quince.Topology Require Import FilterConstructions.
From Quince.Topology Require Import FilterLimit.
From Quince.Topology Require Import MetricLimit.
From Quince.Topology Require Import CompleteMetric.
From Quince.Topology Require Import InnerNorm.
From Quince.Topology Require Import Hilbert.
From Quince.Analysis Require Import PolyFun.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Analysis Require Import UniformContinuity.
From Quince.Analysis Require Import Sequences.
From Quince.Probability Require Import Bernstein.
From Quince.Probability Require Import Weierstrass.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PolyOperator.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import PolyOperatorBound.

Local Open Scope hierarchy_scope.

(** * 1. Uniform convergence of the Bernstein approximants *)

Lemma bernstein_uniform `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (hc : continuous_on f 0 1) (eps : R) (he : 0 < eps)
  : merely {N : nat & forall n x, (N <= n)%nat -> 0 ≤ x -> x ≤ 1
                                  -> Rabs (bernstein f (S n) x - f x) ≤ eps}.
Proof.
  assert (e2 : 0 < eps / 2) by exact (Rmult_lt_0_compat _ _ he (Rinv_pos _ Rlt_0_2)).
  pose proof (continuity_ab_abs_bound f 0 1 (Rlt_le_incl _ _ Rlt_0_1) hc) as hM.
  pose proof (Heine_cor2 f 0 1 hc (eps / 2) e2) as hd.
  strip_truncations. destruct hM as [M hM], hd as [d [d0 hd]].
  pose proof (Rle_trans _ _ _ (Rabs_pos _) (hM 0 (Rle_refl 0) (Rlt_le_incl _ _ Rlt_0_1))) as M0.
  set (K := 2 * M / (d * d)).
  assert (dd : 0 < d * d) by exact (Rmult_lt_0_compat _ _ d0 d0).
  assert (K0 : 0 ≤ K).
  { apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ dd))]. }
  assert (K1 : 0 < K + 1) by linarith.
  pose proof (archimedes_inv (eps / 2 / (K + 1)) (Rmult_lt_0_compat _ _ e2 (Rinv_pos _ K1)))
    as hN.
  strip_truncations. destruct hN as [m hm].
  apply tr. exists m. intros n x hn x0 x1.
  pose proof (bernstein_error x x0 x1 f M (eps / 2) d d0 hM hd n) as q.
  change (Rabs (bernstein f (S n) x - f x) ≤ eps / 2 + K / INR (S n)) in q.
  pose proof (Rinv_le_contravar _ _ (INR_S_pos m) (INR_le (S m) (S n) (leq_succ hn))) as r.
  pose proof (Rmult_le_compat_l _ _ _ K0 r) as r'.
  assert (t : K / INR (S m) < eps / 2).
  { pose proof (Rlt_le_incl _ _ (Rinv_pos _ (INR_S_pos m))) as n0.
    refine (Rle_lt_trans _ ((K + 1) * / INR (S m)) _ _ _).
    - refine (Rmult_le_compat_r _ _ _ n0 _). linarith.
    - pose proof (Rmult_lt_compat_l _ _ _ K1 hm) as u.
      assert (e : (K + 1) * (eps / 2 / (K + 1)) = eps / 2)
        by (cfield_paths; split; [exact (Rlt_neq _ Rlt_0_2) | exact (Rlt_neq _ K1)]).
      rewrite e in u. exact u. }
  assert (e : eps / 2 + eps / 2 = eps) by (cfield_paths; exact (Rlt_neq _ Rlt_0_2)).
  change (K * / INR (S n) ≤ K * / INR (S m)) in r'.
  change (K * / INR (S m) < eps / 2) in t.
  change (Rabs (bernstein f (S n) x - f x) ≤ eps / 2 + K * / INR (S n)) in q.
  linarith.
Qed.

(** A number below [eps C] for every [eps > 0], [C ≥ 0] fixed, is at most [0]. *)
Lemma le_of_eps_mult `{lem : ExcludedMiddle} `{ua : Univalence} (X C : R) (C0 : 0 ≤ C)
    (h : forall eps, 0 < eps -> merely (X ≤ eps * C))
  : X ≤ 0.
Proof.
  apply Rle_0_epsilon. intros dl d0.
  assert (C1 : 0 < C + 1) by (pose proof Rlt_0_1; linarith).
  pose proof (Rmult_lt_0_compat _ _ d0 (Rinv_pos _ C1)) as e0.
  pose proof (h _ e0) as q. strip_truncations.
  assert (e : dl - dl / (C + 1) * C = dl / (C + 1)) by (cfield_paths; exact (Rlt_neq _ C1)).
  change (0 < dl * / (C + 1)) in e0. change (dl - dl * / (C + 1) * C = dl * / (C + 1)) in e.
  change (X ≤ dl * / (C + 1) * C) in q.
  linarith.
Qed.

(** Two numbers within [eps] of a third differ by at most [2 eps]. *)
Lemma abs_sub_le `{lem : ExcludedMiddle} `{ua : Univalence} (a b c eps : R) (ha : Rabs (a - c) ≤ eps) (hb : Rabs (b - c) ≤ eps)
  : Rabs (a - b) ≤ eps + eps.
Proof.
  destruct (Rabs_le_bounds _ _ ha) as [a0 a1], (Rabs_le_bounds _ _ hb) as [b0 b1].
  apply Rabs_le; linarith.
Qed.

Lemma abs_swap_le `{lem : ExcludedMiddle} `{ua : Univalence} (a b eps : R) (h : Rabs (a - b) ≤ eps) : Rabs (b - a) ≤ eps.
Proof. destruct (Rabs_le_bounds _ _ h) as [l0 l1]. apply Rabs_le; linarith. Qed.

Section ContinuousCalculus.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  Local Notation nrm := (inner_norm ip).
  Local Notation dist := (inner_dist ip).

  (** The metric topology of the norm, for limits of sequences in [V]. *)
  #[local] Instance open_V : Open V := open_metric dist.

  (** * 2. Differences of polynomial functions of [T] *)

  (** A derivation of [p − q]. *)
  Definition polyfun_sub {p q : R -> R} (hp : IsPolyFun p) (hq : IsPolyFun q)
    : IsPolyFun (fun x => p x + (fun _ => - (1 : R)) x * q x)
    := polyfun_plus _ _ hp (polyfun_mult _ _ (polyfun_const (- (1 : R))) hq).

  Lemma scalar_neg_one (x : V) : scalar (- (1 : R)) x = - x.
  Proof.
    pose proof (inner_module (ip := ip)).
    rewrite (scalar_neg_l (R := R)), (scalar_one x). reflexivity.
  Qed.

  Lemma poly_op_sub {p q : R -> R} (hp : IsPolyFun p) (hq : IsPolyFun q) (v : V)
    : poly_op (polyfun_sub hp hq) T v = poly_op hp T v - poly_op hq T v.
  Proof. cbn [poly_op polyfun_sub]. rewrite scalar_neg_one. reflexivity. Qed.

  (** [‖p(T) v − q(T) v‖ ≤ e ‖v‖] when [|p − q| ≤ e] on [[0, 1]]. *)
  Theorem poly_op_dist {p q : R -> R} (hp : IsPolyFun p) (hq : IsPolyFun q) (e : R)
      (h : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (p x - q x) ≤ e) (v : V)
    : dist (poly_op hp T v) (poly_op hq T v) ≤ e * nrm v.
  Proof.
    unfold inner_dist. rewrite <- poly_op_sub.
    apply (poly_op_bound ip T sT h0 h1). intros x x0 x1.
    assert (z : p x + (fun _ => - (1 : R)) x * q x = p x - q x) by (cbn beta; cring_paths).
    rewrite z. exact (h x x0 x1).
  Qed.

  Lemma dist_plus_le (a b c d : V) : dist (a + b) (c + d) ≤ dist a c + dist b d.
  Proof.
    pose proof (inner_module (ip := ip)).
    unfold inner_dist. rewrite (abgroup_minus_interchange a b c d).
    exact (inner_norm_triangle ip _ _).
  Qed.

  Lemma norm_le_dist (a b : V) : nrm a ≤ dist a b + nrm b.
  Proof.
    pose proof (inner_module (ip := ip)).
    pose proof (inner_norm_triangle ip (a - b) b) as t.
    rewrite (group_inv_op_cancel_r (op := plus) a b) in t. exact t.
  Qed.

  (** * 3. The calculus *)

  Local Notation beta f n := (poly_op (bernstein_polyfun f (S n)) T).

  Lemma bernstein_op_cauchy (f : R -> R) (hc : continuous_on f 0 1) (v : V)
    : IsCauchy dist (fun n => beta f n v).
  Proof.
    intros e he.
    pose proof (inner_norm_nonneg ip v) as n0.
    assert (K0 : 0 < 2 * (nrm v + 1)) by (pose proof Rlt_0_1; linarith).
    pose proof (Rmult_lt_0_compat _ _ he (Rinv_pos _ K0)) as ep.
    pose proof (bernstein_uniform f hc _ ep) as hN. strip_truncations. destruct hN as [N hN].
    apply tr. exists N. intros m n hm hn.
    refine (Rle_lt_trans _ _ _ (poly_op_dist _ _ _ (fun x x0 x1 =>
              abs_sub_le _ _ _ _ (hN m x hm x0 x1) (hN n x hn x0 x1)) v) _).
    assert (z : e - (e / (2 * (nrm v + 1)) + e / (2 * (nrm v + 1))) * nrm v
                = e / (nrm v + 1)).
    { assert (K1 : 0 < nrm v + 1) by (pose proof Rlt_0_1; linarith).
      cfield_paths; repeat split;
        first [exact (Rlt_neq _ Rlt_0_2) | exact (Rlt_neq _ K0) | exact (Rlt_neq _ K1)]. }
    assert (K1 : 0 < nrm v + 1) by (pose proof Rlt_0_1; linarith).
    pose proof (Rmult_lt_0_compat _ _ he (Rinv_pos _ K1)) as q.
    change (0 < e / (nrm v + 1)) in q. linarith.
  Qed.

  (** [f(T) v], the limit of [B_{n+1} f (T) v]. *)
  Definition cfc (f : R -> R) (hc : continuous_on f 0 1) (v : V) : V
    := (lim_complete dist (fun n => beta f n v) (bernstein_op_cauchy f hc v)).1.

  Lemma cfc_lim (f : R -> R) (hc : continuous_on f 0 1) (v : V)
    : is_lim (fun n => beta f n v) eventually (cfc f hc v).
  Proof. exact (lim_complete dist (fun n => beta f n v) (bernstein_op_cauchy f hc v)).2. Qed.

  (** [‖f(T) v − p(T) v‖ ≤ e ‖v‖] when [|f − p| ≤ e] on [[0, 1]]. *)
  Theorem cfc_approx (f : R -> R) (hc : continuous_on f 0 1) {p : R -> R} (hp : IsPolyFun p)
      (e : R) (h : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x - p x) ≤ e) (v : V)
    : dist (cfc f hc v) (poly_op hp T v) ≤ e * nrm v.
  Proof.
    pose proof (inner_norm_nonneg ip v) as n0.
    enough (q : dist (cfc f hc v) (poly_op hp T v) - e * nrm v ≤ 0) by linarith.
    apply (le_of_eps_mult _ (1 + nrm v)); [linarith |]. intros eps he.
    pose proof (fst (is_lim_sequence_metric_iff dist _ _) (cfc_lim f hc v) eps he) as a.
    pose proof (bernstein_uniform f hc eps he) as b.
    strip_truncations. destruct a as [N1 a], b as [N2 b]. apply tr.
    pose (n := nat_max N1 N2).
    pose proof (Rlt_le_incl _ _ (a n (leq_nat_max_l N1 N2))) as a'.
    assert (hb : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (bernstein f (S n) x - p x) ≤ eps + e).
    { intros x x0 x1. pose proof (b n x (leq_nat_max_r N1 N2) x0 x1) as b1.
      destruct (Rabs_le_bounds _ _ b1) as [c0 c1], (Rabs_le_bounds _ _ (h x x0 x1)) as [e0 e1].
      apply Rabs_le; linarith. }
    pose proof (poly_op_dist (bernstein_polyfun f (S n)) hp _ hb v) as c.
    pose proof (dist_tri (cfc f hc v) (beta f n v) (poly_op hp T v)) as t.
    assert (z : (eps + e) * nrm v = eps * nrm v + e * nrm v) by cring_paths.
    assert (z' : eps * (1 + nrm v) = eps + eps * nrm v) by cring_paths.
    rewrite z in c. rewrite z'. linarith.
  Qed.

  (** * 4. Its first properties *)

  Lemma bernstein_close (f : R -> R) (hc : continuous_on f 0 1) (eps : R) (he : 0 < eps)
    : merely {n : nat & forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x - bernstein f (S n) x) ≤ eps}.
  Proof.
    pose proof (bernstein_uniform f hc eps he) as b. strip_truncations. destruct b as [N b].
    apply tr. exists N. intros x x0 x1. exact (abs_swap_le _ _ _ (b N x (leq_refl N) x0 x1)).
  Qed.

  (** On a polynomial function, [cfc] is [poly_op]. *)
  Theorem cfc_poly {f : R -> R} (hf : IsPolyFun f) (hc : continuous_on f 0 1) (v : V)
    : cfc f hc v = poly_op hf T v.
  Proof.
    apply (dist_eq (d := dist)). apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
    assert (h : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x - f x) ≤ 0).
    { intros x _ _. assert (z : f x - f x = 0) by cring_paths. rewrite z, Rabs_R0.
      exact (Rle_refl 0). }
    pose proof (cfc_approx f hc hf 0 h v) as q.
    assert (z : 0 * nrm v = 0) by cring_paths. rewrite z in q. exact q.
  Qed.

  (** [‖f(T) v‖ ≤ c ‖v‖] when [|f| ≤ c] on [[0, 1]]. *)
  Theorem cfc_bound (f : R -> R) (hc : continuous_on f 0 1) (c : R)
      (hfc : forall x, 0 ≤ x -> x ≤ 1 -> Rabs (f x) ≤ c) (v : V)
    : nrm (cfc f hc v) ≤ c * nrm v.
  Proof.
    enough (q : nrm (cfc f hc v) - c * nrm v ≤ 0) by linarith.
    apply (le_of_eps_mult _ (nrm v) (inner_norm_nonneg ip v)). intros eps he.
    pose proof (bernstein_close f hc eps he) as b. strip_truncations. destruct b as [n b].
    apply tr.
    pose proof (cfc_approx f hc (bernstein_polyfun f (S n)) eps b v) as a.
    pose proof (bernstein_op_bound ip T sT h0 h1 f c hfc (S n) v) as q.
    pose proof (norm_le_dist (cfc f hc v) (beta f n v)) as t.
    linarith.
  Qed.

  (** [(f + g)(T) = f(T) + g(T)]. *)
  Theorem cfc_plus (f g : R -> R) (hf : continuous_on f 0 1) (hg : continuous_on g 0 1)
      (hfg : continuous_on (fun x => f x + g x) 0 1) (v : V)
    : cfc (fun x => f x + g x) hfg v = cfc f hf v + cfc g hg v.
  Proof.
    apply (dist_eq (d := dist)). apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
    pose proof (inner_norm_nonneg ip v) as n0.
    apply (le_of_eps_mult _ (4 * nrm v)); [linarith |]. intros eps he.
    pose proof (bernstein_close f hf eps he) as a. pose proof (bernstein_close g hg eps he) as b.
    strip_truncations. destruct a as [n a], b as [m b]. apply tr.
    pose (hpq := polyfun_plus _ _ (bernstein_polyfun f (S n)) (bernstein_polyfun g (S m))).
    assert (hb : forall x, 0 ≤ x -> x ≤ 1
                 -> Rabs (f x + g x - (bernstein f (S n) x + bernstein g (S m) x)) ≤ eps + eps).
    { intros x x0 x1.
      destruct (Rabs_le_bounds _ _ (a x x0 x1)) as [c0 c1],
        (Rabs_le_bounds _ _ (b x x0 x1)) as [d0 d1].
      apply Rabs_le; linarith. }
    pose proof (cfc_approx _ hfg hpq _ hb v) as q1. cbn [poly_op hpq] in q1.
    pose proof (cfc_approx f hf (bernstein_polyfun f (S n)) eps a v) as q2.
    pose proof (cfc_approx g hg (bernstein_polyfun g (S m)) eps b v) as q3.
    rewrite (dist_sym (cfc f hf v)) in q2. rewrite (dist_sym (cfc g hg v)) in q3.
    pose proof (dist_tri (cfc (fun x => f x + g x) hfg v)
                  (poly_op (bernstein_polyfun f (S n)) T v + poly_op (bernstein_polyfun g (S m)) T v)
                  (cfc f hf v + cfc g hg v)) as t.
    pose proof (dist_plus_le (poly_op (bernstein_polyfun f (S n)) T v)
                  (poly_op (bernstein_polyfun g (S m)) T v) (cfc f hf v) (cfc g hg v)) as t'.
    assert (z : (eps + eps) * nrm v = eps * nrm v + eps * nrm v) by cring_paths.
    assert (z' : eps * (4 * nrm v) = 4 * (eps * nrm v)) by cring_paths.
    rewrite z in q1. rewrite z'. linarith.
  Qed.

  (** Each [f(T)] is linear. *)
  Theorem ismodulehom_cfc (f : R -> R) (hc : continuous_on f 0 1)
    : IsModuleHom (R := R) (cfc f hc).
  Proof.
    pose proof (inner_module (ip := ip)).
    srapply Build_IsModuleHom.
    - intros u w. apply (dist_eq (d := dist)).
      apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
      pose proof (inner_norm_nonneg ip u). pose proof (inner_norm_nonneg ip w).
      pose proof (inner_norm_nonneg ip (u + w)).
      apply (le_of_eps_mult _ (nrm (u + w) + nrm u + nrm w)); [linarith |]. intros eps he.
      pose proof (bernstein_close f hc eps he) as b. strip_truncations. destruct b as [n b].
      apply tr. pose proof (ismodulehom_poly_op ip T (bernstein_polyfun f (S n))).
      pose proof (cfc_approx f hc (bernstein_polyfun f (S n)) eps b (u + w)) as q1.
      pose proof (cfc_approx f hc (bernstein_polyfun f (S n)) eps b u) as q2.
      pose proof (cfc_approx f hc (bernstein_polyfun f (S n)) eps b w) as q3.
      rewrite (modulehom_plus (R := R) (beta f n)) in q1.
      rewrite (dist_sym (cfc f hc u)) in q2. rewrite (dist_sym (cfc f hc w)) in q3.
      pose proof (dist_tri (cfc f hc (u + w)) (beta f n u + beta f n w)
                    (cfc f hc u + cfc f hc w)) as t.
      pose proof (dist_plus_le (beta f n u) (beta f n w) (cfc f hc u) (cfc f hc w)) as t'.
      assert (z : eps * (nrm (u + w) + nrm u + nrm w)
                  = eps * nrm (u + w) + eps * nrm u + eps * nrm w) by cring_paths.
      rewrite z. linarith.
    - intros r u. apply (dist_eq (d := dist)).
      apply Rle_antisym; [| exact (inner_norm_nonneg ip _)].
      pose proof (inner_norm_nonneg ip u). pose proof (inner_norm_nonneg ip (scalar r u)).
      pose proof (Rabs_pos r).
      pose proof (Rmult_le_pos _ _ (Rabs_pos r) (inner_norm_nonneg ip u)).
      apply (le_of_eps_mult _ (nrm (scalar r u) + Rabs r * nrm u)); [linarith |].
      intros eps he.
      pose proof (bernstein_close f hc eps he) as b. strip_truncations. destruct b as [n b].
      apply tr. pose proof (ismodulehom_poly_op ip T (bernstein_polyfun f (S n))).
      pose proof (cfc_approx f hc (bernstein_polyfun f (S n)) eps b (scalar r u)) as q1.
      pose proof (cfc_approx f hc (bernstein_polyfun f (S n)) eps b u) as q2.
      rewrite (modulehom_scalar (R := R) (beta f n)) in q1.
      assert (e : dist (scalar r (beta f n u)) (scalar r (cfc f hc u))
                  = Rabs r * dist (cfc f hc u) (beta f n u)).
      { unfold inner_dist. rewrite <- (scalar_neg_r (R := R)), <- (scalar_plus_r (R := R)),
          (inner_norm_scalar ip), <- (inner_norm_neg ip), (minus_sym ip). reflexivity. }
      pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos r) q2) as q2'.
      pose proof (dist_tri (cfc f hc (scalar r u)) (scalar r (beta f n u))
                    (scalar r (cfc f hc u))) as t.
      rewrite e in t.
      assert (z : eps * (nrm (scalar r u) + Rabs r * nrm u)
                  = eps * nrm (scalar r u) + Rabs r * (eps * nrm u)) by cring_paths.
      rewrite z. linarith.
  Qed.

  (** Each [f(T)] is self-adjoint. *)
  Theorem cfc_selfadjoint (f : R -> R) (hc : continuous_on f 0 1)
    : IsSelfAdjoint ip (cfc f hc).
  Proof.
    intros u w.
    pose proof (inner_norm_nonneg ip u) as nu. pose proof (inner_norm_nonneg ip w) as nw.
    pose proof (Rmult_le_pos _ _ nu nw) as nuw.
    assert (X0 : Rabs (ip (cfc f hc u) w - ip u (cfc f hc w)) ≤ 0).
    { apply (le_of_eps_mult _ (2 * (nrm u * nrm w))); [linarith |]. intros eps he.
      pose proof (bernstein_close f hc eps he) as b. strip_truncations. destruct b as [n b].
      apply tr.
      pose proof (cfc_approx f hc (bernstein_polyfun f (S n)) eps b u) as q1.
      pose proof (cfc_approx f hc (bernstein_polyfun f (S n)) eps b w) as q2.
      pose proof (poly_op_selfadjoint ip T sT (bernstein_polyfun f (S n)) u w) as sp.
      assert (e : ip (cfc f hc u) w - ip u (cfc f hc w)
                  = ip (cfc f hc u - beta f n u) w + ip u (beta f n w - cfc f hc w)).
      { rewrite (inner_plus_l ip), (inner_plus_r ip), (inner_neg_l ip), (inner_neg_r ip), sp.
        cring_paths. }
      rewrite e. refine (Rle_trans _ _ _ (Rabs_triang _ _) _).
      pose proof (inner_abs_le_norm ip (cfc f hc u - beta f n u) w) as a1.
      pose proof (inner_abs_le_norm ip u (beta f n w - cfc f hc w)) as a2.
      change (nrm (cfc f hc u - beta f n u)) with (dist (cfc f hc u) (beta f n u)) in a1.
      change (nrm (beta f n w - cfc f hc w)) with (dist (beta f n w) (cfc f hc w)) in a2.
      rewrite (dist_sym (beta f n w)) in a2.
      pose proof (Rmult_le_compat_r _ _ _ nw q1) as b1.
      pose proof (Rmult_le_compat_l _ _ _ nu q2) as b2.
      assert (z1 : eps * nrm u * nrm w = eps * (nrm u * nrm w)) by cring_paths.
      assert (z2 : nrm u * (eps * nrm w) = eps * (nrm u * nrm w)) by cring_paths.
      assert (z3 : eps * (2 * (nrm u * nrm w)) = eps * (nrm u * nrm w) + eps * (nrm u * nrm w))
        by cring_paths.
      rewrite z1 in b1. rewrite z2 in b2. rewrite z3. linarith. }
    destruct (Rabs_le_bounds _ _ X0) as [l0 l1].
    apply Rle_antisym; linarith.
  Qed.

  (** * 5. Examples *)

  (** The derivation of [p − q] for [p = x] and [q = 1]. *)
  Example polyfun_sub_id_one (v : V)
    : poly_op (polyfun_sub polyfun_id (polyfun_const 1)) T v = T v + scalar (- (1 : R)) (scalar 1 v)
    := idpath.

  (** The constant [1] gives the identity. *)
  Example cfc_one (hc : continuous_on (fun _ => 1) 0 1) (v : V) : cfc (fun _ => 1) hc v = v.
  Proof. rewrite (cfc_poly (polyfun_const 1) hc v). exact (scalar_one v). Qed.

End ContinuousCalculus.
