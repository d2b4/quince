(** Linearity, monotonicity and bounds of the integral on [a, b]. A
    number squeezed by lower and upper sums arbitrarily close together
    makes the function integrable with that number as its integral
    ([approx], [squeeze_integrable], [RiemannInt_squeeze]); from the
    Darboux algebra, the integral of [f + g] is the sum of the
    integrals, that of [k f] is [k] times that of [f], and so for
    opposites and differences. A function below another on [a, b] has
    the smaller integral, and bounds [m ≤ f ≤ M] on [a, b] give
    [m (b - a) ≤ ∫ f ≤ M (b - a)].

    Original. The statements follow Rocq Stdlib's RiemannInt.v
    (rocq-stdlib 9.1.0: [RiemannInt_P10] and [RiemannInt_P13] for
    linearity, [RiemannInt_P19] for monotonicity,
    [Riemann_integrable_scal]), here named for what they state;
    nothing is copied.

    Contents:
    1. Squeezing between lower and upper sums
    2. Sums
    3. Scalars, opposites, differences
    4. Monotonicity and bounds

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Sequences LimitAlgebra DarbouxSums DarbouxAlgebra DarbouxPlus Integral.
Local Open Scope hierarchy_scope.

(** * 1. Squeezing between lower and upper sums *)

Definition approx (f : R -> R) (a b J eps : R) : Type
  := {s : R & {S : R & prod (prod (lower_sum f a b s) (upper_sum f a b S))
                            (prod (prod (s ≤ J) (J ≤ S)) (S - s < eps))}}.

Definition squeezed (f : R -> R) (a b J : R) : Type
  := forall eps, 0 < eps -> merely (approx f a b J eps).

Lemma squeeze_integrable (f : R -> R) (a b J : R) : squeezed f a b J -> Riemann_integrable f a b.
Proof.
  intros h eps he. refine (Trunc_functor (-1) _ (h eps he)).
  intros [s [S [[hs hS] [_ d]]]]. exact (s; (S; (hs, hS, d))).
Qed.

Lemma RiemannInt_squeeze `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b J : R) (pr : Riemann_integrable f a b)
  : squeezed f a b J -> RiemannInt f a b pr = J.
Proof.
  intro h. destruct (RiemannInt_is_integral f a b pr) as [h1 h2].
  apply cond_eq. intros eps he. refine (Trunc_rec _ (h eps he)).
  intros [s [S [[hs hS] [[sJ JS] d]]]].
  exact (Rdist_within s S _ J eps (h1 s hs) (h2 S hS) sJ JS d).
Qed.

Lemma integrable_squeezed `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (pr : Riemann_integrable f a b)
  : squeezed f a b (RiemannInt f a b pr).
Proof.
  intros eps he. destruct (RiemannInt_is_integral f a b pr) as [h1 h2].
  refine (Trunc_functor (-1) _ (pr eps he)). intros [s [S [[hs hS] d]]].
  exact (s; (S; (hs, hS, ((h1 s hs, h2 S hS), d)))).
Qed.

Lemma squeezed_ext (f g : R -> R) (a b J : R) : (forall y, f y = g y)
  -> squeezed f a b J -> squeezed g a b J.
Proof.
  intros p h eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [s [S [[hs hS] r]]].
  exact (s; (S; (lower_sum_ext f g a b s p hs, upper_sum_ext f g a b S p hS, r))).
Qed.

(** Integrals of pointwise equal functions agree. *)
Lemma RiemannInt_ext `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a b : R) (pf : Riemann_integrable f a b)
  (pg : Riemann_integrable g a b) (e : forall y, f y = g y)
  : RiemannInt f a b pf = RiemannInt g a b pg.
Proof. exact (RiemannInt_squeeze g a b _ pg (squeezed_ext f g a b _ e (integrable_squeezed f a b pf)))^. Qed.

Lemma approx_gap `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b s S : R) : lower_sum f a b s -> upper_sum f a b S -> 0 ≤ S - s.
Proof.
  intros hs hS.
  refine (Rle_rewrite_l (x := s - s) _ (Rplus_le_compat_r _ _ _ (lower_le_upper f a b s S hs hS))).
  cring_paths.
Qed.

(** * 2. Sums *)

Lemma squeezed_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a b I J : R)
  : squeezed f a b I -> squeezed g a b J -> squeezed (fun y => f y + g y) a b (I + J).
Proof.
  intros hf hg eps he.
  refine (Trunc_rec _ (hf (eps / 2) (Rhalf_pos eps he))). intros [s1 [S1 [[l1 u1] [[a1 b1] d1]]]].
  refine (Trunc_functor (-1) _ (hg (eps / 2) (Rhalf_pos eps he))).
  intros [s2 [S2 [[l2 u2] [[a2 b2] d2]]]].
  refine (s1 + s2; (S1 + S2; (lower_sum_plus f g a b _ _ l1 l2, upper_sum_plus f g a b _ _ u1 u2,
                              ((Rplus_le_compat _ _ _ _ a1 a2, Rplus_le_compat _ _ _ _ b1 b2), _)))).
  refine (Rlt_rewrite_l (x := (S1 - s1) + (S2 - s2)) _ _); [cring_paths |].
  exact (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ d1 d2)).
Qed.

Lemma Riemann_integrable_plus `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (a b : R)
  : Riemann_integrable f a b -> Riemann_integrable g a b
    -> Riemann_integrable (fun y => f y + g y) a b.
Proof.
  intros pf pg.
  exact (squeeze_integrable _ a b _ (squeezed_plus f g a b _ _ (integrable_squeezed f a b pf)
                                       (integrable_squeezed g a b pg))).
Qed.

Lemma RiemannInt_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a b : R) (pf : Riemann_integrable f a b)
  (pg : Riemann_integrable g a b) (pr : Riemann_integrable (fun y => f y + g y) a b)
  : RiemannInt _ a b pr = RiemannInt f a b pf + RiemannInt g a b pg.
Proof.
  exact (RiemannInt_squeeze _ a b _ pr (squeezed_plus f g a b _ _ (integrable_squeezed f a b pf)
                                          (integrable_squeezed g a b pg))).
Qed.

(** * 3. Scalars, opposites, differences *)

Lemma squeezed_opp `{ua : Univalence}
  (f : R -> R) (a b J : R) : squeezed f a b J -> squeezed (fun y => - f y) a b (- J).
Proof.
  intros h eps he. refine (Trunc_functor (-1) _ (h eps he)). intros [s [S [[hs hS] [[sJ JS] d]]]].
  refine (- S; (- s; (upper_sum_opp f a b S hS, lower_sum_opp f a b s hs,
                       ((Ropp_le_contravar _ _ JS, Ropp_le_contravar _ _ sJ), _)))).
  refine (Rlt_rewrite_l _ d). cring_paths.
Qed.

Lemma squeezed_scal_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : R) (f : R -> R) (a b J : R) : 0 ≤ k
  -> squeezed f a b J -> squeezed (fun y => k * f y) a b (k * J).
Proof.
  intros hk h eps he.
  pose proof (Rlt_plus_pos k 1 Rlt_0_1) as hk1. pose proof (Rle_lt_trans _ _ _ hk hk1) as hk1'.
  refine (Trunc_functor (-1) _ (h _ (Rdiv_pos eps _ he hk1'))). intros [s [S [[hs hS] [[sJ JS] d]]]].
  refine (k * s; (k * S; (lower_sum_scal k f a b s hk hs, upper_sum_scal k f a b S hk hS,
            ((Rmult_le_compat_l _ _ _ hk sJ, Rmult_le_compat_l _ _ _ hk JS), _)))).
  refine (Rlt_rewrite_l (x := k * (S - s)) _ _); [cring_paths |].
  exact (Rmult_bound_lt _ _ _ _ hk1' (Rlt_le_incl _ _ hk1) (approx_gap f a b s S hs hS) d).
Qed.

Lemma squeezed_scal `{lem : ExcludedMiddle} `{ua : Univalence} (k : R) (f : R -> R) (a b J : R)
  : squeezed f a b J -> squeezed (fun y => k * f y) a b (k * J).
Proof.
  intro h. destruct (Rle_lt_dec 0 k) as [hk | hk]; [exact (squeezed_scal_nonneg k f a b J hk h) |].
  pose proof (squeezed_opp _ a b _ (squeezed_scal_nonneg (- k) f a b J
                (Rlt_le_incl _ _ (Ropp_lt_0 k hk)) h)) as h'.
  refine (transport (squeezed _ a b) _ (squeezed_ext _ _ a b _ (fun y => _) h')); cring_paths.
Qed.

Lemma Riemann_integrable_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : R) (f : R -> R) (a b : R)
  : Riemann_integrable f a b -> Riemann_integrable (fun y => k * f y) a b.
Proof.
  intro pf. exact (squeeze_integrable _ a b _ (squeezed_scal k f a b _ (integrable_squeezed f a b pf))).
Qed.

Lemma RiemannInt_scal `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : R) (f : R -> R) (a b : R) (pf : Riemann_integrable f a b)
  (pr : Riemann_integrable (fun y => k * f y) a b)
  : RiemannInt _ a b pr = k * RiemannInt f a b pf.
Proof. exact (RiemannInt_squeeze _ a b _ pr (squeezed_scal k f a b _ (integrable_squeezed f a b pf))). Qed.

Lemma RiemannInt_opp `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (pf : Riemann_integrable f a b)
  (pr : Riemann_integrable (fun y => - f y) a b)
  : RiemannInt _ a b pr = - RiemannInt f a b pf.
Proof. exact (RiemannInt_squeeze _ a b _ pr (squeezed_opp f a b _ (integrable_squeezed f a b pf))). Qed.

Lemma RiemannInt_minus `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a b : R) (pf : Riemann_integrable f a b)
  (pg : Riemann_integrable g a b) (pr : Riemann_integrable (fun y => f y - g y) a b)
  : RiemannInt _ a b pr = RiemannInt f a b pf - RiemannInt g a b pg.
Proof.
  exact (RiemannInt_squeeze _ a b _ pr (squeezed_plus f _ a b _ _ (integrable_squeezed f a b pf)
           (squeezed_opp g a b _ (integrable_squeezed g a b pg)))).
Qed.

(** * 4. Monotonicity and bounds *)

Lemma RiemannInt_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f g : R -> R) (a b : R) (pf : Riemann_integrable f a b)
  (pg : Riemann_integrable g a b) (hfg : forall y, a ≤ y -> y ≤ b -> f y ≤ g y)
  : RiemannInt f a b pf ≤ RiemannInt g a b pg.
Proof.
  destruct (RiemannInt_lub f a b pf) as [_ least].
  destruct (RiemannInt_is_integral g a b pg) as [h1 _].
  apply least. intros s hs. refine (Trunc_rec _ hs). intro h.
  exact (h1 s (lower_sum_mono f g a b s hfg h)).
Qed.

Lemma RiemannInt_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b m M : R) (pf : Riemann_integrable f a b)
  (hm : forall y, a ≤ y -> y ≤ b -> m ≤ f y) (hM : forall y, a ≤ y -> y ≤ b -> f y ≤ M)
  : prod (m * (b - a) ≤ RiemannInt f a b pf) (RiemannInt f a b pf ≤ M * (b - a)).
Proof.
  pose proof (integrable_le f a b pf) as hab.
  destruct (RiemannInt_is_integral f a b pf) as [h1 h2].
  exact (h1 _ (lower_sum_one f a b m hab hm), h2 _ (upper_sum_one f a b M hab hM)).
Qed.

Example RiemannInt_scal_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (pr : Riemann_integrable (fun y => 2 * (fun _ => 1) y) 0 1)
  : RiemannInt _ 0 1 pr = 2 * 1.
Proof.
  pose proof (RiemannInt_scal 2 _ 0 1 (Riemann_integrable_const 1 0 1 (Rlt_le_incl _ _ Rlt_0_1)) pr)
    as p.
  rewrite p, RiemannInt_const. cring_paths.
Qed.
