(** Additivity of the integral over adjacent intervals: a function
    integrable on [a, c] and on [c, b] is integrable on [a, b], and a
    function integrable on [a, b] is integrable on [a, c] and [c, b]
    for every [c] between; in both cases the integral over [a, b] is
    the sum of the two (Chasles' relation). Lower and upper sums
    concatenate and split at [c], and the gaps of the two halves add
    to the gap on the whole.

    Original. The statements follow Rocq Stdlib's RiemannInt.v
    (rocq-stdlib 9.1.0: [RiemannInt_P22], [RiemannInt_P23],
    [RiemannInt_P24], [RiemannInt_P26]), here named for what they
    state; nothing is copied.

    Contents:
    1. Integrability on adjacent intervals
    2. Integrability on sub-intervals
    3. Chasles' relation

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Analysis Require Import Sequences DarbouxSums DarbouxAlgebra Integral IntegralLinear.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. Integrability on adjacent intervals *)

Lemma squeezed_concat `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a c b I J : R)
  : squeezed f a c I -> squeezed f c b J -> squeezed f a b (I + J).
Proof.
  intros h1 h2 eps he.
  refine (Trunc_rec _ (h1 (eps / 2) (Rhalf_pos eps he))). intros [s1 [S1 [[l1 u1] [[a1 b1] d1]]]].
  refine (Trunc_functor (-1) _ (h2 (eps / 2) (Rhalf_pos eps he))).
  intros [s2 [S2 [[l2 u2] [[a2 b2] d2]]]].
  refine (s1 + s2; (S1 + S2; (lower_sum_concat f a c b _ _ l1 l2, upper_sum_concat f a c b _ _ u1 u2,
                              ((Rplus_le_compat _ _ _ _ a1 a2, Rplus_le_compat _ _ _ _ b1 b2), _)))).
  refine (Rlt_rewrite_l (x := (S1 - s1) + (S2 - s2)) _ _); [cring_paths |].
  exact (Rlt_rewrite_r (Rhalf_sum eps) (Rplus_lt_compat _ _ _ _ d1 d2)).
Qed.

Lemma Riemann_integrable_concat `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (a c b : R)
  : Riemann_integrable f a c -> Riemann_integrable f c b -> Riemann_integrable f a b.
Proof.
  intros p1 p2.
  exact (squeeze_integrable f a b _ (squeezed_concat f a c b _ _ (integrable_squeezed f a c p1)
                                       (integrable_squeezed f c b p2))).
Qed.

(** * 2. Integrability on sub-intervals *)

(** Lower and upper sums on [a, b] split at [c] into two pairs whose
    gaps add to the gap on [a, b]. *)
Lemma split_pair `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b c s S : R) (ac : a ≤ c) (cb : c ≤ b)
  (hs : lower_sum f a b s) (hS : upper_sum f a b S)
  : {s1 : R & {S1 : R & {s2 : R & {S2 : R &
      prod (prod (prod (lower_sum f a c s1) (upper_sum f a c S1))
                 (prod (lower_sum f c b s2) (upper_sum f c b S2)))
           (S - s = (S1 - s1) + (S2 - s2))}}}}.
Proof.
  destruct (lower_sum_split f a b s c hs ac cb) as [s1 [s2 [[l1 l2] p]]].
  destruct (upper_sum_split f a b S c hS ac cb) as [S1 [S2 [[u1 u2] q]]].
  exists s1, S1, s2, S2. refine (((l1, u1), (l2, u2)), _).
  rewrite p, q. cring_paths.
Qed.

Lemma gap_part_l `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z eps : R) : 0 ≤ y -> z = x + y -> z < eps -> x < eps.
Proof. intros hy p hz. rewrite p in hz. linarith. Qed.

Lemma Riemann_integrable_sub_l `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b c : R) (ac : a ≤ c) (cb : c ≤ b)
  : Riemann_integrable f a b -> Riemann_integrable f a c.
Proof.
  intros pr eps he. refine (Trunc_functor (-1) _ (pr eps he)). intros [s [S [[hs hS] d]]].
  destruct (split_pair f a b c s S ac cb hs hS) as [s1 [S1 [s2 [S2 [[[l1 u1] [l2 u2]] p]]]]].
  exact (s1; (S1; (l1, u1, gap_part_l _ _ _ _ (approx_gap f c b s2 S2 l2 u2) p d))).
Qed.

Lemma Riemann_integrable_sub_r `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b c : R) (ac : a ≤ c) (cb : c ≤ b)
  : Riemann_integrable f a b -> Riemann_integrable f c b.
Proof.
  intros pr eps he. refine (Trunc_functor (-1) _ (pr eps he)). intros [s [S [[hs hS] d]]].
  destruct (split_pair f a b c s S ac cb hs hS) as [s1 [S1 [s2 [S2 [[[l1 u1] [l2 u2]] p]]]]].
  refine (s2; (S2; (l2, u2, gap_part_l _ _ _ _ (approx_gap f a c s1 S1 l1 u1) (p @ _) d))).
  cring_paths.
Qed.

(** * 3. Chasles' relation *)

Theorem RiemannInt_Chasles `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a c b : R) (p1 : Riemann_integrable f a c)
  (p2 : Riemann_integrable f c b) (pr : Riemann_integrable f a b)
  : RiemannInt f a c p1 + RiemannInt f c b p2 = RiemannInt f a b pr.
Proof.
  exact (RiemannInt_squeeze f a b _ pr (squeezed_concat f a c b _ _ (integrable_squeezed f a c p1)
                                          (integrable_squeezed f c b p2)))^.
Qed.

Example RiemannInt_Chasles_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : R) (p1 : Riemann_integrable (fun _ => k) 0 1)
  (p2 : Riemann_integrable (fun _ => k) 1 2) (pr : Riemann_integrable (fun _ => k) 0 2)
  : RiemannInt _ 0 2 pr = k * (1 - 0) + k * (2 - 1).
Proof.
  rewrite <- (RiemannInt_Chasles _ _ _ _ p1 p2 pr), (RiemannInt_const k 0 1 p1),
    (RiemannInt_const k 1 2 p2).
  reflexivity.
Qed.
