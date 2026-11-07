(** The bounded linear maps [L(E, F)] are complete when [F] is
    ([iscomplete_bl], [isbanachmodule_bl]), over a commutative ring with an
    absolute value.

    A Cauchy sequence [u] of maps is Cauchy at each [v], since
    [nF (A v) ≤ ‖A‖ * nE v]. Its pointwise limit is linear, because limits
    are unique, and it is data, for the same reason, so no choice enters.
    A bound passes to a limit ([dist_le_of_lim]), which gives both the
    boundedness of the limit and the convergence in norm.

    Original; Axler, *Measure, Integration & Real Analysis*, Springer
    GTM 282 (2020), author's PDF dated 12 June 2026, 6.47 (pp. 168-169),
    for the statement and the route. Axler bounds the limit by the supremum
    of the norms of a Cauchy sequence; here one term past the Cauchy index
    suffices.

    Contents:
    1. Bounds pass to limits
    2. The pointwise limit
    3. Completeness
    4. Examples

    Layer: Functional.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Group Ring OrderedRing.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Topology Require Import Space FilterConstructions FilterLimit Metric MetricLimit CompleteMetric
  LinearFunctional.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear OperatorNorm BoundedLinearSpace.

Local Open Scope hierarchy_scope.

(** * 1. Bounds pass to limits *)

(** A bound on the distances to a sequence passes to its limit. *)
Lemma dist_le_of_lim `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d} (u : nat -> X) (x a : X)
  (l : @is_lim _ _ (open_metric d) u eventually x) (N : nat) (b : R)
  (h : forall n, (N <= n)%nat -> d a (u n) ≤ b)
  : d a x ≤ b.
Proof.
  destruct (ordered_field_trichotomy b (d a x)) as [[g | e] | g].
  - assert (p : 0 < d a x - b) by linarith.
    pose proof (fst (is_lim_sequence_metric_iff d u x) l _ p) as m.
    strip_truncations. destruct m as [M m].
    pose (n := nat_max N M).
    pose proof (h n (leq_nat_max_l N M)) as h1.
    pose proof (m n (leq_nat_max_r N M)) as h2.
    pose proof (dist_tri (d := d) a (u n) x) as t.
    pose proof (dist_sym (d := d) x (u n)) as s.
    rewrite s in h2.
    elim (Rlt_irrefl (d a x)). linarith.
  - exact (Rle_rewrite_l e (Rle_refl b)).
  - exact (Rlt_le_incl _ _ g).
Qed.

(** * 2. The pointwise limit *)

Section Limit.

  Context `{Funext} {K : Type} `{IsCommutativeRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}.

  Local Notation L := (BoundedLinear K nE nF).
  Local Notation nL := (bl_norm nE nF).

  Lemma bl_diff_le (A B : L) (v : E) : nF (A v - B v) ≤ nL (A - B) * nE v.
  Proof. exact (bl_le abs nE nF (A - B) v). Qed.

  Lemma bl_pointwise_cauchy (u : nat -> L) (c : IsCauchy (norm_dist nL) u) (v : E)
    : IsCauchy (norm_dist nF) (fun n => u n v).
  Proof.
    intros e he.
    pose proof (normed_nonneg (abs := abs) (nrm := nE) v) as hv.
    assert (p : 0 < e / (nE v + 1)) by exact (Rdiv_pos _ _ he (ltac:(linarith) : 0 < nE v + 1)).
    pose proof (c _ p) as h. strip_truncations. destruct h as [N h].
    refine (tr (N; fun m n hm hn => _)).
    refine (Rle_lt_trans _ _ _ (bl_diff_le (u m) (u n) v) _).
    refine (Rlt_rewrite_l _ (mult_lt_of_lt_div (nE v) e _ hv he (h m n hm hn))). unfold norm_dist. ring_paths.
  Qed.

  Lemma plus_minus_interchange (a b x y : F) : (a + b) - (x + y) = (a - x) + (b - y).
  Proof.
    refine (ap (plus (a + b)) (group_inv_op (op := plus) x y @ abgroup_comm (op := plus) _ _) @ _).
    exact (plus_interchange _ _ _ _).
  Qed.

  Context `{!IsComplete (norm_dist nF)} (u : nat -> L)
    (c : IsCauchy (norm_dist nL) u).

  Definition bl_lim (v : E) : F
    := (lim_complete (norm_dist nF) (fun n => u n v) (bl_pointwise_cauchy u c v)).1.

  Definition bl_lim_is_lim (v : E)
    : @is_lim _ _ (open_metric (norm_dist nF)) (fun n => u n v) eventually (bl_lim v)
    := (lim_complete (norm_dist nF) (fun n => u n v) (bl_pointwise_cauchy u c v)).2.

  Definition bl_lim_eps (v : E) (e : R) (he : 0 < e)
    : merely {N : nat & forall n, (N <= n)%nat -> nF (bl_lim v - u n v) < e}
    := fst (is_lim_sequence_metric_iff (norm_dist nF) _ _) (bl_lim_is_lim v) e he.

  Lemma bl_lim_plus (v w : E) : bl_lim (v + w) = bl_lim v + bl_lim w.
  Proof.
    apply (lim_unique (norm_dist nF) (fun n => u n (v + w)) _ _ (bl_lim_is_lim (v + w))).
    apply (snd (is_lim_sequence_metric_iff (norm_dist nF) _ _)). intros e he.
    pose proof (bl_lim_eps v _ (Rhalf_pos e he)) as a.
    pose proof (bl_lim_eps w _ (Rhalf_pos e he)) as b.
    strip_truncations. destruct a as [N a], b as [M b].
    refine (tr (nat_max N M; fun n hn => _)).
    unfold norm_dist. rewrite (modulehom_plus (R := K) (u n)), plus_minus_interchange.
    refine (Rle_lt_trans _ _ _ (normed_triangle (abs := abs) _ _)
              (Rlt_rewrite_r (Rhalf_sum e) (Rplus_lt_compat _ _ _ _ (a n _) (b n _)))).
    - exact (leq_trans (leq_nat_max_l N M) hn).
    - exact (leq_trans (leq_nat_max_r N M) hn).
  Qed.

  Lemma bl_lim_scalar (k : K) (v : E) : bl_lim (scalar k v) = scalar k (bl_lim v).
  Proof.
    apply (lim_unique (norm_dist nF) (fun n => u n (scalar k v)) _ _ (bl_lim_is_lim (scalar k v))).
    apply (snd (is_lim_sequence_metric_iff (norm_dist nF) _ _)). intros e he.
    pose proof (absval_nonneg (abs := abs) k) as hk.
    assert (p : 0 < e / (abs k + 1)) by exact (Rdiv_pos _ _ he (ltac:(linarith) : 0 < abs k + 1)).
    pose proof (bl_lim_eps v _ p) as a. strip_truncations. destruct a as [N a].
    refine (tr (N; fun n hn => _)).
    assert (e0 : norm_dist nF (scalar k (bl_lim v)) (u n (scalar k v))
                 = abs k * nF (bl_lim v - u n v)).
    { unfold norm_dist. rewrite (modulehom_scalar (R := K) (u n)), <- (scalar_neg_r k), <- (scalar_plus_r k).
      exact (normed_scalar (abs := abs) _ _). }
    rewrite e0. exact (mult_lt_of_lt_div (abs k) e _ hk he (a n hn)).
  Qed.

  Lemma norm_dist_zero (x : F) : norm_dist nF 0 x = nF x.
  Proof. exact (ap nF (monoid_unit_l (op := plus) (- x)) @ normed_neg abs nF x). Qed.

  (** Past the Cauchy index for [1], [nF (u n v)] is at most
      [(nL (u N) + 1) * nE v], and the bound passes to the limit. *)
  Global Instance isboundedlinear_bl_lim : IsBoundedLinear (K := K) nE nF bl_lim.
  Proof.
    refine (Build_IsBoundedLinear _ _ _ _ _ _ _ _ _ _
              (Build_IsModuleHom _ _ _ _ _ _ _ _ bl_lim_plus bl_lim_scalar) _).
    pose proof (c 1 Rlt_0_1) as h. strip_truncations. destruct h as [N h].
    pose proof (bl_norm_nonneg nE nF (u N)) as h0.
    assert (h6 : 0 ≤ nL (u N) + 1) by linarith.
    refine (tr (nL (u N) + 1; (h6, fun v => _))).
    pose proof (normed_nonneg (abs := abs) (nrm := nE) v) as hv.
    refine (Rle_rewrite_l (norm_dist_zero _)
              (dist_le_of_lim (norm_dist nF) (fun n => u n v) _ 0 (bl_lim_is_lim v) N _ (fun n hn => _))).
    refine (Rle_rewrite_l (norm_dist_zero _)^ _).
    pose proof (Rmult_le_compat_r _ _ _ hv (Rlt_le_incl _ _ (h n N hn (leq_refl N)))) as h1.
    pose proof (bl_diff_le (u n) (u N) v) as h2.
    pose proof (normed_triangle_inv abs nF (u n v) (u N v)) as h3.
    pose proof (Rle_abs (nF (u n v) - nF (u N v))) as h4.
    pose proof (bl_le abs nE nF (u N) v) as h5.
    refine (Rle_rewrite_r (_ : nL (u N) * nE v + 1 * nE v = _) _); [ring_paths | ].
    unfold norm_dist in h1. linarith.
  Qed.

  Definition bl_limit : L := Build_BoundedLinear nE nF bl_lim isboundedlinear_bl_lim.

  (** Axler's 6.47: a Cauchy sequence converges in norm to its pointwise limit. *)
  Theorem bl_limit_is_lim : @is_lim _ _ (open_metric (norm_dist nL)) u eventually bl_limit.
  Proof.
    apply (snd (is_lim_sequence_metric_iff (norm_dist nL) u bl_limit)). intros e he.
    pose proof (Rhalf_pos e he) as h2. pose proof (Rhalf_sum e) as h3.
    pose proof (c _ h2) as h. strip_truncations. destruct h as [N h].
    refine (tr (N; fun n hn => _)).
    refine (Rle_lt_trans _ (e / 2) _ _ (Rhalf_lt_self e he)).
    apply (bl_norm_least nE nF); [exact (Rlt_le_incl _ _ h2) | intro v].
    pose proof (normed_nonneg (abs := abs) (nrm := nE) v) as hv.
    refine (Rle_rewrite_l (normed_minus_sym abs nF (u n v) (bl_lim v)) _).
    refine (dist_le_of_lim (norm_dist nF) (fun m => u m v) _ (u n v) (bl_lim_is_lim v) N _ (fun m hm => _)).
    exact (Rle_trans _ _ _ (bl_diff_le (u n) (u m) v)
             (Rmult_le_compat_r _ _ _ hv (Rlt_le_incl _ _ (h n m hn hm)))).
  Qed.

End Limit.

(** * 3. Completeness *)

Global Instance iscomplete_bl `{Funext} {K : Type} `{IsCommutativeRing K} (abs : K -> R)
  `{!IsAbsValue abs} {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E}
  `{Plus F, Zero F, Neg F, Scalar K F} (nE : E -> R) (nF : F -> R)
  `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF} `{!IsComplete (norm_dist nF)}
  : IsComplete (norm_dist (bl_norm nE nF))
  := fun u c => tr (bl_limit abs nE nF u c; bl_limit_is_lim abs nE nF u c).

(** Axler's 6.47. *)
Global Instance isbanachmodule_bl `{Funext} {K : Type} `{IsCommutativeRing K} (abs : K -> R)
  `{!IsAbsValue abs} {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E}
  `{Plus F, Zero F, Neg F, Scalar K F} (nE : E -> R) (nF : F -> R)
  `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF} `{!IsComplete (norm_dist nF)}
  : IsBanachModule (BoundedLinear K nE nF) abs (bl_norm nE nF).
Proof.
  constructor.
  - exact (isnormedmodule_bl abs nE nF).
  - exact (iscomplete_bl abs nE nF).
Qed.

(** * 4. Examples *)

(** [L(R, R)] is a real Banach space. *)
Example isbanach_bl_R `{Funext} : IsBanach (BoundedLinear R Rabs Rabs) (bl_norm Rabs Rabs) := _.
