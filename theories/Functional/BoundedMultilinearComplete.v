(** The bounded [k]-linear maps [L^k(E, F)] are complete when [F] is
    ([iscomplete_bml], [isbanachmodule_bml]), over a commutative ring with
    an absolute value.

    A Cauchy sequence [u] of maps is Cauchy at each [vs], since
    [nF (Q vs) ≤ ‖Q‖ * ‖vs 0‖ ⋯ ‖vs (k-1)‖]. Its pointwise limit is
    multilinear, because limits are unique, and it is data, for the same
    reason, so no choice enters. A bound passes to a limit
    ([ClosedLimit.dist_le_of_lim]), which gives both the boundedness of the
    limit and the convergence in norm. The proof is BoundedLinearComplete's
    for [k = 1], with the product of the norms in place of one norm.

    Original; C.-L. Wang, *Banach Calculus*, lecture notes, National
    Taiwan University (dated 2012-04-26), 1.2, p. 3, for the statement:
    "When G is Banach, all these spaces are also Banach."

    Contents:
    1. The pointwise limit
    2. Completeness
    3. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Group Ring CRingTactic
  Update.
From Quince.Reals Require Import Axioms Derived Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Tensor Require Import Multilinear.
From Quince.Topology Require Import FilterConstructions FilterLimit Metric MetricLimit
  CompleteMetric ClosedLimit LinearFunctional.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear BoundedMultilinear
  BoundedMultilinearSpace BoundedLinearComplete.

Local Open Scope hierarchy_scope.

(** * 1. The pointwise limit *)

Section Limit.

  Context {K : Type} `{IsCommutativeRing K} (abs : K -> R) `{!IsAbsValue abs}.

  Context {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E} `{Plus F, Zero F, Neg F, Scalar K F}
    (nE : E -> R) (nF : F -> R) `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF}
    {k : nat}.

  Local Notation L := (BoundedMultilinear K nE nF k).
  Local Notation nL := (bml_norm nE nF (k := k)).

  Lemma bml_diff_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (Q P : L) (vs : Fin k -> E) : nF (Q vs - P vs) ≤ nL (Q - P) * ml_prod nE vs.
  Proof. exact (bml_le abs nE nF k (Q - P) vs). Qed.

  Lemma bml_pointwise_cauchy `{lem : ExcludedMiddle} `{ua : Univalence}
      (u : nat -> L) (c : IsCauchy (norm_dist nL) u) (vs : Fin k -> E)
    : IsCauchy (norm_dist nF) (fun n => u n vs).
  Proof.
    intros e he.
    pose proof (ml_prod_nonneg nE (normed_nonneg (abs := abs)) vs) as hv.
    assert (p : 0 < e / (ml_prod nE vs + 1))
      by exact (Rdiv_pos _ _ he (ltac:(linarith) : 0 < ml_prod nE vs + 1)).
    pose proof (c _ p) as h. strip_truncations. destruct h as [N h].
    refine (tr (N; fun m n hm hn => _)).
    refine (Rle_lt_trans _ _ _ (bml_diff_le (u m) (u n) vs) _).
    refine (Rlt_rewrite_l _ (mult_lt_of_lt_div (ml_prod nE vs) e _ hv he (h m n hm hn))).
    unfold norm_dist. cring_paths.
  Qed.

  Definition bml_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> L) (c : IsCauchy (norm_dist nL) u)
      (vs : Fin k -> E) : F
    := (lim_complete (norm_dist nF) (fun n => u n vs) (bml_pointwise_cauchy u c vs)).1.

  Definition bml_lim_is_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> L) (c : IsCauchy (norm_dist nL) u)
      (vs : Fin k -> E)
    : @is_lim _ _ (open_metric (norm_dist nF)) (fun n => u n vs) eventually (bml_lim u c vs)
    := (lim_complete (norm_dist nF) (fun n => u n vs) (bml_pointwise_cauchy u c vs)).2.

  Definition bml_lim_eps `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> L) (c : IsCauchy (norm_dist nL) u)
      (vs : Fin k -> E) (e : R) (he : 0 < e)
    : merely {N : nat & forall n, (N <= n)%nat -> nF (bml_lim u c vs - u n vs) < e}
    := fst (is_lim_sequence_metric_iff (norm_dist nF) _ _) (bml_lim_is_lim u c vs) e he.

  Lemma bml_lim_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> L) (c : IsCauchy (norm_dist nL) u)
      (vs : Fin k -> E) (i : Fin k) (x y : E)
    : bml_lim u c (update vs i (x + y))
      = bml_lim u c (update vs i x) + bml_lim u c (update vs i y).
  Proof.
    apply (lim_unique (norm_dist nF) (fun n => u n (update vs i (x + y))) _ _
             (bml_lim_is_lim u c _)).
    apply (snd (is_lim_sequence_metric_iff (norm_dist nF) _ _)). intros e he.
    pose proof (bml_lim_eps u c (update vs i x) _ (Rhalf_pos e he)) as a.
    pose proof (bml_lim_eps u c (update vs i y) _ (Rhalf_pos e he)) as b.
    strip_truncations. destruct a as [N a], b as [M b].
    refine (tr (nat_max N M; fun n hn => _)).
    unfold norm_dist.
    rewrite (multilinear_plus (f := u n) vs i x y
               : u n (update vs i (x + y)) = u n (update vs i x) + u n (update vs i y)).
    rewrite (abgroup_minus_interchange (op := plus)).
    refine (Rle_lt_trans _ _ _ (normed_triangle (abs := abs) _ _)
              (Rlt_rewrite_r (Rhalf_sum e) (Rplus_lt_compat _ _ _ _ (a n _) (b n _)))).
    - exact (leq_trans (leq_nat_max_l N M) hn).
    - exact (leq_trans (leq_nat_max_r N M) hn).
  Qed.

  Lemma bml_lim_scalar `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> L) (c : IsCauchy (norm_dist nL) u)
      (vs : Fin k -> E) (i : Fin k) (r : K) (x : E)
    : bml_lim u c (update vs i (scalar r x)) = scalar r (bml_lim u c (update vs i x)).
  Proof.
    apply (lim_unique (norm_dist nF) (fun n => u n (update vs i (scalar r x))) _ _
             (bml_lim_is_lim u c _)).
    apply (snd (is_lim_sequence_metric_iff (norm_dist nF) _ _)). intros e he.
    pose proof (absval_nonneg (abs := abs) r) as hk.
    assert (p : 0 < e / (abs r + 1)) by exact (Rdiv_pos _ _ he (ltac:(linarith) : 0 < abs r + 1)).
    pose proof (bml_lim_eps u c (update vs i x) _ p) as a. strip_truncations. destruct a as [N a].
    refine (tr (N; fun n hn => _)).
    assert (e0 : norm_dist nF (scalar r (bml_lim u c (update vs i x)))
                   (u n (update vs i (scalar r x)))
                 = abs r * nF (bml_lim u c (update vs i x) - u n (update vs i x))).
    { unfold norm_dist.
      rewrite (multilinear_scalar (f := u n) vs i r x
                 : u n (update vs i (scalar r x)) = scalar r (u n (update vs i x))).
      rewrite <- (scalar_neg_r r), <- (scalar_plus_r r).
      exact (normed_scalar (abs := abs) _ _). }
    rewrite e0. exact (mult_lt_of_lt_div (abs r) e _ hk he (a n hn)).
  Qed.

  (** Past the Cauchy index for [1], [nF (u n vs)] is at most
      [(nL (u N) + 1) * ‖vs 0‖ ⋯ ‖vs (k-1)‖], and the bound passes to the
      limit. *)
  Global Instance isboundedmultilinear_bml_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> L) (c : IsCauchy (norm_dist nL) u)
      : IsBoundedMultilinear (K := K) nE nF (bml_lim u c).
  Proof.
    refine (Build_IsBoundedMultilinear _ _ _ _ _ _ _ _ _ _ _
              (Build_IsMultilinear _ _ _ _ _ _ _ _ _ (bml_lim_plus u c) (bml_lim_scalar u c)) _).
    pose proof (c 1 Rlt_0_1) as h. strip_truncations. destruct h as [N h].
    pose proof (bml_norm_nonneg nE nF k (u N)) as h0.
    assert (h6 : 0 ≤ nL (u N) + 1) by linarith.
    refine (tr (nL (u N) + 1; (h6, fun vs => _))).
    pose proof (ml_prod_nonneg nE (normed_nonneg (abs := abs)) vs) as hv.
    refine (Rle_rewrite_l (norm_dist_zero abs nF _)
              (dist_le_of_lim (norm_dist nF) (fun n => u n vs) _ 0 (bml_lim_is_lim u c vs) N _
                 (fun n hn => _))).
    refine (Rle_rewrite_l (norm_dist_zero abs nF _)^ _).
    pose proof (Rmult_le_compat_r _ _ _ hv (Rlt_le_incl _ _ (h n N hn (leq_refl N)))) as h1.
    pose proof (bml_diff_le (u n) (u N) vs) as h2.
    pose proof (normed_triangle_inv abs nF (u n vs) (u N vs)) as h3.
    pose proof (Rle_abs (nF (u n vs) - nF (u N vs))) as h4.
    pose proof (bml_le abs nE nF k (u N) vs) as h5.
    refine (Rle_rewrite_r
              (_ : nL (u N) * ml_prod nE vs + 1 * ml_prod nE vs = _) _); [cring_paths | ].
    unfold norm_dist in h1. linarith.
  Qed.

  Definition bml_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> L) (c : IsCauchy (norm_dist nL) u)
      : L := Build_BoundedMultilinear nE nF k (bml_lim u c) (isboundedmultilinear_bml_lim u c).

  (** A Cauchy sequence converges in norm to its pointwise limit. *)
  Theorem bml_limit_is_lim `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsComplete0 : !IsComplete (norm_dist nF)} (u : nat -> L) (c : IsCauchy (norm_dist nL) u)
      : @is_lim _ _ (open_metric (norm_dist nL)) u eventually (bml_limit u c).
  Proof.
    apply (snd (is_lim_sequence_metric_iff (norm_dist nL) u (bml_limit u c))). intros e he.
    pose proof (Rhalf_pos e he) as h2. pose proof (Rhalf_sum e) as h3.
    pose proof (c _ h2) as h. strip_truncations. destruct h as [N h].
    refine (tr (N; fun n hn => _)).
    refine (Rle_lt_trans _ (e / 2) _ _ (Rhalf_lt_self e he)).
    apply (bml_norm_least nE nF k); [exact (Rlt_le_incl _ _ h2) | intro vs].
    pose proof (ml_prod_nonneg nE (normed_nonneg (abs := abs)) vs) as hv.
    refine (Rle_rewrite_l (normed_minus_sym abs nF (u n vs) (bml_lim u c vs)) _).
    refine (dist_le_of_lim (norm_dist nF) (fun m => u m vs) _ (u n vs) (bml_lim_is_lim u c vs)
              N _ (fun m hm => _)).
    exact (Rle_trans _ _ _ (bml_diff_le (u n) (u m) vs)
             (Rmult_le_compat_r _ _ _ hv (Rlt_le_incl _ _ (h n m hn hm)))).
  Qed.

End Limit.

(** * 2. Completeness *)

Global Instance iscomplete_bml `{lem : ExcludedMiddle} `{ua : Univalence}
    {K : Type} `{IsCommutativeRing K} (abs : K -> R)
  `{!IsAbsValue abs} {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E}
  `{Plus F, Zero F, Neg F, Scalar K F} (nE : E -> R) (nF : F -> R)
  `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF} `{!IsComplete (norm_dist nF)}
  (k : nat)
  : IsComplete (norm_dist (bml_norm nE nF (k := k)))
  := fun u c => tr (bml_limit abs nE nF u c; bml_limit_is_lim abs nE nF u c).

(** Wang's 1.2: [L^k(E, F)] is a Banach space when [F] is. *)
Global Instance isbanachmodule_bml `{lem : ExcludedMiddle} `{ua : Univalence}
    {K : Type} `{IsCommutativeRing K} (abs : K -> R)
  `{!IsAbsValue abs} {E F : Type} `{Plus E, Zero E, Neg E, Scalar K E}
  `{Plus F, Zero F, Neg F, Scalar K F} (nE : E -> R) (nF : F -> R)
  `{!IsNormedModule E abs nE} `{!IsNormedModule F abs nF} `{!IsComplete (norm_dist nF)}
  (k : nat)
  : IsBanachModule (BoundedMultilinear K nE nF k) abs (bml_norm nE nF).
Proof.
  constructor.
  - exact (isnormedmodule_bml abs nE nF k).
  - exact (iscomplete_bml abs nE nF k).
Qed.

(** * 3. Examples *)

(** The real bilinear maps on [R] form a real Banach space. *)
Example isbanach_bml_R `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsBanach (BoundedMultilinear R Rabs Rabs 2) (bml_norm Rabs Rabs) := _.
