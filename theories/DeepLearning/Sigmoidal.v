(** Sigmoidal activations: [σ] tends to [0] at [-∞] and to [1] at
    [+∞]. A steep enough [σ] is within [ε] of the step outside [(-h, h)]
    ([sigmoidal_step]), which is what the density proof of
    [SigmoidalDensity] uses. The logistic function [1 / (1 + e^{-z})]
    lies in [(0, 1)] and is sigmoidal: [1 - logistic y = e^{-y} logistic y
    ≤ e^{-y}], and [e^y ≥ 1 + y].

    Original; for the definitions, the AFP entry
    *Sigmoid_Universal_Approximation* (BSD, document of October 26,
    2026), section 4.4, p. 23 ([sigmoidal], and [sigmoid-is-sigmoidal]
    for its [e^x / (1 + e^x)], which is [logistic]), and p. 25
    ([bounded-function]); arXiv 2512.03635v1, section 4.1, p. 5,
    Listing 4 (sigmoidal), and section 6, p. 7, Listing 9 (bounded).
    The hint cited section 6, p. 7 of the paper for both definitions.
    [sigmoidal_step] is the paper's Lemma 6.1, p. 7, for one shift
    [x_k = 0] and one weight, where the lemma gives every weight past a
    threshold [w̄].

    Contents:
    1. Sigmoidal activations
    2. The logistic function

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations OrderedSquares CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import LimitAtInfinity Exp.

Local Open Scope hierarchy_scope.

(** * 1. Sigmoidal activations *)

Definition IsSigmoidal `{lem : ExcludedMiddle} `{ua : Univalence}
  (sigma : R -> R) : Type := limit_bot sigma 0 * limit_top sigma 1.

Definition IsBoundedFun `{lem : ExcludedMiddle} `{ua : Univalence}
  (sigma : R -> R) : Type := {M : R & forall z, Rabs (sigma z) ≤ M}.

Example isbounded_const `{lem : ExcludedMiddle} `{ua : Univalence}
  (c : R) : IsBoundedFun (fun _ => c)
  := (Rabs c; fun _ => Rle_refl _).

(** A steep enough [σ] is within [ε] of the step outside [(-h, h)]:
    Lemma 6.1 of arXiv 2512.03635v1 for one shift and one weight. *)
Lemma sigmoidal_step `{lem : ExcludedMiddle} `{ua : Univalence}
  (sigma : R -> R) (hs : IsSigmoidal sigma) (eps h : R)
  (he : 0 < eps) (hh : 0 < h)
  : merely {w : R & prod (0 < w) (prod (forall z, h ≤ z -> Rabs (sigma (w * z) - 1) < eps)
      (forall z, z ≤ - h -> Rabs (sigma (w * z)) < eps))}.
Proof.
  destruct hs as [h0 h1].
  pose proof (h1 eps he) as k1. pose proof (h0 eps he) as k0. strip_truncations.
  destruct k1 as [B1 k1], k0 as [B0 k0].
  pose proof (Rle_abs B1). pose proof (Rle_abs B0).
  pose proof (Rabs_pos B1). pose proof (Rabs_pos B0).
  set (w := (Rabs B1 + Rabs B0 + 1) / h).
  assert (hw : w * h = Rabs B1 + Rabs B0 + 1).
  { unfold w. cfield_paths. repeat split; positivity. }
  assert (hw0 : 0 < w) by (unfold w; apply Rdiv_pos; linarith).
  apply tr. refine (w; (hw0, (_, _))).
  - intros z hz.
    assert (w * h ≤ w * z) by (apply Rmult_le_compat_l; linarith).
    exact (k1 (w * z) ltac:(linarith)).
  - intros z hz.
    assert (w * z ≤ w * (- h)) by (apply Rmult_le_compat_l; linarith).
    assert (q : w * (- h) = - (w * h)) by cring_paths.
    pose proof (k0 (- (w * z)) ltac:(linarith)) as k. cbn in k.
    assert (q1 : - - (w * z) = w * z) by cring_paths.
    assert (q2 : sigma (w * z) - 0 = sigma (w * z)) by cring_paths.
    unfold Rdist in k. rewrite q1, q2 in k. exact k.
Qed.

(** * 2. The logistic function *)

Definition logistic `{lem : ExcludedMiddle} `{ua : Univalence} (z : R) : R := / (1 + exp (- z)).

Example logistic_zero `{lem : ExcludedMiddle} `{ua : Univalence} : logistic 0 = / (1 + 1).
Proof. unfold logistic. rewrite <- exp_0. apply (ap (fun t => / (1 + exp t))). cring_paths. Qed.

Lemma logistic_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (z : R) : (1 + exp (- z)) * logistic z = 1.
Proof.
  pose proof (exp_pos (- z)). unfold logistic. cfield_paths.
  apply Rlt_neq. change R1 with (1 : R). linarith.
Qed.

Lemma logistic_pos `{lem : ExcludedMiddle} `{ua : Univalence} (z : R) : 0 < logistic z.
Proof.
  pose proof (exp_pos (- z)). apply (pos_of_mult_pos_l (1 + exp (- z))); [linarith|].
  rewrite logistic_mult. exact Rlt_0_1.
Qed.

Lemma logistic_lt_1 `{lem : ExcludedMiddle} `{ua : Univalence} (z : R) : logistic z < 1.
Proof.
  pose proof (exp_pos (- z)). pose proof (logistic_pos z).
  assert (0 < 1 - logistic z); [|linarith].
  apply (pos_of_mult_pos_l (1 + exp (- z))); [linarith|].
  assert (q : (1 + exp (- z)) * (1 - logistic z) = exp (- z)).
  { transitivity (1 + exp (- z) - (1 + exp (- z)) * logistic z). { cring_paths. }
    rewrite logistic_mult. cring_paths. }
  rewrite q. exact (exp_pos _).
Qed.

Lemma logistic_bounded `{lem : ExcludedMiddle} `{ua : Univalence} : IsBoundedFun logistic.
Proof.
  exists 1. intro z. pose proof (logistic_pos z). pose proof (logistic_lt_1 z).
  apply Rabs_le; linarith.
Qed.

(** [1 / u < ε] once [u] passes [1 / ε]. *)
Lemma lt_of_mult_eq_1 `{lem : ExcludedMiddle} `{ua : Univalence}
  (u l eps : R) (he : 0 < eps) (hu : / eps < u) (e : u * l = 1)
  : l < eps.
Proof.
  assert (hu0 : 0 < u) by (pose proof (Rinv_pos _ he); linarith).
  assert (0 < eps - l); [|linarith].
  apply (pos_of_mult_pos_l u); [exact hu0|].
  assert (q : u * (eps - l) = eps * (u - / eps)).
  { transitivity (u * eps - u * l). { cring_paths. } rewrite e. cfield_paths. repeat split; positivity. }
  rewrite q. apply Rmult_lt_0_compat; linarith.
Qed.

Lemma logistic_sigmoidal `{lem : ExcludedMiddle} `{ua : Univalence} : IsSigmoidal logistic.
Proof.
  split; intros eps he; apply tr; exists (/ eps); intros y hy;
    pose proof (exp_ineq1_le y); pose proof (exp_pos y);
    pose proof (Rinv_pos _ he).
  (* At [-∞]: [logistic (-y) = 1 / (1 + e^y)]. *)
  - pose proof (logistic_pos (- y)).
    assert (q : - - y = y) by cring_paths.
    pose proof (logistic_mult (- y)) as e. rewrite q in e.
    pose proof (lt_of_mult_eq_1 (1 + exp y) _ eps he ltac:(linarith) e).
    unfold Rdist. rewrite Rabs_right; linarith.
  (* At [+∞]: [1 - logistic y = e^{-y} logistic y ≤ e^{-y}]. *)
  - pose proof (logistic_pos y). pose proof (logistic_lt_1 y).
    pose proof (exp_pos (- y)).
    assert (e1 : exp y * exp (- y) = 1) by exact (exp_mult_opp y).
    pose proof (lt_of_mult_eq_1 (exp y) _ eps he ltac:(linarith) e1).
    assert (e2 : 1 - logistic y = exp (- y) * logistic y).
    { transitivity ((1 + exp (- y)) * logistic y - logistic y).
      { rewrite logistic_mult. cring_paths. } cring_paths. }
    assert (exp (- y) * logistic y ≤ exp (- y)).
    { pose proof (Rmult_le_compat_l (exp (- y)) _ _ ltac:(linarith) (Rlt_le_incl _ _ X3)).
      assert (q : exp (- y) * 1 = exp (- y)) by cring_paths. linarith. }
    unfold Rdist. rewrite Rabs_left1; [|linarith].
    assert (q : - (logistic y - 1) = 1 - logistic y) by cring_paths. rewrite q. linarith.
Qed.

Example issigmoidal_logistic `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsSigmoidal logistic := logistic_sigmoidal.
