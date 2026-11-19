(** Logistic regression on separable data: the loss and the risk. The
    logistic loss [ℓ(u) = ln (1 + e⁻ᵘ)] is positive, decreasing, has
    derivative [-σ(-u)] and the exponential tail [ℓ(u) ≤ e⁻ᵘ]. The
    empirical risk [L(w) = Σᵢ ℓ(⟨xᵢ, w⟩)], the labels folded into the
    points, has gradient [∇L(w) = -Σᵢ σ(-⟨xᵢ, w⟩) xᵢ]
    ([emp_loss_gradient]). On linearly separable data (Assumption 1,
    [IsSeparable]) with at least one point, a separator [w*] has
    [⟨w*, ∇L(w)⟩ < 0] at every [w] ([emp_grad_descent_dir]), so the
    gradient never vanishes.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: eq. (1) and Assumptions 1 and 2, p. 2,
    for the risk, separability and the loss's properties, and the
    logistic loss as their example (p. 3).

    Contents:
    1. The logistic loss
    2. The empirical risk and its gradient
    3. Separable data

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Positivity.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp Ln Derivatives ChainRule ExpDerivative LnDerivative
  Gradient GradientProduct.
From Quince.DeepLearning Require Import Sigmoidal.

Local Open Scope hierarchy_scope.

(** * 1. The logistic loss *)

(** [ℓ(u) = ln (1 + e⁻ᵘ)], the loss of a point at margin [u]. *)
Definition logistic_loss `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : R) : R := ln (1 + exp (- u)).

Example logistic_loss_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : logistic_loss 0 = ln (1 + exp (- 0)) := idpath.

Lemma logistic_loss_pos `{lem : ExcludedMiddle} `{ua : Univalence} (u : R) : 0 < logistic_loss u.
Proof.
  unfold logistic_loss. rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1|].
  pose proof (exp_pos (- u)). linarith.
Qed.

(** Decreasing, as Assumption 2 asks. *)
Lemma logistic_loss_decreasing `{lem : ExcludedMiddle} `{ua : Univalence}
    (u v : R) (huv : u < v) : logistic_loss v < logistic_loss u.
Proof.
  unfold logistic_loss. pose proof (exp_pos (- v)).
  pose proof (exp_increasing (- v) (- u) ltac:(linarith)).
  apply ln_increasing; linarith.
Qed.

(** The exponential tail, from [ln x ≤ x - 1]. *)
Lemma logistic_loss_tail `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : R) : logistic_loss u ≤ exp (- u).
Proof.
  unfold logistic_loss. pose proof (exp_pos (- u)).
  pose proof (ln_le_sub1 (1 + exp (- u)) ltac:(linarith)). linarith.
Qed.

(** [ℓ'(u) = -σ(-u)], [σ] the logistic function. *)
Lemma logistic_loss_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (u : R) : derivable_pt_lim logistic_loss u (- logistic (- u)).
Proof.
  pose proof (exp_pos (- u)) as he. pose proof (exp_pos u) as he'.
  assert (hid : derivable_pt_lim (fun y => - y) u (- 1)).
  { apply derivable_pt_lim_opp.
    refine (derivable_pt_lim_ext (fun t => 0 + t * 1) _ u _ (fun y => _) _); [cring_paths|].
    pose proof (derivable_pt_lim_affine_id 0 1 u) as h.
    assert (e : 1 * 1 = (1 : R)) by cring_paths. rewrite e in h. exact h. }
  pose proof (derivable_pt_lim_plus _ _ u _ _ (derivable_pt_lim_const 1 u)
                (derivable_pt_lim_exp_comp _ u _ hid)) as hd.
  cbv beta in hd.
  assert (hpos : 0 < 1 + exp (- u)) by linarith.
  pose proof (derivable_pt_lim_ln_comp (fun y => 1 + exp (- y)) u _ hpos hd) as h.
  cbv beta in h.
  assert (e : / (1 + exp (- u)) * (0 + exp (- u) * - 1) = - logistic (- u)).
  { unfold logistic. rewrite Ropp_involutive, exp_Ropp. set (a := exp u) in *.
    assert (ha1 : 0 < 1 + a) by linarith.
    cfield_paths. repeat split; positivity. }
  rewrite e in h. exact h.
Qed.

(** * 2. The empirical risk and its gradient *)

Section Risk.

  (** The points [X i] carry their labels: [X i = yᵢ xᵢ]. *)
  Definition emp_loss `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d)
      (w : fvec (R := R) d) : R := sum_fin N (fun i => logistic_loss (dot (X i) w)).

  Example emp_loss_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d)
    : emp_loss X w = sum_fin N (fun i => ln (1 + exp (- dot (X i) w)))
    := idpath.

  (** [∇L(w) = Σᵢ ℓ'(⟨xᵢ, w⟩) xᵢ = -Σᵢ σ(-⟨xᵢ, w⟩) xᵢ]. *)
  Definition emp_grad `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d) : fvec (R := R) d
    := fun j => sum_fin N (fun i => - logistic (- dot (X i) w) * X i j).

  Example emp_grad_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d) (j : Fin d)
    : emp_grad X w j = sum_fin N (fun i => - / (1 + exp (- - dot (X i) w)) * X i j)
    := idpath.

  Theorem emp_loss_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
      (w : fvec (R := R) d) : HasGradientAt (emp_loss X) w (emp_grad X w).
  Proof.
    exact (grad_sum_fin N (fun i y => logistic_loss (dot (X i) y)) w
             (fun i => scalar (- logistic (- dot (X i) w)) (X i))
             (fun i => grad_compose logistic_loss (dot (X i)) w (X i) _ (grad_dot (X i) w)
                         (logistic_loss_deriv _))).
  Qed.

  Lemma emp_loss_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d) : 0 ≤ (emp_loss X) w.
  Proof. apply sum_fin_nonneg. intro i. exact (Rlt_le_incl _ _ (logistic_loss_pos _)). Qed.

  (** Each point's loss is at most the risk, so a small risk forces
      every margin up. *)
  Lemma emp_loss_term_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d) (i : Fin N)
    : logistic_loss (dot (X i) w) ≤ (emp_loss X) w.
  Proof. exact (sum_fin_term_le N _ (fun k => Rlt_le_incl _ _ (logistic_loss_pos _)) i). Qed.

  Lemma emp_loss_tail `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d)
    : emp_loss X w ≤ sum_fin N (fun i => exp (- dot (X i) w)).
  Proof. apply sum_fin_le. intro i. apply logistic_loss_tail. Qed.

  (** * 3. Separable data *)

  (** Assumption 1: some [w*] has every margin positive. *)
  Definition IsSeparable
      {d N : nat} (X : Fin N -> fvec (R := R) d)
      : Type := {ws : fvec (R := R) d & forall i, 0 < dot (X i) ws}.

  Example isseparable_at
      {d N : nat} (X : Fin N -> fvec (R := R) d)
      : IsSeparable X = {ws : fvec (R := R) d & forall i, 0 < dot (X i) ws}
    := idpath.

  Lemma dot_emp_grad `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (v w : fvec (R := R) d)
    : dot v (emp_grad X w) = - sum_fin N (fun i => logistic (- dot (X i) w) * dot v (X i)).
  Proof.
    unfold emp_grad.
    rewrite (sum_fin_hom_pointwise (dot v) (dot_zero_r v) (fun f g => dot_plus_r v f g) N
               (fun i j => - logistic (- dot (X i) w) * X i j)).
    rewrite <- sum_fin_neg. apply sum_fin_ext. intro i.
    change (fun j => - logistic (- dot (X i) w) * X i j)
      with (scalar (- logistic (- dot (X i) w)) (X i)).
    rewrite dot_scalar_r. cring_paths.
  Qed.

  (** On separable data with at least one point, [w*] makes an acute
      angle with [-∇L(w)] at every [w]: the gradient never vanishes, so
      the risk has no minimiser. *)
  Theorem emp_grad_descent_dir `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d)
      (sep : IsSeparable X) (i0 : Fin N) (w : fvec (R := R) d)
    : dot sep.1 (emp_grad X w) < 0.
  Proof.
    destruct sep as [ws hws]. cbn [proj1]. rewrite (dot_emp_grad X).
    assert (hpos : forall i, 0 < logistic (- dot (X i) w) * dot ws (X i)).
    { intro i. apply Rmult_lt_0_compat; [apply logistic_pos | rewrite dot_comm; exact (hws i)]. }
    pose proof (sum_fin_term_le N _ (fun i => Rlt_le_incl _ _ (hpos i)) i0).
    pose proof (hpos i0). linarith.
  Qed.

End Risk.
