(** The risk of a general loss, its smoothness, and Assumption 2's
    slope bound. A loss [ℓ] with derivative [ℓ'] gives the empirical risk
    [L(w) = Σᵢ ℓ(⟨xᵢ, w⟩)], the labels folded into the points, with
    gradient [∇L(w) = Σᵢ ℓ'(⟨xᵢ, w⟩) xᵢ] ([loss_risk_gradient]); the
    logistic risk of [LogisticSeparable] is the case [ℓ = ln (1 + e⁻ᵘ)]
    by conversion. With [ℓ' < 0] and one point a separator is a descent
    direction ([loss_grad_descent_dir]); when [ℓ'] is [β]-Lipschitz the
    risk is [β Σᵢ ‖xᵢ‖²]-smooth ([loss_risk_smooth]).

    Assumption 2 asks [lim sup ℓ' < 0] at [-∞]. With [ℓ' < 0] and [ℓ']
    continuous this bounds [-ℓ'] below by a positive constant on every
    half-line [(-∞, M]] ([slope_below]): below some [u₀] by the
    [lim sup], on [[u₀, M]] by the minimum of [-ℓ']
    ([ExtremeValue.continuity_ab_min]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: eq. (1) and Assumption 2, p. 2
    (rendered), and eq. (2) and the gradient in Lemma 1's proof, p. 3
    (rendered).

    Contents:
    1. The risk of a loss and its gradient
    2. Smoothness
    3. Assumption 2's slope bound

    Layer: DeepLearning.
    Dependencies: DeepLearning Sigmoidal, LogisticSeparable,
    LogisticSmooth; Optimization Smooth; Analysis Derivatives,
    Continuity, FunctionLimits, ExtremeValue, Gradient, GradientProduct;
    LinearAlgebra DotProduct, EuclideanNorm; Combinatorics ListSum,
    FiniteSumRing; Algebra Module, FreeModule; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, AbsTriangle, Dist; Numbers Linarith;
    Hierarchy FinSets, Operations, Notations, Orders; HoTT Basics, Types,
    ExcludedMiddle, Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Derivatives Continuity FunctionLimits ExtremeValue
  Gradient GradientProduct.
From Quince.Optimization Require Import Smooth.
From Quince.DeepLearning Require Import Sigmoidal LogisticSeparable LogisticSmooth.

Local Open Scope hierarchy_scope.

(** * 1. The risk of a loss and its gradient *)

Section Risk.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  (** [L(w) = Σᵢ ℓ(⟨xᵢ, w⟩)], the labels folded into the points. *)
  Definition loss_risk (l : R -> R) (w : fvec (R := R) d) : R
    := sum_fin N (fun i => l (dot (X i) w)).

  Example loss_risk_logistic : loss_risk logistic_loss = emp_loss X := idpath.

  (** [∇L(w) = Σᵢ ℓ'(⟨xᵢ, w⟩) xᵢ]. *)
  Definition loss_grad (dl : R -> R) (w : fvec (R := R) d) : fvec (R := R) d
    := fun j => sum_fin N (fun i => dl (dot (X i) w) * X i j).

  Example loss_grad_logistic : loss_grad (fun u => - logistic (- u)) = emp_grad X := idpath.

  Theorem loss_risk_gradient (l dl : R -> R) (hd : forall u, derivable_pt_lim l u (dl u))
    (w : fvec (R := R) d) : HasGradientAt (loss_risk l) w (loss_grad dl w).
  Proof.
    exact (grad_sum_fin N (fun i y => l (dot (X i) y)) w
             (fun i => scalar (dl (dot (X i) w)) (X i))
             (fun i => grad_compose l (dot (X i)) w (X i) _ (grad_dot (X i) w) (hd _))).
  Qed.

  (** [⟨v, ∇L(w)⟩ = Σᵢ ℓ'(⟨xᵢ, w⟩) ⟨v, xᵢ⟩]. *)
  Lemma dot_loss_grad (dl : R -> R) (v w : fvec (R := R) d)
    : dot v (loss_grad dl w) = sum_fin N (fun i => dl (dot (X i) w) * dot v (X i)).
  Proof.
    unfold loss_grad.
    rewrite (sum_fin_hom_pointwise (dot v) (dot_zero_r v) (fun f g => dot_plus_r v f g) N
               (fun i j => dl (dot (X i) w) * X i j)).
    apply sum_fin_ext. intro i.
    change (fun j => dl (dot (X i) w) * X i j) with (scalar (dl (dot (X i) w)) (X i)).
    apply dot_scalar_r.
  Qed.

  (** With [ℓ' < 0] and at least one point, a separator makes an acute
      angle with [-∇L(w)] at every [w]. *)
  Theorem loss_grad_descent_dir (dl : R -> R) (hneg : forall u, dl u < 0)
    (sep : IsSeparable X) (i0 : Fin N) (w : fvec (R := R) d)
    : dot sep.1 (loss_grad dl w) < 0.
  Proof.
    destruct sep as [ws hws]. cbn [proj1]. rewrite dot_loss_grad.
    assert (hpos : forall i, 0 < - dl (dot (X i) w) * dot ws (X i)).
    { intro i. apply Rmult_lt_0_compat.
      - pose proof (hneg (dot (X i) w)). linarith.
      - rewrite dot_comm. exact (hws i). }
    pose proof (sum_fin_term_le N _ (fun i => Rlt_le_incl _ _ (hpos i)) i0) as k.
    assert (e : sum_fin N (fun i => dl (dot (X i) w) * dot ws (X i))
                = - sum_fin N (fun i => - dl (dot (X i) w) * dot ws (X i))).
    { rewrite <- sum_fin_neg. apply sum_fin_ext. intro i. ring_paths. }
    pose proof (hpos i0). rewrite e. linarith.
  Qed.

  (** * 2. Smoothness *)

  Lemma loss_grad_sub (dl : R -> R) (w v : fvec (R := R) d)
    : loss_grad dl w - loss_grad dl v
      = fun j => sum_fin N (fun i => (dl (dot (X i) w) - dl (dot (X i) v)) * X i j).
  Proof.
    apply path_forall. intro j.
    change (loss_grad dl w j - loss_grad dl v j
            = sum_fin N (fun i => (dl (dot (X i) w) - dl (dot (X i) v)) * X i j)).
    unfold loss_grad. rewrite sum_fin_minus. apply sum_fin_ext. intro i. ring_paths.
  Qed.

  Context `{ExcludedMiddle}.

  (** If [ℓ'] is [β]-Lipschitz, [‖∇L(w) - ∇L(v)‖ ≤ β Σᵢ ‖xᵢ‖² ‖w - v‖]. *)
  Theorem loss_grad_lipschitz (dl : R -> R) (beta : R) (hb : 0 ≤ beta)
    (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v))
    : IsLipschitzVec (beta * data_sq X) (loss_grad dl).
  Proof.
    intros w v. rewrite loss_grad_sub.
    refine (Rle_trans _ _ _ (sum_scalar_sq_le _ X) _). fold (data_sq X).
    set (D := dot (w - v) (w - v)).
    assert (hc : forall i, (dl (dot (X i) w) - dl (dot (X i) v))
                           * (dl (dot (X i) w) - dl (dot (X i) v))
                           ≤ beta * beta * D * dot (X i) (X i)).
    { intro i. set (a := dot (X i) w). set (b := dot (X i) v).
      pose proof (hlip a b) as h.
      pose proof (Rabs_mult_le _ _ _ _ h h) as k.
      assert (e : beta * Rabs (a - b) * (beta * Rabs (a - b))
                  = beta * beta * Rabs ((a - b) * (a - b))).
      { rewrite Rabs_mult. ring_paths. }
      rewrite e, (Rabs_pos_eq ((a - b) * (a - b)) (Rle_0_sqr _)) in k.
      refine (Rle_trans _ _ _ (Rle_trans _ _ _ (Rle_abs _) k) _).
      assert (e2 : a - b = dot (X i) (w - v)).
      { unfold a, b. rewrite dot_plus_r, dot_neg_r. ring_paths. }
      rewrite e2. pose proof (cauchy_schwarz (X i) (w - v)) as cs.
      pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr beta) cs) as k'.
      assert (e3 : beta * beta * (dot (X i) (X i) * D) = beta * beta * D * dot (X i) (X i))
        by ring_paths.
      rewrite e3 in k'. exact k'. }
    pose proof (sum_fin_le N _ _ hc) as hs. rewrite <- sum_fin_mult_l in hs.
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (data_sq_nonneg X) hs) _).
    change (sum_fin N (fun k : Fin N => dot (X k) (X k))) with (data_sq X).
    assert (e : beta * beta * D * data_sq X * data_sq X
                = beta * data_sq X * (beta * data_sq X) * D) by ring_paths.
    rewrite e. apply Rle_refl.
  Qed.

  (** Assumption 2: the risk is [β Σᵢ ‖xᵢ‖²]-smooth, and so is
      [L]-smooth for any larger [L]. *)
  Theorem loss_risk_smooth (l dl : R -> R) (beta : R) (hb : 0 ≤ beta)
    (hd : forall u, derivable_pt_lim l u (dl u))
    (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v))
    (L : R) (hL : beta * data_sq X ≤ L)
    : IsSmoothVec L (loss_risk l) (loss_grad dl).
  Proof.
    refine (issmoothvec_mono _ L _ _ _ hL _).
    - exact (Rmult_le_pos _ _ hb (data_sq_nonneg X)).
    - exact (loss_risk_gradient l dl hd, loss_grad_lipschitz dl beta hb hlip).
  Qed.

End Risk.

(** * 3. Assumption 2's slope bound *)

(** A Lipschitz function is continuous. *)
Lemma continuity_pt_of_lipschitz (f : R -> R) (beta : R)
  (hlip : forall u v, Rabs (f u - f v) ≤ beta * Rabs (u - v)) (x0 : R)
  : continuity_pt f x0.
Proof.
  intros eps he. apply tr.
  pose proof (Rabs_pos beta) as hb.
  assert (h1 : 0 < 1 + Rabs beta) by (pose proof Rlt_0_1; linarith).
  exists (eps / (1 + Rabs beta)). split; [exact (Rdiv_pos _ _ he h1)|].
  intros x _ hx. unfold Rdist in *.
  refine (Rle_lt_trans _ _ _ (hlip x x0) _).
  pose proof (Rabs_pos (x - x0)) as hp.
  assert (k : beta * Rabs (x - x0) ≤ (1 + Rabs beta) * Rabs (x - x0)).
  { apply Rmult_le_compat_r; [exact hp|]. pose proof (Rle_abs beta). linarith. }
  refine (Rle_lt_trans _ _ _ k _).
  pose proof (Rmult_lt_compat_l _ _ _ h1 hx) as k2.
  assert (e : (1 + Rabs beta) * (eps / (1 + Rabs beta)) = eps)
    by (field_paths; exact (Rlt_Req_neq' _ h1)).
  rewrite e in k2. exact k2.
Qed.

Section Slope.

  Context `{ExcludedMiddle} (dl : R -> R) (beta : R)
    (hneg : forall u, dl u < 0)
    (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v))
    (hsup : merely {u0 : R & {d0 : R & ((0 < d0) * (forall u, u ≤ u0 -> d0 ≤ - dl u))%type}}).

  (** [-ℓ'] has a positive lower bound on every half-line [(-∞, M]]:
      below [u₀] by [lim sup ℓ' < 0], on [[u₀, M]] by its minimum. *)
  Theorem slope_below (M : R)
    : merely {delta : R & ((0 < delta) * (forall u, u ≤ M -> delta ≤ - dl u))%type}.
  Proof.
    strip_truncations. destruct hsup as [u0 [d0 [hd0 hu0]]].
    destruct (Rle_lt_dec M u0) as [k | k].
    - apply tr. exists d0. split; [exact hd0|].
      intros u hu. exact (hu0 u (Rle_trans _ _ _ hu k)).
    - assert (hc : continuous_on (fun u => - dl u) u0 M).
      { intros x _ _. apply continuity_pt_opp.
        exact (continuity_pt_of_lipschitz dl beta hlip x). }
      pose proof (continuity_ab_min (fun u => - dl u) u0 M (Rlt_le_incl _ _ k) hc) as hm.
      strip_truncations. destruct hm as [x [[hx1 hx2] hx]]. cbv beta in hx.
      assert (hpx : 0 < - dl x) by (pose proof (hneg x); linarith).
      apply tr. destruct (Rle_lt_dec d0 (- dl x)) as [k2 | k2].
      + exists d0. split; [exact hd0|]. intros u hu.
        destruct (Rle_lt_dec u u0) as [k3 | k3]; [exact (hu0 u k3)|].
        exact (Rle_trans _ _ _ k2 (hx u (Rlt_le_incl _ _ k3) hu)).
      + exists (- dl x). split; [exact hpx|]. intros u hu.
        destruct (Rle_lt_dec u u0) as [k3 | k3].
        * exact (Rle_trans _ _ _ (Rlt_le_incl _ _ k2) (hu0 u k3)).
        * exact (hx u (Rlt_le_incl _ _ k3) hu).
  Qed.

End Slope.
