(** The logistic risk is smooth. The logistic function has derivative
    [σ' = σ (1 - σ)], at most [1/4] since [1/4 - σ (1 - σ) =
    (σ - 1/2)²], so [σ] is [1/4]-Lipschitz ([logistic_lipschitz], by
    the mean value inequality). The difference of two gradients of the
    risk is [Σᵢ cᵢ xᵢ] with [cᵢ = σ(-⟨xᵢ, v⟩) - σ(-⟨xᵢ, w⟩)], and a
    Cauchy-Schwarz over the points, coordinate by coordinate,
    [‖Σᵢ cᵢ xᵢ‖² ≤ (Σᵢ cᵢ²)(Σᵢ ‖xᵢ‖²)] ([sum_scalar_sq_le]), with
    [cᵢ² ≤ ‖xᵢ‖² ‖w - v‖² / 16], makes the gradient
    [Σᵢ ‖xᵢ‖² / 4]-Lipschitz ([emp_loss_smooth], and
    [emp_loss_smooth_le] for any larger constant). The logistic loss
    is thus [β]-smooth in the sense of Assumption 2 with [β = 1/4], its
    derivative being [-σ(-u)], and the risk is [β Σᵢ ‖xᵢ‖²]-smooth.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Assumption 2, p. 2 (a [β]-smooth loss,
    its derivative [β]-Lipschitz). The paper (p. 3) has the risk
    [β σ²_max(X)]-smooth, of which [β Σᵢ ‖xᵢ‖²] is an upper bound; the
    Lipschitz bound and the smooth risk are under [ExcludedMiddle].

    Contents:
    1. The derivative of the logistic function
    2. Cauchy-Schwarz over a weighted sum of vectors
    3. The risk is smooth

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Exp Derivatives ChainRule ExpDerivative Reciprocal
  DerivativeBound.
From Quince.Optimization Require Import Smooth.
From Quince.DeepLearning Require Import Sigmoidal LogisticSeparable.

Local Open Scope hierarchy_scope.

(** * 1. The derivative of the logistic function *)

(** [σ' = σ (1 - σ)], from [σ = 1 / (1 + e⁻ᶻ)]. *)
Lemma logistic_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
    (z : R) : derivable_pt_lim logistic z (logistic z * (1 - logistic z)).
Proof.
  pose proof (exp_pos (- z)) as he.
  assert (hid : derivable_pt_lim (fun y => - y) z (- 1)).
  { apply derivable_pt_lim_opp.
    refine (derivable_pt_lim_ext (fun t => 0 + t * 1) _ z _ (fun y => _) _); [cring_paths|].
    pose proof (derivable_pt_lim_affine_id 0 1 z) as h.
    assert (e : 1 * 1 = (1 : R)) by cring_paths. rewrite e in h. exact h. }
  pose proof (derivable_pt_lim_plus _ _ z _ _ (derivable_pt_lim_const 1 z)
                (derivable_pt_lim_exp_comp _ z _ hid)) as hd.
  cbv beta in hd.
  assert (hpos : 0 < 1 + exp (- z)) by linarith.
  pose proof (derivable_pt_lim_inv (fun y => 1 + exp (- y)) z _ (Rlt_neq _ hpos) hd) as h.
  cbv beta in h.
  assert (e : - (0 + exp (- z) * - 1) / ((1 + exp (- z)) * (1 + exp (- z)))
              = logistic z * (1 - logistic z)).
  { unfold logistic. cfield_paths. repeat split; positivity. }
  rewrite e in h. exact h.
Qed.

(** [0 < σ (1 - σ) ≤ 1/4], since [1/4 - σ (1 - σ) = (σ - 1/2)²]. *)
Lemma logistic_deriv_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    (z : R) : Rabs (logistic z * (1 - logistic z)) ≤ / 4.
Proof.
  pose proof (logistic_pos z). pose proof (logistic_lt_1 z).
  rewrite Rabs_pos_eq by (apply Rmult_le_pos; linarith).
  assert (e : / 4 - logistic z * (1 - logistic z) = (logistic z - / 2) * (logistic z - / 2)).
  { cfield_paths.
    repeat split; positivity. }
  pose proof (Rle_0_sqr (logistic z - / 2)). linarith.
Qed.

Section Lipschitz.


  Theorem logistic_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) : Rabs (logistic a - logistic b) ≤ / 4 * Rabs (a - b).
  Proof. exact (abs_increment_le logistic _ (/ 4) logistic_deriv logistic_deriv_bound b a). Qed.

  (** The same on squares, with no absolute value. *)
  Corollary logistic_lipschitz_sq `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R)
    : (logistic a - logistic b) * (logistic a - logistic b) ≤ / 4 * / 4 * ((a - b) * (a - b)).
  Proof.
    pose proof (logistic_lipschitz a b) as h.
    pose proof (Rabs_mult_le _ _ _ _ h h) as k.
    assert (e : / 4 * Rabs (a - b) * (/ 4 * Rabs (a - b)) = / 4 * / 4 * Rabs ((a - b) * (a - b))).
    { rewrite Rabs_mult. cring_paths. }
    rewrite e, (Rabs_pos_eq ((a - b) * (a - b)) (Rle_0_sqr _)) in k.
    exact (Rle_trans _ _ _ (Rle_abs _) k).
  Qed.

End Lipschitz.

(** * 2. Cauchy-Schwarz over a weighted sum of vectors *)

(** [‖Σᵢ cᵢ xᵢ‖² ≤ (Σᵢ cᵢ²)(Σᵢ ‖xᵢ‖²)]: coordinate [j] of the sum is
    [⟨c, (xᵢ j)ᵢ⟩], so Cauchy-Schwarz in [R]ᴺ bounds its square, and
    the bounds sum over [j] to [Σᵢ ‖xᵢ‖²] after exchanging the sums. *)
Lemma sum_scalar_sq_le `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {d N : nat} (c : Fin N -> R) (X : Fin N -> fvec (R := R) d)
  : dot (fun j => sum_fin N (fun i => c i * X i j)) (fun j => sum_fin N (fun i => c i * X i j))
    ≤ sum_fin N (fun i => c i * c i) * sum_fin N (fun i => dot (X i) (X i)).
Proof.
  change (sum_fin d (fun j => dot c (fun i => X i j) * dot c (fun i => X i j))
          ≤ dot c c * sum_fin N (fun i => sum_fin d (fun j => X i j * X i j))).
  rewrite (sum_fin_swap N d (fun i j => X i j * X i j)), sum_fin_mult_l.
  apply sum_fin_le. intro j. exact (cauchy_schwarz c (fun i => X i j)).
Qed.

(** * 3. The risk is smooth *)

Section Smoothness.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  (** [Σᵢ ‖xᵢ‖²], four times the smoothness constant. *)
  Definition data_sq : R := sum_fin N (fun i => dot (X i) (X i)).

  Example data_sq_at : data_sq = sum_fin N (fun i => sum_fin d (fun j => X i j * X i j))
    := idpath.

  Lemma data_sq_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} : 0 ≤ data_sq.
  Proof. apply sum_fin_nonneg. intro i. apply sum_fin_nonneg. intro j. apply Rle_0_sqr. Qed.

  Lemma emp_grad_sub `{lem : ExcludedMiddle} `{ua : Univalence} (w v : fvec (R := R) d)
    : emp_grad X w - emp_grad X v
      = fun j => sum_fin N (fun i => (logistic (- dot (X i) v) - logistic (- dot (X i) w)) * X i j).
  Proof.
    apply path_forall. intro j.
    change (emp_grad X w j - emp_grad X v j
            = sum_fin N (fun i => (logistic (- dot (X i) v) - logistic (- dot (X i) w)) * X i j)).
    unfold emp_grad. rewrite sum_fin_minus. apply sum_fin_ext. intro i. cring_paths.
  Qed.


  (** [‖∇L(w) - ∇L(v)‖² ≤ (Σᵢ ‖xᵢ‖² / 4)² ‖w - v‖²]. *)
  Theorem emp_grad_lipschitz `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsLipschitzVec (data_sq / 4) (emp_grad X).
  Proof.
    intros w v. rewrite emp_grad_sub.
    refine (Rle_trans _ _ _ (sum_scalar_sq_le _ X) _). fold data_sq.
    set (D := dot (w - v) (w - v)).
    assert (hc : forall i, (logistic (- dot (X i) v) - logistic (- dot (X i) w))
                           * (logistic (- dot (X i) v) - logistic (- dot (X i) w))
                           ≤ / 4 * / 4 * D * dot (X i) (X i)).
    { intro i. refine (Rle_trans _ _ _ (logistic_lipschitz_sq _ _) _).
      assert (e : - dot (X i) v - - dot (X i) w = dot (X i) (w - v)).
      { rewrite dot_plus_r, dot_neg_r. cring_paths. }
      rewrite e. pose proof (cauchy_schwarz (X i) (w - v)) as k.
      assert (h16 : 0 ≤ / 4 * / 4) by (apply Rle_0_sqr).
      pose proof (Rmult_le_compat_l _ _ _ h16 k) as k'.
      assert (e' : / 4 * / 4 * (dot (X i) (X i) * D) = / 4 * / 4 * D * dot (X i) (X i))
        by cring_paths.
      rewrite e' in k'. exact k'. }
    pose proof (sum_fin_le N _ _ hc) as hs. rewrite <- sum_fin_mult_l in hs.
    refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ data_sq_nonneg hs) _).
    change (sum_fin N (fun k : Fin N => dot (X k) (X k))) with data_sq.
    assert (e : / 4 * / 4 * D * data_sq * data_sq = data_sq / 4 * (data_sq / 4) * D)
      by cring_paths.
    rewrite e. apply Rle_refl.
  Qed.

  (** Assumption 2: the risk is [β]-smooth with [β = Σᵢ ‖xᵢ‖² / 4]. *)
  Theorem emp_loss_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsSmoothVec (data_sq / 4) (emp_loss X) (emp_grad X).
  Proof. exact (emp_loss_gradient X, emp_grad_lipschitz). Qed.

  (** Any larger constant, as gradient descent with step [1/L] takes. *)
  Corollary emp_loss_smooth_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (L : R) (hL : data_sq / 4 ≤ L)
    : IsSmoothVec L (emp_loss X) (emp_grad X).
  Proof.
    refine (issmoothvec_mono _ L _ _ _ hL emp_loss_smooth).
    pose proof data_sq_nonneg. apply Rmult_le_pos; [assumption|].
    apply Rlt_le_incl, Rinv_pos.
    pose proof Rlt_0_1. linarith.
  Qed.

End Smoothness.
