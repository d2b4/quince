(** The potential of Lemma 17 and its gradient. For points [xₙ] and
    weights [αₙ], [βₙ], the potential

      [F(w) = Σₙ βₙ e^(-zₙ) + αₙ zₙ],  [zₙ = ⟨xₙ, w⟩]

    ([exp_pot]) has gradient [Σ (αₙ - βₙ e^(-zₙ)) xₙ]
    ([exp_pot_gradient]), which is [Σ αₙ xₙ] less the left side of
    Lemma 17's eq. 103 ([exp_pot_grad_split]), so a zero of the gradient
    solves eq. 103. Each term grows linearly in [|zₙ|]
    ([exp_term_lower]): it is at least [αₙ |zₙ| - Cₙ], by dropping the
    exponential for [zₙ ≥ 0] and, for [zₙ < 0], bounding [e^(-zₙ)]
    below by its tangent where its slope is [2 αₙ / βₙ]. The quadratic
    form [Σ ⟨xₙ, w⟩²] ([data_quad]) has gradient [Σ 2 zₙ xₙ].
    ExpSystemExists minimises [F] over the span of the points.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7, Appendix C.4, Lemma 17 and its proof
    (pp. 39-40). The paper's [E(s₂, …, s_K)] is not this potential: it
    is [Σ βₙ exp(-Σ_{j≥2} sⱼ v_{j,n})], without the linear term, in the
    coordinates of an orthonormal basis of the span, with [s₁] left to
    eq. 108. Here the linear term [Σ αₙ zₙ = ⟨ŵ, w⟩] brings in [ŵ], so
    a stationary point solves eq. 103 itself.

    Contents:
    1. The potential and its gradient
    2. Growth of each term
    3. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Positivity Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule FreeModuleRec.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Exp Ln Derivatives ExpDerivative Gradient GradientProduct.
From Quince.DeepLearning Require Import ExpSystem.

Local Open Scope hierarchy_scope.

(** * 1. The potential and its gradient *)

Section Potential.

  Definition exp_pot `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (alpha beta : Fin N -> R) (w : fvec (R := R) d) : R
    := sum_fin N (fun i => beta i * exp (- dot (X i) w) + alpha i * dot (X i) w).

  Definition exp_pot_grad `{lem : ExcludedMiddle} `{ua : Univalence}
      {d N : nat} (X : Fin N -> fvec (R := R) d) (alpha beta : Fin N -> R)
      (w : fvec (R := R) d) : fvec (R := R) d
    := fvec_rec N X (fun i => alpha i - beta i * exp (- dot (X i) w)).

  Theorem exp_pot_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (alpha beta : Fin N -> R)
      (w : fvec (R := R) d)
    : HasGradientAt (exp_pot X alpha beta) w (exp_pot_grad X alpha beta w).
  Proof.
    assert (dphi : forall i u, derivable_pt_lim (fun y => beta i * exp (- y) + alpha i * y) u
                                 (alpha i - beta i * exp (- u))).
    { intros i u.
      pose proof (derivable_pt_lim_plus _ _ u _ _
        (derivable_pt_lim_scal (beta i) _ u _
           (derivable_pt_lim_exp_comp _ u _ (derivable_pt_lim_opp _ u _ (derivable_pt_lim_id u))))
        (derivable_pt_lim_scal (alpha i) _ u _ (derivable_pt_lim_id u))) as h.
      assert (e : beta i * (exp (- u) * - 1) + alpha i * 1 = alpha i - beta i * exp (- u))
        by cring_paths.
      rewrite e in h. exact h. }
    unfold exp_pot_grad. rewrite (path_forall _ _ (fvec_rec_coord X _)).
    exact (grad_sum_fin N (fun i y => beta i * exp (- dot (X i) y) + alpha i * dot (X i) y) w
             (fun i => scalar (alpha i - beta i * exp (- dot (X i) w)) (X i))
             (fun i => grad_compose (fun y => beta i * exp (- y) + alpha i * y) (dot (X i)) w
                         (X i) _ (grad_dot (X i) w) (dphi i _))).
  Qed.

  (** [Σ ⟨xₙ, w⟩²]. *)
  Definition data_quad {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d) : R
    := sum_fin N (fun i => dot (X i) w * dot (X i) w).

  Theorem data_quad_gradient `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d)
    : HasGradientAt (data_quad X) w (fvec_rec N X (fun i => 2 * dot (X i) w)).
  Proof.
    assert (dphi : forall u, derivable_pt_lim (fun y => y * y) u (2 * u)).
    { intro u.
      pose proof (derivable_pt_lim_mult _ _ u _ _ (derivable_pt_lim_id u) (derivable_pt_lim_id u))
        as h.
      assert (e : 1 * u + u * 1 = 2 * u) by cring_paths. rewrite e in h. exact h. }
    rewrite (path_forall _ _ (fvec_rec_coord X _)).
    exact (grad_sum_fin N (fun i y => dot (X i) y * dot (X i) y) w
             (fun i => scalar (2 * dot (X i) w) (X i))
             (fun i => grad_compose (fun y => y * y) (dot (X i)) w (X i) _ (grad_dot (X i) w)
                         (dphi _))).
  Qed.

  (** The gradient is [ŵ] less the left side of eq. 103. *)
  Lemma exp_pot_grad_split `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (alpha beta : Fin N -> R)
      (w : fvec (R := R) d)
    : exp_pot_grad X alpha beta w = fvec_rec N X alpha + - exp_comb X beta w.
  Proof.
    apply path_forall; intro j. unfold exp_pot_grad, exp_comb.
    change (fvec_rec N X (fun i => alpha i - beta i * exp (- dot (X i) w)) j
            = fvec_rec N X alpha j
              + - fvec_rec N X (fun i => beta i * exp (- dot (X i) w)) j).
    rewrite !fvec_rec_coord, <- sum_fin_neg, <- sum_fin_plus. apply sum_fin_ext. intro i. cring_paths.
  Qed.

End Potential.

(** * 2. Growth of each term *)

(** [b e^(-z) + a z ≥ a |z| - C] with [C = 2 a |1 - ln (2 a / b)|]. *)
Definition term_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : R) : R := 2 * a * Rabs (1 - ln (2 * a / b)).

Lemma exp_term_lower `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b z : R) (ha : 0 < a) (hb : 0 < b)
  : a * Rabs z - term_const a b ≤ b * exp (- z) + a * z.
Proof.
  unfold term_const. set (u0 := ln (2 * a / b)).
  assert (p2 : 0 < 2 * a / b) by (apply Rdiv_pos; [linarith | exact hb]).
  assert (e0 : exp u0 = 2 * a / b) by exact (exp_ln _ p2).
  assert (tz : exp u0 * (1 + (- z - u0)) ≤ exp (- z)).
  { assert (ez : exp (- z) = exp u0 * exp (- z - u0))
      by (rewrite <- exp_plus; apply ap; cring_paths).
    rewrite ez.
    apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (exp_pos _)) | exact (exp_ineq1_le _)]. }
  assert (tb : 2 * a * (1 + (- z - u0)) ≤ b * exp (- z)).
  { assert (q : 2 * a = b * exp u0) by (rewrite e0; cfield_paths; repeat split; positivity).
    assert (q2 : 2 * a * (1 + (- z - u0)) = b * (exp u0 * (1 + (- z - u0))))
      by (rewrite q; cring_paths).
    rewrite q2. apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ hb) | exact tz]. }
  assert (c1 : 2 * a * (1 - u0) ≤ 2 * a * Rabs (1 - u0))
    by (apply Rmult_le_compat_l; [linarith | exact (Rle_abs _)]).
  assert (c2 : 2 * a * - (1 - u0) ≤ 2 * a * Rabs (1 - u0))
    by (apply Rmult_le_compat_l; [linarith | rewrite <- Rabs_Ropp; exact (Rle_abs _)]).
  pose proof (exp_pos (- z)) as ep.
  assert (be : 0 ≤ b * exp (- z)) by (apply Rlt_le_incl, Rmult_lt_0_compat; assumption).
  destruct (Rle_lt_dec 0 z) as [k | k].
  - rewrite (Rabs_right _ k). linarith.
  - rewrite (Rabs_left _ k). linarith.
Qed.

(** * 3. Examples *)

Example exp_pot_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (alpha beta : Fin N -> R) (w : fvec (R := R) d)
  : exp_pot X alpha beta w
    = sum_fin N (fun i => beta i * exp (- dot (X i) w) + alpha i * dot (X i) w)
  := idpath.

Example exp_pot_grad_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (alpha beta : Fin N -> R) (w : fvec (R := R) d) (j : Fin d)
  : exp_pot_grad X alpha beta w j
    = sum_fin N (fun i => (alpha i - beta i * exp (- dot (X i) w)) * X i j)
  := fvec_rec_coord X _ j.

Example data_quad_at `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (w : fvec (R := R) d)
  : data_quad X w = sum_fin N (fun i => dot (X i) w * dot (X i) w)
  := idpath.

(** At [2a = b] the tangent point is [0] and the constant is [2a]. *)
Example term_const_at `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : R) (ha : 0 < a) : term_const a (2 * a) = 2 * a.
Proof.
  unfold term_const.
  assert (p : 2 * a / (2 * a) = 1)
    by (cfield_paths; repeat split; positivity).
  rewrite p, ln_1. assert (q : 1 - 0 = 1) by cring_paths. rewrite q.
  pose proof (Rabs_right 1 (Rlt_le_incl _ _ Rlt_0_1)) as r1. rewrite r1. cring_paths.
Qed.
