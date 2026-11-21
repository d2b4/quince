(** The two-layer ReLU network trained by gradient descent in its
    first layer, and its Gram matrix. The network is
    [f(W, x) = m^{-1/2} Σ_r a_r σ(w_rᵀ x)] ([two_layer]); the step is
    [W(k+1) = W(k) - η ∂L/∂W] on the square loss over data [(x_i, y_i)],
    [i < n] ([du_step], iterated by [du_iter]), with the gate
    [𝕀{z ≥ 0}] ([relu_gate]) as ReLU's derivative, so that
    [σ(z) = 𝕀{z ≥ 0} z] ([relu_gate_mul]). The Gram matrix [H(W)] has
    entries [m^{-1} x_iᵀ x_j Σ_r 𝕀{w_rᵀ x_i ≥ 0} 𝕀{w_rᵀ x_j ≥ 0}]
    ([du_gram]); it is [m^{-1}] times a sum of Gram matrices, one per
    neuron, so positive semidefinite ([du_gram_psd]). The kernel step
    is [-η H(W) (u - y)] ([du_kernel_step]).

    Written here, following Du, Zhai, Póczos and Singh, *Gradient
    descent provably optimizes over-parameterized neural networks*,
    ICLR 2019, arXiv 1810.02054v2: the model (1), the loss (2), the
    step (3) and the gradient (4) (p. 2), and [H_ij(k)] in the proof of
    Theorem 4.1 (p. 9). The paper's [H_ij(k)] carries the factor [1/m];
    here it is [(m^{-1/2})²], equal to [1/m] for [m > 0]
    ([du_scale_sq]). [du_gram_psd] is not a statement of the paper.

    Contents:
    1. The gate
    2. The model
    3. The Gram matrix
    4. The kernel step and the scale
    5. Examples

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic DecField.
From Quince.Reals Require Import Axioms Derived Order Inequalities Parts.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm Symmetric Semidefinite
  SVDNorm.
From Quince.Analysis Require Import Sqrt.
From Quince.DeepLearning Require Import Feedforward.

Local Open Scope hierarchy_scope.

(** * 1. The gate *)

(** The indicator [𝕀{z ≥ 0}], the derivative the paper's (4) gives ReLU. *)
Definition relu_gate `{lem : ExcludedMiddle} `{ua : Univalence} (z : R) : R
  := if dec (0 ≤ z) then 1 else 0.

(** The gate is [1] on [z ≥ 0] and [0] on [z < 0]. *)
Lemma relu_gate_cases `{lem : ExcludedMiddle} `{ua : Univalence} (z : R)
  : ((0 ≤ z) * (relu_gate z = 1)) + ((z < 0) * (relu_gate z = 0)).
Proof.
  unfold relu_gate. destruct (dec (0 ≤ z)) as [h | h].
  - exact (inl (h, idpath)).
  - right. refine (_, idpath). destruct (Rlt_trichotomy z 0) as [[c | c] | c].
    + exact c.
    + destruct (h (Rle_of_eq _ _ c^)).
    + destruct (h (Rlt_le_incl _ _ c)).
Qed.

Lemma relu_gate_mul `{lem : ExcludedMiddle} `{ua : Univalence} (z : R)
  : relu z = relu_gate z * z.
Proof.
  unfold relu. destruct (relu_gate_cases z) as [[h e] | [h e]]; rewrite e.
  - rewrite (pos_part_of_nonneg z h). cring_paths.
  - rewrite (pos_part_of_nonpos z (Rlt_le_incl _ _ h)). cring_paths.
Qed.

(** * 2. The model *)

Section Overparam.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
    (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m).

  (** The scale [m^{-1/2}] of the output layer. *)
  Definition du_scale : R := / sqrt (INR m).

  (** The model (1): [f(W, x) = m^{-1/2} Σ_r a_r σ(w_rᵀ x)]. *)
  Definition two_layer (W : matrix (R := R) m d) (x : fvec (R := R) d) : R
    := du_scale * sum_fin m (fun r => a r * relu (dot (W r) x)).

  (** The predictions [u_i = f(W, x_i)]. *)
  Definition du_preds (W : matrix (R := R) m d) : fvec (R := R) n := fun i => two_layer W (X i).

  (** The gradient (4) of the square loss (2) in [w_r]. *)
  Definition du_grad (W : matrix (R := R) m d) (r : Fin m) : fvec (R := R) d
    := scalar (du_scale * a r)
         (sum_fin n (fun i => scalar ((du_preds W i - y i) * relu_gate (dot (W r) (X i))) (X i))).

  (** The step (3). *)
  Definition du_step (eta : R) (W : matrix (R := R) m d) : matrix (R := R) m d
    := fun r => W r - scalar eta (du_grad W r).

  Fixpoint du_iter (eta : R) (W0 : matrix (R := R) m d) (k : nat) : matrix (R := R) m d
    := match k with
       | O => W0
       | S k' => du_step eta (du_iter eta W0 k')
       end.

  (** * 3. The Gram matrix *)

  (** [H_ij(W) = m^{-1} x_iᵀ x_j Σ_r 𝕀{w_rᵀ x_i ≥ 0} 𝕀{w_rᵀ x_j ≥ 0}]. *)
  Definition du_gram (W : matrix (R := R) m d) : matrix (R := R) n n
    := fun i j => du_scale * du_scale * dot (X i) (X j)
                  * sum_fin m (fun r => relu_gate (dot (W r) (X i)) * relu_gate (dot (W r) (X j))).

  (** The gated inputs of neuron [r], one column per data point. *)
  Definition du_gated (W : matrix (R := R) m d) (r : Fin m) : matrix (R := R) d n
    := fun l i => relu_gate (dot (W r) (X i)) * X i l.

  (** [H(W)] is [m^{-1}] times the sum over the neurons of the Gram
      matrices of their gated inputs. *)
  Lemma du_gram_entry (W : matrix (R := R) m d) (i j : Fin n)
    : du_gram W i j = du_scale * du_scale * sum_fin m (fun r => gram (du_gated W r) i j).
  Proof.
    unfold du_gram. rewrite !sum_fin_mult_l. apply sum_fin_ext; intro r.
    change (gram (du_gated W r) i j) with (sum_fin d (fun l =>
      (relu_gate (dot (W r) (X i)) * X i l) * (relu_gate (dot (W r) (X j)) * X j l))).
    rewrite sum_fin_mult_r, sum_fin_mult_l. apply sum_fin_ext; intro l. cring_paths.
  Qed.

  Lemma du_gram_quad (W : matrix (R := R) m d) (v : fvec (R := R) n)
    : quad_form (du_gram W) v
      = du_scale * du_scale
        * sum_fin m (fun r => dot (matrix_apply (du_gated W r) v) (matrix_apply (du_gated W r) v)).
  Proof.
    rewrite (path_forall _ _ (fun r => (quad_form_gram (du_gated W r) v)^)).
    unfold quad_form. rewrite sum_fin_mult_l. unfold dot.
    rewrite (sum_fin_ext m _ (fun k => sum_fin n (fun i =>
               du_scale * du_scale * (v i * matrix_apply (gram (du_gated W k)) v i))))
      by (intro k; apply sum_fin_mult_l).
    rewrite (sum_fin_swap m n). apply sum_fin_ext; intro i. rewrite matrix_apply_at.
    rewrite (sum_fin_ext n _ (fun j => sum_fin m (fun r =>
               du_scale * du_scale * gram (du_gated W r) i j * v j)))
      by (intro j; rewrite du_gram_entry, sum_fin_mult_l, sum_fin_mult_r; reflexivity).
    rewrite (sum_fin_swap n m), sum_fin_mult_l. apply sum_fin_ext; intro r.
    rewrite matrix_apply_at, !sum_fin_mult_l. apply sum_fin_ext; intro j. cring_paths.
  Qed.

  Theorem du_gram_psd (W : matrix (R := R) m d) : matrix_psd (du_gram W).
  Proof.
    refine (_, fun v => _).
    - apply path_forall; intro i; apply path_forall; intro j.
      change (du_gram W j i = du_gram W i j). unfold du_gram. rewrite (dot_comm (X j)).
      apply ap. apply sum_fin_ext; intro r. cring_paths.
    - rewrite du_gram_quad.
      apply Rmult_le_pos; [apply Rle_0_sqr | apply sum_fin_nonneg; intro r; apply dot_self_nonneg].
  Qed.

  (** * 4. The kernel step and the scale *)

  (** The kernel step [-η Σ_j H_ij(W) (u_j - y_j)]. *)
  Definition du_kernel_step (eta : R) (W : matrix (R := R) m d) (i : Fin n) : R
    := - eta * sum_fin n (fun j => du_gram W i j * (du_preds W j - y j)).
End Overparam.

(** The scale is nonnegative, and its square is [1/m] for [m > 0]. *)
Lemma du_scale_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} {m : nat}
  : 0 ≤ du_scale (m := m).
Proof.
  unfold du_scale. destruct m as [|m'].
  - change (0 ≤ / sqrt 0). rewrite sqrt_0, Rinv_0. apply Rle_refl.
  - apply Rlt_le_incl, inv_sqrt_pos, INR_pos, leq_succ, leq_zero_l.
Qed.

Lemma du_scale_sq `{lem : ExcludedMiddle} `{ua : Univalence} {m : nat} (hm : (0 < m)%nat)
  : du_scale (m := m) * du_scale (m := m) = / INR m.
Proof. exact (inv_sqrt_mul _ (INR_pos _ hm)). Qed.

(** * 5. Examples *)

Example relu_gate_zero `{lem : ExcludedMiddle} `{ua : Univalence} : relu_gate 0 = 1.
Proof. destruct (relu_gate_cases 0) as [[_ e] | [h _]]; [exact e | destruct (Rlt_irrefl _ h)]. Qed.

Example relu_gate_neg_one `{lem : ExcludedMiddle} `{ua : Univalence} : relu_gate (- 1) = 0.
Proof.
  destruct (relu_gate_cases (- 1)) as [[h _] | [_ e]]; [|exact e].
  assert (q : (0 : R) < 1) by exact Rlt_0_1. destruct (Rlt_not_le _ _ q ltac:(linarith)).
Qed.

(** One neuron: [m^{-1/2} = 1]. *)
Example du_scale_one `{lem : ExcludedMiddle} `{ua : Univalence} : du_scale (m := 1) = 1.
Proof.
  unfold du_scale. change (/ sqrt (1 + 0) = 1).
  assert (q : (1 : R) + 0 = 1) by cring_paths. rewrite q, sqrt_1. exact decfield_inv_one.
Qed.

(** The network with zero first layer outputs [0]. *)
Example two_layer_zero `{lem : ExcludedMiddle} `{ua : Univalence} {d m : nat}
  (a : fvec (R := R) m) (x : fvec (R := R) d)
  : two_layer a 0 x = 0.
Proof.
  unfold two_layer. rewrite (sum_fin_ext m _ (fun _ => 0)), sum_fin_zero; [cring_paths|].
  intro r. change (a r * relu (dot 0 x) = 0). rewrite dot_zero_l. unfold relu.
  rewrite (pos_part_of_nonneg 0 (Rle_refl 0)). cring_paths.
Qed.

Example du_preds_at `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
  (X : Fin n -> fvec (R := R) d) (a : fvec (R := R) m) (W : matrix m d) (i : Fin n)
  : du_preds X a W i = two_layer a W (X i) := idpath.

(** Two steps of (3) from [W₀]. *)
Example du_iter_two `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
  (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m)
  (eta : R) (W0 : matrix m d)
  : du_iter X y a eta W0 2 = du_step X y a eta (du_step X y a eta W0) := idpath.

(** A step of size [0] stays put. *)
Example du_step_zero `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
  (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m)
  (W : matrix m d) (r : Fin m) (l : Fin d)
  : du_step X y a 0 W r l = W r l.
Proof.
  change (W r l + - (0 * du_grad X y a W r l) = W r l). cring_paths.
Qed.

Example du_grad_at `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
  (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m)
  (W : matrix m d) (r : Fin m)
  : du_grad X y a W r
    = scalar (du_scale * a r) (sum_fin n (fun i =>
        scalar ((du_preds X a W i - y i) * relu_gate (dot (W r) (X i))) (X i))) := idpath.

(** With no neurons the Gram matrix is [0]. *)
Example du_gram_no_neurons `{lem : ExcludedMiddle} `{ua : Univalence} {d n : nat}
  (X : Fin n -> fvec (R := R) d) (W : matrix 0 d) (i j : Fin n)
  : du_gram X W i j = 0.
Proof. change (du_scale (m := 0) * du_scale (m := 0) * dot (X i) (X j) * 0 = 0). cring_paths. Qed.

Example du_gated_at `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
  (X : Fin n -> fvec (R := R) d) (W : matrix m d) (r : Fin m) (l : Fin d) (i : Fin n)
  : du_gated X W r l i = relu_gate (dot (W r) (X i)) * X i l := idpath.

Example du_kernel_step_zero `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
  (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m)
  (W : matrix m d) (i : Fin n)
  : du_kernel_step X y a 0 W i = 0.
Proof. unfold du_kernel_step. cring_paths. Qed.
