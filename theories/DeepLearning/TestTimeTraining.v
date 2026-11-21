(** A test-time training layer with a linear inner model is linear
    attention. The layer keeps a weight [W] and learns it on the
    sequence itself: its loss at a token [x] is
    [ℓ(W; x) = ‖W θ_K x - θ_V x‖²] ([ttt_loss]), whose gradient in [W]
    is [2 (W θ_K x - θ_V x)(θ_K x)ᵀ] ([ttt_loss_grad]). Batch gradient
    descent takes every gradient at the initial weight,
    [W_t = W_{t-1} - η ∇ℓ(W_0; x_t)] ([ttt_weight]), and the output at
    token [t] is [z_t = W_t θ_Q x_t]. At [W_0 = 0] and [η = 1/2] the
    weight after the first [t] tokens is [Σ_s (θ_V x_s)(θ_K x_s)ᵀ]
    ([ttt_weight_zero]), so the output is unnormalised linear attention
    with keys [θ_K x_s], values [θ_V x_s] and query [θ_Q x_t]
    ([ttt_linear_attn]).

    Written here, following Sun et al., *Learning to (Learn at Test
    Time): RNNs with Expressive Hidden States*, arXiv 2407.04620v4,
    Theorem 1 and its proof (p. 10), with the loss, the output rule and
    batch gradient descent of Equations 4, 5 and 6 (pp. 6-7). The paper
    numbers tokens from 1; here they are numbered from 0, so the
    output at token [t] uses the weight after [S t] tokens.

    Contents:
    1. The loss and its gradient
    2. Batch gradient descent
    3. Theorem 1
    4. Examples

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations RangeSum CFieldTactic.
From Quince.Reals Require Import Axioms Order Inequalities.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.LinearAlgebra Require Import MatrixApplyLinear.
From Quince.Analysis Require Import Gradient.
From Quince.Tensor Require Import TensorArray ArrayGradient.
From Quince.DeepLearning Require Import LinearAttention.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section TestTimeTraining.
  Context `{ua : Univalence}.

  (** * 1. The loss and its gradient *)

  (** Equation 4: [ℓ(W; x) = ‖W θ_K x - θ_V x‖²], with [W] as an array. *)
  Definition ttt_loss {d dk dv : nat} (thK : matrix (R := R) dk d) (thV : matrix (R := R) dv d)
    (x : fvec (R := R) d) (W : tensor_array (R := R) (dv :: dk :: nil)) : R
    := dot (matrix_apply (matrix_of_array W) (matrix_apply thK x) - matrix_apply thV x)
           (matrix_apply (matrix_of_array W) (matrix_apply thK x) - matrix_apply thV x).

  (** The gradient the proof of Theorem 1 computes: [2 (W θ_K x - θ_V x)(θ_K x)ᵀ]. *)
  Definition ttt_grad {d dk dv : nat} (thK : matrix (R := R) dk d) (thV : matrix (R := R) dv d)
    (W : matrix (R := R) dv dk) (x : fvec (R := R) d) : matrix dv dk
    := scalar 2 (outer (matrix_apply W (matrix_apply thK x) - matrix_apply thV x)
                       (matrix_apply thK x)).

  Theorem ttt_loss_grad `{lem : ExcludedMiddle} {d dk dv : nat}
    (thK : matrix (R := R) dk d) (thV : matrix (R := R) dv d) (x : fvec (R := R) d)
    (W : tensor_array (R := R) (dv :: dk :: nil))
    : HasArrayGradientAt (ttt_loss thK thV x) W
        (array_of_matrix (ttt_grad thK thV (matrix_of_array W) x)).
  Proof.
    (* Twice the gradient of [½ ‖W k - v‖²]; the two gradients agree by conversion. *)
    pose proof (grad_scal 2 _ _ _ (sq_loss_grad W (matrix_apply thK x) (matrix_apply thV x)))
      as g.
    unfold HasArrayGradientAt.
    refine (transport (fun f => HasGradientAt f _ _) (path_forall _ _ (fun y => _)) g).
    cbv beta. unfold ttt_loss. set (q := dot _ _). cfield_paths. exact (Rlt_neq _ Rlt_0_2).
  Qed.

  (** * 2. Batch gradient descent *)

  (** Equation 6: [W_{t+1} = W_t - η ∇ℓ(W_0; x_t)], every gradient at [W_0]. *)
  Fixpoint ttt_weight {d dk dv : nat} (thK : matrix (R := R) dk d)
    (thV : matrix (R := R) dv d) (W0 : matrix (R := R) dv dk) (eta : R)
    (x : nat -> fvec (R := R) d) (t : nat) : matrix dv dk
    := match t with
       | 0%nat => W0
       | S t => ttt_weight thK thV W0 eta x t - scalar eta (ttt_grad thK thV W0 (x t))
       end.

  (** * 3. Theorem 1 *)

  (** At [W_0 = 0] and [η = 1/2] the weight is [Σ_s (θ_V x_s)(θ_K x_s)ᵀ]. *)
  Theorem ttt_weight_zero `{lem : ExcludedMiddle} {d dk dv : nat} (thK : matrix (R := R) dk d)
    (thV : matrix (R := R) dv d) (x : nat -> fvec (R := R) d) (t : nat)
    : ttt_weight thK thV 0 (/ 2) x t
      = sum_range (fun s => outer (matrix_apply thV (x s)) (matrix_apply thK (x s))) t.
  Proof.
    induction t as [|t IH]; [reflexivity|].
    change (ttt_weight thK thV 0 (/ 2) x t - scalar (/ 2) (ttt_grad thK thV 0 (x t))
            = sum_range (fun s => outer (matrix_apply thV (x s)) (matrix_apply thK (x s)))
                (S t)).
    rewrite sum_range_succ, IH. unfold ttt_grad. rewrite matrix_apply_mat_zero.
    apply path_forall; intro i; apply path_forall; intro j.
    set (S0 := sum_range (fun s => outer (matrix_apply thV (x s)) (matrix_apply thK (x s))) t).
    set (v := matrix_apply thV (x t)). set (k := matrix_apply thK (x t)).
    (* Each step adds [-½ · 2 (0 - v) kᵀ = v kᵀ]. *)
    change (S0 i j - / 2 * (2 * ((0 - v i) * k j)) = S0 i j + v i * k j).
    cfield_paths. exact (Rlt_neq _ Rlt_0_2).
  Qed.

  (** Sun et al., Theorem 1: the output [W_t θ_Q x_t] is linear attention. *)
  Theorem ttt_linear_attn `{lem : ExcludedMiddle} {d dk dv : nat} (thK thQ : matrix (R := R) dk d)
    (thV : matrix (R := R) dv d) (x : nat -> fvec (R := R) d) (t : nat)
    : matrix_apply (ttt_weight thK thV 0 (/ 2) x (S t)) (matrix_apply thQ (x t))
      = lin_attn (fun s => matrix_apply thK (x s)) (fun s => matrix_apply thV (x s)) (S t)
          (matrix_apply thQ (x t)).
  Proof.
    rewrite ttt_weight_zero. exact (outer_sum_attn _ _ (S t) _).
  Qed.

  (** * 4. Examples *)

  (** An entry of the gradient: [2 (W k - v)_i k_j]. *)
  Example ttt_grad_at {d dk dv : nat} (thK : matrix (R := R) dk d)
    (thV : matrix (R := R) dv d) (W : matrix (R := R) dv dk) (x : fvec (R := R) d)
    (i : Fin.Fin dv) (j : Fin.Fin dk)
    : ttt_grad thK thV W x i j
      = 2 * ((matrix_apply W (matrix_apply thK x) - matrix_apply thV x) i
             * matrix_apply thK x j)
    := idpath.

  (** With no value coordinates the loss is the empty sum. *)
  Example ttt_loss_empty {d dk : nat} (thK : matrix (R := R) dk d)
    (thV : matrix (R := R) 0 d) (x : fvec (R := R) d)
    (W : tensor_array (R := R) (0 :: dk :: nil))
    : ttt_loss thK thV x W = 0
    := idpath.

  Example ttt_weight_one {d dk dv : nat} (thK : matrix (R := R) dk d)
    (thV : matrix (R := R) dv d) (W0 : matrix (R := R) dv dk) (eta : R)
    (x : nat -> fvec (R := R) d)
    : ttt_weight thK thV W0 eta x 1 = W0 - scalar eta (ttt_grad thK thV W0 (x 0%nat))
    := idpath.

End TestTimeTraining.
