(** One gradient step of the two-layer ReLU network of
    DeepLearning/OverparamCore, compared with its kernel step. A neuron
    whose weight moved by less than its distance to the kink keeps its
    gate ([du_gate_stable]). Where [a_r² = 1], the change of the
    predictions in one step is the kernel step [-η H(W) (u - y)] plus,
    for each neuron, the error of linearizing ReLU at its old
    pre-activation ([du_pred_step_kernel]); so it is the kernel step
    exactly when no gate flips ([du_pred_step_no_flip]), and each
    flipped neuron adds at most its move along [x_i]
    ([du_pred_step_flips]).

    Written here, following Du, Zhai, Póczos and Singh, *Gradient
    descent provably optimizes over-parameterized neural networks*,
    ICLR 2019, arXiv 1810.02054v2, the proof of Theorem 4.1 in section
    4.1 (pp. 8-9): the event [A_ir] (p. 8) and the split of
    [u_i(k+1) - u_i(k)] into [I_1^i] and [I_2^i] (p. 9). The paper
    splits the neurons by [A_ir], writes [I_1^i] with [H(k) - H^⊥(k)],
    and bounds [I_2^i] whole by the Lipschitz bound on ReLU; here the
    kernel step runs over every neuron, and the error of each is
    [σ(z') - σ(z) - 𝕀{z ≥ 0} (z' - z)], which vanishes unless its gate
    flips.

    Contents:
    1. ReLU near a point
    2. One step in prediction space

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic OrderedSquares.
From Quince.Reals Require Import Axioms Derived Order Inequalities Positivity Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Sqrt AbsoluteSeries.
From Quince.DeepLearning Require Import Feedforward OverparamCore.

Local Open Scope hierarchy_scope.

(** * 1. ReLU near a point *)

(** Linearizing ReLU at [z] errs by [(𝕀{z' ≥ 0} - 𝕀{z ≥ 0}) z'] at [z'],
    which is [0] unless the gate flips and then at most [|z' - z|]. *)
Lemma relu_linear_error `{lem : ExcludedMiddle} `{ua : Univalence} (z z' : R)
  : Rabs (relu z' - relu z - relu_gate z * (z' - z))
    ≤ Rabs (relu_gate z' - relu_gate z) * Rabs (z' - z).
Proof.
  transitivity (Rabs (relu_gate z' - relu_gate z) * Rabs z').
  { apply Rle_of_eq. rewrite <- Rabs_mult. apply ap. rewrite !relu_gate_mul. cring_paths. }
  destruct (relu_gate_cases z) as [[hz e] | [hz e]], (relu_gate_cases z') as [[hz' e'] | [hz' e']];
    rewrite e, e'.
  all: try (assert (q : (1 : R) - 1 = 0) by cring_paths; rewrite q, Rabs_R0;
            apply Rle_of_eq; cring_paths).
  all: try (assert (q : (0 : R) - 0 = 0) by cring_paths; rewrite q, Rabs_R0;
            apply Rle_of_eq; cring_paths).
  all: apply Rmult_le_compat_l; [apply Rabs_pos|].
  - rewrite (Rabs_left z' hz'), (Rabs_left (z' - z) ltac:(linarith)). linarith.
  - rewrite (Rabs_pos_eq z' hz'), (Rabs_pos_eq (z' - z) ltac:(linarith)). linarith.
Qed.

(** A point nearer to [z0] than [z0] is to [0] has the gate of [z0]. *)
Lemma relu_gate_near `{lem : ExcludedMiddle} `{ua : Univalence} (z z0 : R)
  (h : (z - z0) * (z - z0) < z0 * z0)
  : relu_gate z = relu_gate z0.
Proof.
  destruct (relu_gate_cases z) as [[hz e] | [hz e]], (relu_gate_cases z0) as [[hz0 e0] | [hz0 e0]];
    rewrite e, e0; try reflexivity; exfalso; refine (Rlt_not_le _ _ h _).
  - assert (q : (- z0) * (- z0) ≤ (z - z0) * (z - z0)) by (apply mult_le_both; linarith).
    refine (Rle_rewrite_l _ q). cring_paths.
  - assert (q : z0 * z0 ≤ (z0 - z) * (z0 - z)) by (apply mult_le_both; linarith).
    refine (Rle_rewrite_r _ q). cring_paths.
Qed.

(** [w_rᵀ x] keeps its sign while [w_r] moves by less than its distance
    to the kink along a unit [x]: the complement of the event [A_ir]. *)
Theorem du_gate_stable `{lem : ExcludedMiddle} `{ua : Univalence} {d : nat}
  (w w0 x : fvec (R := R) d) (hx : dot x x = 1)
  (hnear : dot (w - w0) (w - w0) < dot w0 x * dot w0 x)
  : relu_gate (dot w x) = relu_gate (dot w0 x).
Proof.
  apply relu_gate_near.
  assert (e : dot w x - dot w0 x = dot (w - w0) x) by (rewrite dot_plus_l, dot_neg_l; reflexivity).
  rewrite e. pose proof (cauchy_schwarz (w - w0) x) as cs. rewrite hx in cs. linarith.
Qed.

(** * 2. One step in prediction space *)

Section OverparamStep.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
    (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m).

  (** How far one step moves [w_rᵀ x]. *)
  Lemma du_step_move (eta : R) (W : matrix (R := R) m d) (r : Fin m) (x : fvec (R := R) d)
    : dot (du_step X y a eta W r) x - dot (W r) x
      = - eta * (du_scale (m := m) * a r
                 * sum_fin n (fun j => (du_preds X a W j - y j) * relu_gate (dot (W r) (X j))
                                       * dot (X j) x)).
  Proof.
    unfold du_step, du_grad.
    rewrite dot_plus_l, dot_neg_l, dot_scalar_l, dot_scalar_l, dot_sum_fin_l.
    rewrite (sum_fin_ext n _ (fun j => (du_preds X a W j - y j) * relu_gate (dot (W r) (X j))
                                       * dot (X j) x))
      by (intro j; apply dot_scalar_l).
    cring_paths.
  Qed.

  (** Where [a_r² = 1], the kernel step is the sum over the neurons of
      their gated moves. *)
  Lemma du_kernel_step_neurons (ha : forall r, a r * a r = 1) (eta : R)
    (W : matrix (R := R) m d) (i : Fin n)
    : du_kernel_step X y a eta W i
      = du_scale (m := m) * sum_fin m (fun r => a r * (relu_gate (dot (W r) (X i))
                                * (dot (du_step X y a eta W r) (X i) - dot (W r) (X i)))).
  Proof.
    transitivity (- eta * sum_fin m (fun r => sum_fin n (fun j =>
      du_scale (m := m) * du_scale (m := m) * dot (X i) (X j)
      * (relu_gate (dot (W r) (X i)) * relu_gate (dot (W r) (X j))) * (du_preds X a W j - y j)))).
    - unfold du_kernel_step, du_gram. apply ap. rewrite (sum_fin_swap m n).
      apply sum_fin_ext; intro j. rewrite sum_fin_mult_l, sum_fin_mult_r.
      apply sum_fin_ext; intro r. cring_paths.
    - rewrite !sum_fin_mult_l. apply sum_fin_ext; intro r. rewrite du_step_move.
      set (g := relu_gate (dot (W r) (X i))).
      set (S := sum_fin n (fun j => (du_preds X a W j - y j) * relu_gate (dot (W r) (X j))
                                    * dot (X j) (X i))).
      transitivity (- eta * (du_scale (m := m) * du_scale (m := m) * (a r * a r) * g * S));
        [|cring_paths].
      rewrite ha. unfold S. rewrite !sum_fin_mult_l. apply sum_fin_ext; intro j.
      rewrite (dot_comm (X j)). cring_paths.
  Qed.

  Theorem du_pred_step_kernel (ha : forall r, a r * a r = 1) (eta : R)
    (W : matrix (R := R) m d) (i : Fin n)
    : du_preds X a (du_step X y a eta W) i - du_preds X a W i - du_kernel_step X y a eta W i
      = du_scale (m := m) * sum_fin m (fun r =>
          a r * (relu (dot (du_step X y a eta W r) (X i)) - relu (dot (W r) (X i))
                 - relu_gate (dot (W r) (X i))
                   * (dot (du_step X y a eta W r) (X i) - dot (W r) (X i)))).
  Proof.
    rewrite (du_kernel_step_neurons ha). unfold du_preds, two_layer.
    transitivity (du_scale (m := m)
      * (sum_fin m (fun r => a r * relu (dot (du_step X y a eta W r) (X i)))
      - sum_fin m (fun r => a r * relu (dot (W r) (X i)))
      - sum_fin m (fun r => a r * (relu_gate (dot (W r) (X i))
                                   * (dot (du_step X y a eta W r) (X i) - dot (W r) (X i))))));
      [cring_paths|].
    rewrite !sum_fin_minus. apply ap, sum_fin_ext; intro r. cring_paths.
  Qed.

  Theorem du_pred_step_no_flip (ha : forall r, a r * a r = 1) (eta : R)
    (W : matrix (R := R) m d) (i : Fin n)
    (hflip : forall r, relu_gate (dot (du_step X y a eta W r) (X i)) = relu_gate (dot (W r) (X i)))
    : du_preds X a (du_step X y a eta W) i - du_preds X a W i = du_kernel_step X y a eta W i.
  Proof.
    pose proof (du_pred_step_kernel ha eta W i) as e.
    rewrite (sum_fin_ext m _ (fun _ => 0)) in e
      by (intro r; rewrite !relu_gate_mul, (hflip r); cring_paths).
    rewrite sum_fin_zero in e.
    set (k := du_kernel_step X y a eta W i) in *.
    set (p := du_preds X a (du_step X y a eta W) i - du_preds X a W i) in *.
    transitivity (p - k + k); [cring_paths|]. rewrite e. cring_paths.
  Qed.

  Theorem du_pred_step_flips (ha : forall r, a r * a r = 1) (eta : R)
    (W : matrix (R := R) m d) (i : Fin n)
    : Rabs (du_preds X a (du_step X y a eta W) i - du_preds X a W i - du_kernel_step X y a eta W i)
      ≤ du_scale (m := m) * sum_fin m (fun r =>
          Rabs (relu_gate (dot (du_step X y a eta W r) (X i)) - relu_gate (dot (W r) (X i)))
          * Rabs (dot (du_step X y a eta W r) (X i) - dot (W r) (X i))).
  Proof.
    rewrite (du_pred_step_kernel ha), Rabs_mult, (Rabs_pos_eq _ du_scale_nonneg).
    apply Rmult_le_compat_l; [exact du_scale_nonneg|].
    refine (Rle_trans _ _ _ (Rabs_sum_fin_le _ _) _).
    apply sum_fin_le; intro r. rewrite Rabs_mult.
    assert (har : Rabs (a r) = 1).
    { refine ((sqrt_unique 1 _ (Rabs_pos _) _)^ @ sqrt_unique 1 1 Rle_0_1 _).
      - rewrite <- Rabs_mult, ha. exact Rabs_R1.
      - cring_paths. }
    rewrite har. refine (Rle_rewrite_l _ (relu_linear_error _ _)). cring_paths.
  Qed.
End OverparamStep.
