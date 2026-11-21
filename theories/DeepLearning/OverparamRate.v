(** Gradient descent on the two-layer ReLU network of
    DeepLearning/OverparamCore converges at a linear rate whenever, at
    every step, the Gram matrix [H(k)] is bounded below by [λ/2], the
    step size is small against [H(k)], and the error of the flipped
    neurons is small against the residual: then
    [‖u(k) - y‖² ≤ (1 - ηλ/2)ᵏ ‖u(0) - y‖²] ([du_linear_rate]), Du et
    al.'s Condition 4.1 for every [k]. The step is one abstract lemma:
    a kernel step [r' = r - η H r + e] with [H ≥ λ/2], [η²‖H v‖² ≤
    (ηλ/4)‖v‖²] and [‖e‖ ≤ (ηλ/16)‖r‖] contracts [‖r‖²] by [1 - ηλ/2]
    ([kernel_step_contract]).

    Written here, following Du, Zhai, Póczos and Singh, *Gradient
    descent provably optimizes over-parameterized neural networks*,
    ICLR 2019, arXiv 1810.02054v2: Theorem 4.1 and Condition 4.1
    (p. 8), and the chain of inequalities that ends the proof of
    Theorem 4.1 (p. 9). Not their theorem: its random initialisation,
    with Lemma 3.2's bound [λ_min(H(k)) ≥ λ₀/2], Lemma 4.1's count of
    the flipped neurons and Corollary 4.1's bound on the moves, is
    replaced here by the three hypotheses, which are what the paper's
    chain uses at step [k]. The paper bounds the quadratic term by
    [η² n² ‖y - u(k)‖²] and the flipped neurons through [H^⊥(k)] and
    [I_2]; the hypotheses here, and the constants [1/4] and [1/16], are
    this file's.

    Contents:
    1. One kernel step contracts the residual
    2. The linear rate

    Layer: DeepLearning.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Positivity Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm Semidefinite.
From Quince.DeepLearning Require Import OverparamCore.

Local Open Scope hierarchy_scope.

(** * 1. One kernel step contracts the residual *)

(** [x · e ≤ t R] when [‖x‖² ≤ R] and [‖e‖² ≤ t² R], from
    [‖t x - e‖² ≥ 0]. *)
Lemma dot_cross_le `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (x e : fvec (R := R) n) (t Rb : R) (ht : 0 < t)
  (hx : dot x x ≤ Rb) (he : dot e e ≤ t * t * Rb)
  : dot x e ≤ t * Rb.
Proof.
  assert (hsq : 0 ≤ t * t * dot x x - 2 * t * dot x e + dot e e).
  { refine (Rle_rewrite_r _ (dot_self_nonneg (scalar t x - e))).
    rewrite !dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, !dot_scalar_l, !dot_scalar_r,
      (dot_comm e x).
    cring_paths. }
  assert (htx : t * t * dot x x ≤ t * t * Rb)
    by (apply Rmult_le_compat_l; [apply Rle_0_sqr | exact hx]).
  apply (Rmult_le_reg_l t); [exact ht|]. linarith.
Qed.

(** The residual [r = u(k) - y] after a kernel step with error [e]:
    the last display of the proof of Theorem 4.1 (p. 9), with
    [λ = λ₀]. *)
Theorem kernel_step_contract `{lem : ExcludedMiddle} `{ua : Univalence} {n : nat}
  (lam eta : R) (hl : 0 < lam) (he : 0 < eta) (hc : eta * lam ≤ 1)
  (H : matrix (R := R) n n) (r r' e : fvec (R := R) n)
  (hH : forall v, lam / 2 * dot v v ≤ quad_form H v)
  (hnorm : forall v, eta * eta * dot (matrix_apply H v) (matrix_apply H v)
                     ≤ eta * lam / 4 * dot v v)
  (hstep : r' = r - scalar eta (matrix_apply H r) + e)
  (hsmall : dot e e ≤ (eta * lam / 16) * (eta * lam / 16) * dot r r)
  : dot r' r' ≤ (1 - eta * lam / 2) * dot r r.
Proof.
  set (Hr := matrix_apply H r). set (x := r - scalar eta Hr).
  set (c := eta * lam) in *. set (t := c / 16) in *.
  assert (h2 : (0 : R) < 2) by positivity. assert (h4 : (0 : R) < 4) by positivity.
  assert (h16 : (0 : R) < 16) by positivity.
  assert (ht : 0 < t) by (unfold t, c; positivity).
  assert (expand : dot r' r' = dot x x + 2 * dot x e + dot e e).
  { rewrite hstep. change (dot (x + e) (x + e) = dot x x + 2 * dot x e + dot e e). clearbody x.
    rewrite !dot_plus_l, !dot_plus_r, (dot_comm e x). cring_paths. }
  assert (expx : dot x x = dot r r - 2 * (eta * quad_form H r) + eta * eta * dot Hr Hr).
  { unfold x. rewrite !dot_plus_l, !dot_plus_r, !dot_neg_l, !dot_neg_r, !dot_scalar_l,
      !dot_scalar_r, (dot_comm Hr r).
    change (quad_form H r) with (dot r Hr). cring_paths. }
  assert (hR : 0 ≤ dot r r) by apply dot_self_nonneg.
  assert (htR : 0 ≤ t * dot r r) by (apply Rmult_le_pos; [linarith | exact hR]).
  (* [ηλ/2 ‖r‖² ≤ η rᵀ H r], [η² ‖H r‖² ≤ ηλ/4 ‖r‖²] and [‖e‖² ≤ ηλ/256 ‖r‖²],
     in units of [t ‖r‖² = ηλ/16 ‖r‖²]. *)
  assert (hQ : 8 * (t * dot r r) ≤ eta * quad_form H r).
  { refine (Rle_rewrite_l _ (Rmult_le_compat_l eta _ _ (Rlt_le_incl _ _ he) (hH r))).
    unfold t, c. cfield_lra. }
  assert (hN : eta * eta * dot Hr Hr ≤ 4 * (t * dot r r)).
  { refine (Rle_rewrite_r _ (hnorm r)). unfold t. cfield_lra. }
  assert (hE : dot e e ≤ t * dot r r / 16).
  { refine (Rle_trans _ _ _ hsmall (Rle_rewrite_l _ (Rle_rewrite_r _
      (Rmult_le_compat_l (t * dot r r) (t) (/ 16) htR _)))); [cring_paths | cring_paths |].
    unfold t. refine (Rle_rewrite_r _ (Rmult_le_compat_r (/ 16) c 1 _ hc));
      [cring_paths | positivity]. }
  assert (hxe : dot x e ≤ t * dot r r).
  { apply dot_cross_le; [exact ht | rewrite expx; linarith | exact hsmall]. }
  assert (e16 : t * dot r r / 16 * 16 = t * dot r r) by cfield_lra.
  refine (Rle_rewrite_r (_ : dot r r - 8 * (t * dot r r) = _) _).
  { unfold t. cfield_lra. }
  rewrite expand, expx.
  set (K := t * dot r r) in *. set (Q := eta * quad_form H r) in *.
  set (N := eta * eta * dot Hr Hr) in *.
  clear - hQ hN hxe hE htR e16. clearbody K Q N. linarith.
Qed.

(** * 2. The linear rate *)

(** A sequence that contracts by [q ≥ 0] at every step decays as [qᵏ]. *)
Lemma geometric_decay `{ua : Univalence} (q : R) (hq : 0 ≤ q) (s : nat -> R)
  (hs : forall k, s (S k) ≤ q * s k) (k : nat)
  : s k ≤ pow q k * s O.
Proof.
  induction k as [|k IH].
  - apply Rle_of_eq. change (s O = 1 * s O). cring_paths.
  - refine (Rle_trans _ _ _ (hs k) (Rle_rewrite_r _ (Rmult_le_compat_l q _ _ hq IH))).
    change (q * (pow q k * s O) = q * pow q k * s O). cring_paths.
Qed.

Section OverparamRate.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
    (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m).

  (** The residual [u(k) - y] after [k] steps from [W₀]. *)
  Definition du_residual (eta : R) (W0 : matrix (R := R) m d) (k : nat) : fvec (R := R) n
    := du_preds X a (du_iter X y a eta W0 k) - y.

  (** The step's departure from the kernel step, [u(k+1) - u(k) + η H(k) (u(k) - y)]. *)
  Definition du_flip_error (eta : R) (W0 : matrix (R := R) m d) (k : nat) : fvec (R := R) n
    := fun i => du_preds X a (du_iter X y a eta W0 (S k)) i
                - du_preds X a (du_iter X y a eta W0 k) i
                - du_kernel_step X y a eta (du_iter X y a eta W0 k) i.

  (** The residual moves by the kernel step plus the flip error. *)
  Lemma du_residual_step (eta : R) (W0 : matrix (R := R) m d) (j : nat)
    : du_residual eta W0 (S j)
      = du_residual eta W0 j
        - scalar eta (matrix_apply (du_gram X (du_iter X y a eta W0 j)) (du_residual eta W0 j))
        + du_flip_error eta W0 j.
  Proof.
    apply path_forall; intro i.
    change (du_residual eta W0 (S j) i
            = du_residual eta W0 j i
              - eta * matrix_apply (du_gram X (du_iter X y a eta W0 j)) (du_residual eta W0 j) i
              + du_flip_error eta W0 j i).
    unfold du_flip_error, du_kernel_step, du_residual. rewrite matrix_apply_at.
    set (G := du_gram X (du_iter X y a eta W0 j)).
    set (u := du_preds X a (du_iter X y a eta W0 j)).
    set (u' := du_preds X a (du_iter X y a eta W0 (S j))).
    set (S := sum_fin n (fun l => G i l * (u l - y l))).
    change (u' i - y i = u i - y i - eta * S + (u' i - u i - - eta * S)). cring_paths.
  Qed.

  (** Condition 4.1 for every [k]. *)
  Theorem du_linear_rate (lam eta : R) (hl : 0 < lam) (he : 0 < eta) (hc : eta * lam ≤ 1)
    (W0 : matrix (R := R) m d)
    (hH : forall k v, lam / 2 * dot v v ≤ quad_form (du_gram X (du_iter X y a eta W0 k)) v)
    (hnorm : forall k v,
       eta * eta * dot (matrix_apply (du_gram X (du_iter X y a eta W0 k)) v)
                       (matrix_apply (du_gram X (du_iter X y a eta W0 k)) v)
       ≤ eta * lam / 4 * dot v v)
    (hsmall : forall k, dot (du_flip_error eta W0 k) (du_flip_error eta W0 k)
                        ≤ (eta * lam / 16) * (eta * lam / 16)
                          * dot (du_residual eta W0 k) (du_residual eta W0 k))
    (k : nat)
    : dot (du_residual eta W0 k) (du_residual eta W0 k)
      ≤ pow (1 - eta * lam / 2) k * dot (du_residual eta W0 O) (du_residual eta W0 O).
  Proof.
    assert (hq : 0 ≤ 1 - eta * lam / 2) by linarith.
    apply (geometric_decay _ hq (fun k => dot (du_residual eta W0 k) (du_residual eta W0 k))).
    intro j.
    exact (kernel_step_contract lam eta hl he hc _ _ _ _ (hH j) (hnorm j)
             (du_residual_step eta W0 j) (hsmall j)).
  Qed.
End OverparamRate.

(** * 3. Examples *)

(** At step [0] the residual is [u(0) - y]. *)
Example du_residual_at `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
  (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m)
  (eta : R) (W0 : matrix m d) (i : Fin n)
  : du_residual X y a eta W0 O i = du_preds X a W0 i - y i := idpath.

(** The flip error is the step less the kernel step. *)
Example du_flip_error_at `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
  (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m)
  (eta : R) (W0 : matrix m d) (i : Fin n)
  : du_flip_error X y a eta W0 O i
    = du_preds X a (du_step X y a eta W0) i - du_preds X a W0 i
      - du_kernel_step X y a eta W0 i := idpath.

(** A step of size [0] has no flip error. *)
Example du_flip_error_zero `{lem : ExcludedMiddle} `{ua : Univalence} {d n m : nat}
  (X : Fin n -> fvec (R := R) d) (y : fvec (R := R) n) (a : fvec (R := R) m)
  (W0 : matrix m d) (k : nat) (i : Fin n)
  : du_flip_error X y a 0 W0 k i = 0.
Proof.
  unfold du_flip_error.
  change (du_iter X y a 0 W0 (S k)) with (du_step X y a 0 (du_iter X y a 0 W0 k)).
  assert (e : du_step X y a 0 (du_iter X y a 0 W0 k) = du_iter X y a 0 W0 k)
    by (apply path_forall; intro r; apply path_forall; intro l; apply du_step_zero).
  rewrite e. unfold du_kernel_step. cring_paths.
Qed.
