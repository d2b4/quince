(** Lemma 1 for any loss under Assumption 2: [ℓ > 0], [ℓ' < 0],
    [ℓ → 0] at [∞], [ℓ'] [β]-Lipschitz and [lim sup ℓ' < 0] at [-∞]. On
    separable data, gradient descent with step [1/L], [L ≥ β Σᵢ ‖xᵢ‖²],
    drives the risk to [0] ([loss_gd_risk_to_zero]) and every margin and
    [‖w(t)‖²] to [∞] ([loss_gd_margins_diverge],
    [loss_gd_norm_diverges]).

    The paper's proof says the margins diverge because [ℓ'(m) → 0] only
    as [m → ∞]; here that is [LossRisk.slope_below], which is where the
    [lim sup] is used. The
    proof bounds the risk at one iterate with a small gradient: each
    point's slope is at most a constant times [‖∇L‖] ([slope_sq_le]), so
    every margin is past [M] with [N ℓ(M) < ε]; descent keeps the risk
    below [ε] after.

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Assumption 2, p. 2 (rendered), and Lemma 1
    with its proof, p. 3 (rendered). The paper allows any step
    [η < 2 β⁻¹ σ_max⁻²(X)]; here [1/L] with [L ≥ β Σᵢ ‖xᵢ‖²], under
    [ExcludedMiddle].

    Contents:
    1. Lemma 1

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations OrderedSquares RangeSum
  OrderedRing OrderedField CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Derivatives MeanValue.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import LogisticSeparable LogisticSmooth LossRisk.

Local Open Scope hierarchy_scope.

(** * 1. Lemma 1 *)

(** [C = Σᵢ 1/⟨xᵢ, w*⟩] for a separator [w*]. *)
Definition sep_const `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (sep : IsSeparable X) : R
  := sum_fin N (fun i => / dot (X i) sep.1).

Example sep_const_at `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d)
  (ws : fvec (R := R) d) (hws : forall i, 0 < dot (X i) ws)
  : sep_const X (ws; hws) = sum_fin N (fun i => / dot (X i) ws)
  := idpath.

Section Lemma1.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d) (l dl : R -> R) (beta : R) (hb : 0 ≤ beta)
    (hpos : forall u, 0 < l u) (hneg : forall u, dl u < 0)
    (hlim : forall eps, 0 < eps -> merely {M : R & l M < eps})
    (hsup : merely {u0 : R & {d0 : R & ((0 < d0) * (forall u, u ≤ u0 -> d0 ≤ - dl u))%type}})
    (L : R) (hL : beta * data_sq X ≤ L) (h0 : 0 < L) (w0 : fvec (R := R) d).

  Local Notation wt t := (gd_iter L (loss_grad X dl) w0 t).

  Local Notation hsm hd hlip := (loss_risk_smooth X l dl beta hb hd hlip L hL : IsSmoothVec L (loss_risk X l) (loss_grad X dl)).

  (** [ℓ] is non-increasing, as [ℓ' < 0]. *)
  Lemma loss_antitone `{lem : ExcludedMiddle} `{ua : Univalence}
      (hd : forall u, derivable_pt_lim l u (dl u)) (u v : R) (huv : u ≤ v) : l v ≤ l u.
  Proof.
    pose proof (increment_le_of_deriv l dl 0 hd (fun x => Rlt_le_incl _ _ (hneg x)) u v huv).
    linarith.
  Qed.

  Lemma loss_risk_term_le `{ua : Univalence}
      (w : fvec (R := R) d) (i : Fin N) : l (dot (X i) w) ≤ loss_risk X l w.
  Proof. exact (sum_fin_term_le N _ (fun k => Rlt_le_incl _ _ (hpos _)) i). Qed.

  (** Each point's slope is controlled by the gradient:
      [ℓ'(⟨xᵢ, w⟩)² ≤ C² ‖w*‖² ‖∇L(w)‖²], [C = Σᵢ 1/⟨xᵢ, w*⟩]. *)
  Lemma slope_sq_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (sep : IsSeparable X) (w : fvec (R := R) d) (i : Fin N)
    : dl (dot (X i) w) * dl (dot (X i) w)
      ≤ sep_const X sep * sep_const X sep * dot sep.1 sep.1
        * dot (loss_grad X dl w) (loss_grad X dl w).
  Proof.
    destruct sep as [ws hws]. unfold sep_const. cbn [proj1].
    set (A := sum_fin N (fun k => - dl (dot (X k) w) * dot ws (X k))).
    assert (hp : forall k, 0 ≤ - dl (dot (X k) w) * dot ws (X k)).
    { intro k. apply Rmult_le_pos.
      - pose proof (hneg (dot (X k) w)). linarith.
      - rewrite dot_comm. exact (Rlt_le_incl _ _ (hws k)). }
    assert (hA : 0 ≤ A) by (apply sum_fin_nonneg; exact hp).
    (* [-ℓ'ᵢ ≤ A / ⟨xᵢ, w*⟩ ≤ A C]. *)
    assert (hi : - dl (dot (X i) w) ≤ A * sum_fin N (fun k => / dot (X k) ws)).
    { pose proof (sum_fin_term_le N _ hp i) as k. cbv beta in k.
      change (- dl (dot (X i) w) * dot ws (X i) ≤ A) in k.
      rewrite (dot_comm ws (X i)) in k.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ (hws i))) k) as k'.
      assert (e : - dl (dot (X i) w) * dot (X i) ws * / dot (X i) ws = - dl (dot (X i) w)).
      { cfield_paths. repeat split; positivity. }
      rewrite e in k'. refine (Rle_trans _ _ _ k' (Rmult_le_compat_l _ _ _ hA _)).
      exact (sum_fin_term_le N (fun k => / dot (X k) ws)
               (fun k => Rlt_le_incl _ _ (Rinv_pos _ (hws k))) i). }
    set (C := sum_fin N (fun k => / dot (X k) ws)) in *.
    assert (hn : 0 ≤ - dl (dot (X i) w)) by (pose proof (hneg (dot (X i) w)); linarith).
    pose proof (square_le _ _ hn hi) as k.
    pose proof (cauchy_schwarz ws (loss_grad X dl w)) as cs.
    rewrite (dot_loss_grad _) in cs.
    assert (eA : sum_fin N (fun k => dl (dot (X k) w) * dot ws (X k)) = - A).
    { unfold A. rewrite <- sum_fin_neg. apply sum_fin_ext. intro j. cring_paths. }
    rewrite eA in cs.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr C) cs) as k2.
    assert (e1 : - dl (dot (X i) w) * - dl (dot (X i) w) = dl (dot (X i) w) * dl (dot (X i) w))
      by cring_paths.
    assert (e2 : A * C * (A * C) = C * C * (- A * - A)) by cring_paths.
    rewrite e1, e2 in k. linarith.
  Qed.

  (** Some iterate has [‖∇L(w(t))‖² < η], as the squared gradients sum
      to at most [2 L L(w(0))]. *)
  Theorem loss_gd_grad_small `{lem : ExcludedMiddle} `{ua : Univalence}
      (hd : forall u, derivable_pt_lim l u (dl u))
      (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v)) (eta : R) (he : 0 < eta)
    : merely {t : nat & dot (loss_grad X dl (wt t)) (loss_grad X dl (wt t)) < eta}.
  Proof.
    set (G := fun t => dot (loss_grad X dl (wt t)) (loss_grad X dl (wt t))).
    assert (search : forall T, {t : nat & G t < eta} + (INR T * eta ≤ sum_range G T)).
    { induction T as [| T IH].
      - right. change (0 * eta ≤ 0). linarith.
      - destruct IH as [l' | r]; [left; exact l'|].
        destruct (Rle_lt_dec eta (G T)) as [k | k]; [right | left; exact (T; k)].
        change ((1 + INR T) * eta ≤ sum_range G T + G T). linarith. }
    pose proof (archimedes (2 * L * loss_risk X l w0 / eta)) as ha. strip_truncations.
    destruct ha as [T hT]. destruct (search T) as [l' | r]; [exact (tr l')|].
    pose proof (gd_grad_sum L h0 (loss_risk X l) (loss_grad X dl) (hsm hd hlip) w0 T) as hs.
    assert (hn : 0 ≤ loss_risk X l (wt T))
      by (apply sum_fin_nonneg; intro i; exact (Rlt_le_incl _ _ (hpos _))).
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 h0)) hn) as hn'.
    pose proof (Rmult_lt_compat_r _ _ _ he hT) as k.
    assert (e : 2 * L * loss_risk X l w0 / eta * eta = 2 * L * loss_risk X l w0).
    { cfield_paths. repeat split; positivity. }
    rewrite e in k.
    change (sum_range G T + 2 * L * loss_risk X l (wt T) ≤ 2 * L * loss_risk X l w0) in hs.
    exfalso. linarith.
  Qed.

  (** Lemma 1 (1): the risk tends to [0]. *)
  Theorem loss_gd_risk_to_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (hd : forall u, derivable_pt_lim l u (dl u))
      (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v))
      (sep : IsSeparable X) (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat -> loss_risk X l (wt t) < eps}.
  Proof.
    (* [ℓ(M) < ε / (N + 1)], and [-ℓ' ≥ δ] below [M]. *)
    pose proof (of_nat_nonneg N) as hN.
    assert (hN1 : 0 < of_nat N + 1) by (pose proof Rlt_0_1; linarith).
    pose proof (hlim (eps / (of_nat N + 1)) (Rdiv_pos _ _ he hN1)) as hM.
    revert hM. apply Trunc_rec. intros [M hM].
    pose proof (slope_below dl beta hneg hsup hlip M) as hs.
    revert hs. apply Trunc_rec. intros [delta [hdel hdM]].
    set (C := sep_const X sep). set (K := 1 + C * C * dot sep.1 sep.1).
    assert (hK0 : 0 ≤ C * C * dot sep.1 sep.1).
    { apply Rmult_le_pos; [apply Rle_0_sqr | apply dot_self_nonneg]. }
    assert (hK : 0 < K) by (unfold K; pose proof Rlt_0_1; linarith).
    set (eta := delta * delta / K).
    assert (heta : 0 < eta)
      by (apply Rdiv_pos; [exact (Rmult_lt_0_compat _ _ hdel hdel) | exact hK]).
    pose proof (loss_gd_grad_small hd hlip eta heta) as hg.
    revert hg. apply Trunc_rec. intros [t0 ht0]. apply tr. exists t0. intros t ht.
    refine (Rle_lt_trans _ _ _ (gd_iter_antitone L h0 (loss_risk X l) (loss_grad X dl)
                                  (hsm hd hlip) w0 t0 t ht) _).
    set (G := dot (loss_grad X dl (wt t0)) (loss_grad X dl (wt t0))) in *.
    assert (hG : 0 ≤ G) by apply dot_self_nonneg.
    assert (hKG : K * G < delta * delta).
    { pose proof (Rmult_lt_compat_l _ _ _ hK ht0) as k.
      assert (e : K * eta = delta * delta) by (unfold eta; cfield_paths; repeat split; positivity).
      rewrite e in k. exact k. }
    (* Every margin at [t0] is above [M]. *)
    assert (hi : forall i, l (dot (X i) (wt t0)) ≤ l M).
    { intro i. apply (loss_antitone hd).
      destruct (Rle_lt_dec (dot (X i) (wt t0)) M) as [k | k]; [|exact (Rlt_le_incl _ _ k)].
      pose proof (hdM _ k) as k1.
      pose proof (slope_sq_le sep (wt t0) i) as k2.
      change (dl (dot (X i) (wt t0)) * dl (dot (X i) (wt t0))
              ≤ C * C * dot sep.1 sep.1 * G) in k2.
      pose proof (square_le _ _ (Rlt_le_incl _ _ hdel) k1) as k3.
      assert (e : - dl (dot (X i) (wt t0)) * - dl (dot (X i) (wt t0))
                  = dl (dot (X i) (wt t0)) * dl (dot (X i) (wt t0))) by cring_paths.
      rewrite e in k3. pose proof (Rmult_le_pos _ _ hK0 hG). unfold K in hKG.
      exfalso. linarith. }
    pose proof (sum_fin_le N _ _ hi) as hsum. rewrite sum_fin_const in hsum.
    change (loss_risk X l (wt t0) ≤ of_nat N * l M) in hsum.
    refine (Rle_lt_trans _ _ _ hsum _).
    pose proof (Rmult_le_compat_l _ _ _ hN (Rlt_le_incl _ _ hM)) as k.
    assert (e : of_nat N * (eps / (of_nat N + 1)) = eps - eps / (of_nat N + 1)).
    { cfield_paths. repeat split; positivity. }
    pose proof (Rdiv_pos _ _ he hN1). linarith.
  Qed.

  (** Lemma 1 (3): every margin tends to [∞]. *)
  Theorem loss_gd_margins_diverge `{lem : ExcludedMiddle} `{ua : Univalence}
      (hd : forall u, derivable_pt_lim l u (dl u))
      (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v)) (sep : IsSeparable X) (M : R)
    : merely {T : nat & forall t i, (T <= t)%nat -> M ≤ dot (X i) (wt t)}.
  Proof.
    pose proof (loss_gd_risk_to_zero hd hlip sep (l M) (hpos M)) as h.
    strip_truncations. destruct h as [T hT]. apply tr. exists T. intros t i ht.
    destruct (Rle_lt_dec M (dot (X i) (wt t))) as [k | k]; [exact k|].
    pose proof (loss_antitone hd _ _ (Rlt_le_incl _ _ k)). pose proof (loss_risk_term_le (wt t) i).
    pose proof (hT t ht). exfalso. linarith.
  Qed.

  (** Lemma 1 (2): [‖w(t)‖²] tends to [∞], given one point. *)
  Theorem loss_gd_norm_diverges `{lem : ExcludedMiddle} `{ua : Univalence}
      (hd : forall u, derivable_pt_lim l u (dl u))
      (hlip : forall u v, Rabs (dl u - dl v) ≤ beta * Rabs (u - v))
      (sep : IsSeparable X) (i0 : Fin N) (M : R)
    : merely {T : nat & forall t, (T <= t)%nat -> M ≤ dot (wt t) (wt t)}.
  Proof.
    set (q := dot (X i0) (X i0)).
    assert (hq : 0 < q).
    { destruct sep as [ws hws]. pose proof (hws i0) as h.
      pose proof (cauchy_schwarz (X i0) ws) as cs.
      pose proof (Rmult_lt_0_compat _ _ h h) as h2.
      destruct (Rle_lt_dec q 0) as [k | k]; [|exact k].
      pose proof (Rmult_le_compat_r _ _ _ (dot_self_nonneg ws) k) as k2.
      change (dot (X i0) ws * dot (X i0) ws ≤ q * dot ws ws) in cs.
      exfalso. linarith. }
    set (M' := 1 + Rabs M * q).
    pose proof (Rmult_le_pos _ _ (Rabs_pos M) (Rlt_le_incl _ _ hq)) as hMq.
    assert (hM1 : 1 ≤ M') by (unfold M'; linarith).
    pose proof (loss_gd_margins_diverge hd hlip sep M') as h. strip_truncations.
    destruct h as [T hT]. apply tr. exists T. intros t ht.
    pose proof (hT t i0 ht) as hm.
    pose proof (square_le _ _ (Rle_trans _ _ _ (Rlt_le_incl _ _ Rlt_0_1) hM1) hm) as k1.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_trans _ _ _ (Rlt_le_incl _ _ Rlt_0_1) hM1) hM1) as k2.
    pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ hq) (Rle_abs M)) as k3.
    pose proof (cauchy_schwarz (X i0) (wt t)) as cs.
    change (dot (X i0) (wt t) * dot (X i0) (wt t) ≤ q * dot (wt t) (wt t)) in cs.
    destruct (Rle_lt_dec M (dot (wt t) (wt t))) as [k | k]; [exact k|].
    pose proof (Rmult_lt_compat_l _ _ _ hq k) as k4.
    exfalso. unfold M' in *. linarith.
  Qed.

End Lemma1.
