(** Gradient descent on separable data drives the logistic risk to
    zero (Lemma 1 of Soudry et al.). With step [1/L],
    [L ≥ Σᵢ ‖xᵢ‖² / 4], the risk is [L]-smooth (DeepLearning
    LogisticSmooth), so the decreases telescope and the squared
    gradients have a bounded sum: some iterate has a gradient as small
    as wanted ([gd_grad_small]). A separator [w*] turns a small gradient
    into a small risk. With [sᵢ = σ(-⟨xᵢ, w⟩)] and [γᵢ = ⟨xᵢ, w*⟩ > 0],
    [-⟨w*, ∇L(w)⟩ = Σᵢ sᵢ γᵢ] bounds each [sᵢ γᵢ], so
    [Σᵢ sᵢ ≤ C |⟨w*, ∇L(w)⟩|] with [C = Σᵢ 1/γᵢ], and
    [(Σᵢ sᵢ)² ≤ C² ‖w*‖² ‖∇L(w)‖²] ([logistic_sum_sq_le]). Once
    [Σᵢ sᵢ ≤ 1/2], [e⁻ᵐ (1 - σ(-m)) = σ(-m)] gives
    [ℓ(mᵢ) ≤ e^{-mᵢ} ≤ 2 sᵢ], so the risk is at most [2 Σᵢ sᵢ]
    ([emp_loss_le_logistic_sum]). The risk never increases along the
    iterates, so it stays small from then on ([gd_loss_to_zero]); each
    point's loss is at most the risk, so every margin passes any bound
    ([gd_margins_diverge]), and with one point so does [‖w(t)‖²]
    ([gd_norm_diverges]).

    Original, following Soudry, Hoffer, Nacson, Gunasekar and Srebro,
    "The implicit bias of gradient descent on separable data", JMLR 19
    (2018), arXiv 1710.10345v7: Lemma 1 and its proof, p. 3, there for
    any step [η < 2 β⁻¹ σ_max⁻²(X)] and any loss under Assumption 2,
    here for the logistic loss and step [1/L]. The proof here bounds
    the risk through the separator directly, in place of the paper's
    appeal to convergence of the gradients to zero.

    Contents:
    1. Bounds on the logistic risk
    2. Lemma 1

    Layer: DeepLearning.
    Dependencies: DeepLearning Sigmoidal, LogisticSeparable,
    LogisticSmooth; Optimization Smooth, GradientDescent; Analysis Exp;
    LinearAlgebra DotProduct, EuclideanNorm; Combinatorics ListSum,
    FiniteSumRing; Algebra Module, FreeModule; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs; Numbers Linarith; Hierarchy FinSets,
    Operations, Notations, Orders, OrderedSquares, RangeSum; HoTT
    Basics, Types, ExcludedMiddle, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders OrderedSquares RangeSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Analysis Require Import Exp.
From Quince.Optimization Require Import Smooth GradientDescent.
From Quince.DeepLearning Require Import Sigmoidal LogisticSeparable LogisticSmooth.

Local Open Scope hierarchy_scope.

(** * 1. Bounds on the logistic risk *)

(** [e⁻ᵐ (1 - σ(-m)) = σ(-m)]. *)
Lemma exp_logistic_neg (m : R) : exp (- m) * (1 - logistic (- m)) = logistic (- m).
Proof.
  pose proof (exp_pos m) as he. unfold logistic. rewrite Ropp_involutive, exp_Ropp.
  assert (h1 : 0 < 1 + exp m) by linarith.
  field_paths. split; [exact (Rlt_Req_neq' _ h1) | exact (Rlt_Req_neq' _ he)].
Qed.

(** [ℓ(m) ≤ e⁻ᵐ ≤ 2 σ(-m)] once [σ(-m) ≤ 1/2]. *)
Lemma logistic_loss_le_logistic (m : R) (hs : logistic (- m) ≤ / 2)
  : logistic_loss m ≤ 2 * logistic (- m).
Proof.
  pose proof (logistic_loss_tail m) as ht. pose proof (exp_logistic_neg m) as e.
  pose proof (exp_pos (- m)) as he.
  assert (k : exp (- m) * / 2 ≤ exp (- m) * (1 - logistic (- m))).
  { apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ he)|].
    assert (e2 : 1 - / 2 = (/ 2 : R)) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
    linarith. }
  rewrite e in k.
  assert (e3 : 2 * (exp (- m) * / 2) = exp (- m))
    by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ Rlt_0_2) k) as k2. rewrite e3 in k2.
  exact (Rle_trans _ _ _ ht k2).
Qed.

Section Bounds.

  Context `{Funext} {d N : nat} (X : Fin N -> fvec (R := R) d).

  (** [Σᵢ σ(-⟨xᵢ, w⟩)], minus the gradient's coefficients summed. *)
  Definition logistic_sum (w : fvec (R := R) d) : R
    := sum_fin N (fun i => logistic (- dot (X i) w)).

  Example logistic_sum_at (w : fvec (R := R) d)
    : logistic_sum w = sum_fin N (fun i => / (1 + exp (- - dot (X i) w)))
    := idpath.

  Lemma logistic_sum_nonneg (w : fvec (R := R) d) : 0 ≤ logistic_sum w.
  Proof. apply sum_fin_nonneg. intro i. exact (Rlt_le_incl _ _ (logistic_pos _)). Qed.

  Lemma emp_loss_le_logistic_sum (w : fvec (R := R) d) (h : logistic_sum w ≤ / 2)
    : emp_loss X w ≤ 2 * logistic_sum w.
  Proof.
    unfold logistic_sum. rewrite sum_fin_mult_l. apply sum_fin_le. intro i.
    apply logistic_loss_le_logistic. refine (Rle_trans _ _ _ _ h).
    exact (sum_fin_term_le N _ (fun k => Rlt_le_incl _ _ (logistic_pos _)) i).
  Qed.

  (** [C = Σᵢ 1/⟨xᵢ, w*⟩] for a separator [w*]. *)
  Definition sep_const (sep : IsSeparable X) : R := sum_fin N (fun i => / dot (X i) sep.1).

  Example sep_const_at (ws : fvec (R := R) d) (hws : forall i, 0 < dot (X i) ws)
    : sep_const (ws; hws) = sum_fin N (fun i => / dot (X i) ws)
    := idpath.

  (** [(Σᵢ sᵢ)² ≤ C² ‖w*‖² ‖∇L(w)‖²]. *)
  Lemma logistic_sum_sq_le (sep : IsSeparable X) (w : fvec (R := R) d)
    : logistic_sum w * logistic_sum w
      ≤ sep_const sep * sep_const sep * dot sep.1 sep.1 * dot (emp_grad X w) (emp_grad X w).
  Proof.
    destruct sep as [ws hws]. unfold sep_const. cbn [proj1].
    set (A := sum_fin N (fun i => logistic (- dot (X i) w) * dot ws (X i))).
    assert (hpos : forall i, 0 ≤ logistic (- dot (X i) w) * dot ws (X i)).
    { intro i. apply Rmult_le_pos; [exact (Rlt_le_incl _ _ (logistic_pos _))|].
      rewrite dot_comm. exact (Rlt_le_incl _ _ (hws i)). }
    assert (hi : forall i, logistic (- dot (X i) w) ≤ A * / dot (X i) ws).
    { intro i. pose proof (sum_fin_term_le N _ hpos i) as k. cbv beta in k.
      change (sum_fin N (fun i0 : Fin N => logistic (- dot (X i0) w) * dot ws (X i0)))
        with A in k.
      rewrite (dot_comm ws (X i)) in k.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ (hws i))) k) as k'.
      assert (e : logistic (- dot (X i) w) * dot (X i) ws * / dot (X i) ws
                  = logistic (- dot (X i) w)).
      { field_paths. exact (Rlt_Req_neq' _ (hws i)). }
      rewrite e in k'. exact k'. }
    assert (hs : logistic_sum w ≤ A * sum_fin N (fun i => / dot (X i) ws)).
    { rewrite sum_fin_mult_l. apply sum_fin_le. exact hi. }
    pose proof (square_le _ _ (logistic_sum_nonneg w) hs) as k.
    refine (Rle_trans _ _ _ k _).
    pose proof (cauchy_schwarz ws (emp_grad X w)) as cs.
    rewrite dot_emp_grad in cs.
    change (sum_fin N (fun i : Fin N => logistic (- dot (X i) w) * dot ws (X i))) with A in cs.
    set (C := sum_fin N (fun i => / dot (X i) ws)) in *.
    pose proof (Rmult_le_compat_l _ _ _ (Rle_0_sqr C) cs) as k2.
    assert (e : A * C * (A * C) = C * C * (- A * - A)) by ring_paths.
    rewrite e. linarith.
  Qed.

End Bounds.

(** * 2. Lemma 1 *)

Section Lemma1.

  Context `{Funext} `{ExcludedMiddle} {d N : nat} (X : Fin N -> fvec (R := R) d)
    (L : R) (hL : data_sq X / 4 ≤ L) (h0 : 0 < L) (w0 : fvec (R := R) d).

  Local Notation wt t := (gd_iter L (emp_grad X) w0 t).

  (** Some iterate has [‖∇L(w(t))‖² < η]: otherwise the first [T]
      squared gradients sum to [T η], past the bound [2 L L(w(0))] of
      [gd_grad_sum] for [T] large. *)
  Theorem gd_grad_small (eta : R) (he : 0 < eta)
    : merely {t : nat & dot (emp_grad X (wt t)) (emp_grad X (wt t)) < eta}.
  Proof.
    set (G := fun t => dot (emp_grad X (wt t)) (emp_grad X (wt t))).
    assert (search : forall T, {t : nat & G t < eta} + (INR T * eta ≤ sum_range G T)).
    { induction T as [| T IH].
      - right. change (0 * eta ≤ 0). linarith.
      - destruct IH as [l | r]; [left; exact l|].
        destruct (Rle_lt_dec eta (G T)) as [k | k]; [right | left; exact (T; k)].
        change ((1 + INR T) * eta ≤ sum_range G T + G T). linarith. }
    pose proof (archimedes (2 * L * emp_loss X w0 / eta)) as ha. strip_truncations.
    destruct ha as [T hT]. destruct (search T) as [l | r]; [exact (tr l)|].
    pose proof (gd_grad_sum L h0 (emp_loss X) (emp_grad X) (emp_loss_smooth_le X L hL) w0 T)
      as hs.
    pose proof (emp_loss_nonneg X (wt T)) as hn.
    pose proof (Rmult_le_pos _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 h0)) hn) as hn'.
    pose proof (Rmult_lt_compat_r _ _ _ he hT) as k.
    assert (e : 2 * L * emp_loss X w0 / eta * eta = 2 * L * emp_loss X w0).
    { field_paths. exact (Rlt_Req_neq' _ he). }
    rewrite e in k.
    change (sum_range G T + 2 * L * emp_loss X (wt T) ≤ 2 * L * emp_loss X w0) in hs.
    exfalso. linarith.
  Qed.

  (** Lemma 1 (1): the risk tends to [0]. *)
  Theorem gd_loss_to_zero (sep : IsSeparable X) (eps : R) (he : 0 < eps)
    : merely {T : nat & forall t, (T <= t)%nat -> emp_loss X (wt t) < eps}.
  Proof.
    set (C := sep_const X sep). set (K := 1 + C * C * dot sep.1 sep.1).
    assert (hK0 : 0 ≤ C * C * dot sep.1 sep.1).
    { apply Rmult_le_pos; [apply Rle_0_sqr | apply dot_self_nonneg]. }
    assert (hK : 0 < K) by (unfold K; pose proof Rlt_0_1; linarith).
    assert (h1 : 0 < 1 + eps) by linarith.
    (* [δ = ε / 2(1 + ε)]: below [1/2], and [2δ < ε]. *)
    set (dl := eps / (2 * (1 + eps))).
    assert (hd2 : 2 * dl * (1 + eps) = eps).
    { unfold dl. field_paths.
      split; [exact (Rlt_Req_neq' _ h1) | exact (Rlt_Req_neq' _ Rlt_0_2)]. }
    assert (hdl : 0 < dl)
      by (apply Rdiv_pos; [exact he | exact (Rmult_lt_0_compat _ _ Rlt_0_2 h1)]).
    assert (h2dl : 2 * dl < eps).
    { pose proof (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ Rlt_0_2 hdl) he). linarith. }
    assert (hdh : dl < / 2).
    { assert (e : 1 - 2 * dl = / (1 + eps)).
      { unfold dl. field_paths.
        split; [exact (Rlt_Req_neq' _ h1) | exact (Rlt_Req_neq' _ Rlt_0_2)]. }
      pose proof (Rinv_pos (1 + eps) h1).
      assert (e2 : 2 * / 2 = (1 : R)) by (field_paths; exact (Rlt_Req_neq' _ Rlt_0_2)).
      linarith. }
    set (eta := dl * dl / K).
    assert (heta : 0 < eta)
      by (apply Rdiv_pos; [exact (Rmult_lt_0_compat _ _ hdl hdl) | exact hK]).
    pose proof (gd_grad_small eta heta) as hg. strip_truncations.
    destruct hg as [t0 ht0]. apply tr. exists t0. intros t ht.
    refine (Rle_lt_trans _ _ _ (gd_iter_antitone L h0 (emp_loss X) (emp_grad X)
                                  (emp_loss_smooth_le X L hL) w0 t0 t ht) _).
    set (G := dot (emp_grad X (wt t0)) (emp_grad X (wt t0))) in *.
    set (s := logistic_sum X (wt t0)).
    pose proof (logistic_sum_sq_le X sep (wt t0)) as hsq.
    change (s * s ≤ C * C * dot sep.1 sep.1 * G) in hsq.
    assert (hG : 0 ≤ G) by apply dot_self_nonneg.
    assert (hKG : K * G < dl * dl).
    { pose proof (Rmult_lt_compat_l _ _ _ hK ht0) as k.
      assert (e : K * eta = dl * dl) by (unfold eta; field_paths; exact (Rlt_Req_neq' _ hK)).
      rewrite e in k. exact k. }
    assert (hss : s * s < dl * dl).
    { pose proof (Rmult_le_pos _ _ hK0 hG). unfold K in hKG. linarith. }
    assert (hsd : s < dl).
    { destruct (Rle_lt_dec dl s) as [k | k]; [|exact k].
      pose proof (square_le _ _ (Rlt_le_incl _ _ hdl) k). exfalso. linarith. }
    pose proof (emp_loss_le_logistic_sum X (wt t0) ltac:(unfold s in hsd; linarith)) as hl.
    change (emp_loss X (wt t0) ≤ 2 * s) in hl. linarith.
  Qed.

  (** Lemma 1 (3): every margin tends to [∞]. *)
  Theorem gd_margins_diverge (sep : IsSeparable X) (M : R)
    : merely {T : nat & forall t i, (T <= t)%nat -> M ≤ dot (X i) (wt t)}.
  Proof.
    pose proof (gd_loss_to_zero sep (logistic_loss M) (logistic_loss_pos M)) as h.
    strip_truncations. destruct h as [T hT]. apply tr. exists T. intros t i ht.
    destruct (Rle_lt_dec M (dot (X i) (wt t))) as [k | k]; [exact k|].
    pose proof (logistic_loss_decreasing _ _ k). pose proof (emp_loss_term_le X (wt t) i).
    pose proof (hT t ht). exfalso. linarith.
  Qed.

  (** Lemma 1 (2): [‖w(t)‖²] tends to [∞], given one point. *)
  Theorem gd_norm_diverges (sep : IsSeparable X) (i0 : Fin N) (M : R)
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
    pose proof (gd_margins_diverge sep M') as h. strip_truncations.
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
