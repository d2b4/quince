(** Bounded differences on the sign space, and the tail of Golowich,
    Rakhlin and Shamir's Theorem 1. A function [Z] of [m] fair signs
    that moves by at most [c k] when only the sign at [k] changes has
    [E exp (λ (Z - E Z)) ≤ exp (λ² Σ c_k² / 8)] ([sign_bounded_mgf]).
    For points [x_i], [Z = M ‖Σ ε_i x_i‖] moves by at most [2 M ‖x_k‖]
    and has [E Z ≤ M √(Σ ‖x_i‖²)]; so a bound
    [A ≤ (D ln 2 + ln E e^{λ Z}) / λ] for every [λ > 0] gives
    [A ≤ M (√(2 ln 2 D) + 1) √(Σ ‖x_i‖²)] ([grs_tail]).

    Original, following Golowich, Rakhlin and Shamir, "Size-independent
    sample complexity of neural networks", arXiv 1712.06541v5,
    Theorem 1 (p. 7) and the end of its proof, eqs. (9)-(10) (p. 8),
    read on the rendered pages: there [Z] is sub-Gaussian with variance
    factor [M² Σ ‖x_i‖²] by the bounded-difference argument of
    Boucheron, Lugosi and Massart, and [λ] is chosen as
    [√(2 ln 2 d) / (M √(Σ ‖x_i‖²))]. Here the sub-Gaussian bound is
    proved on the sign space directly: averaging over the last sign
    leaves [cosh (λ d)] with [|d| ≤ c / 2], which is at most
    [exp (λ² c² / 8)] ([SignAverage.cosh_le_exp]); and [λ] is chosen by
    [RademacherMassart.bound_of_lam]. The depth [D] is positive, as
    [bound_of_lam] needs [D ln 2 > 0].

    Contents:
    1. Bounded differences and the exponential moment
    2. The norm of a signed sum of points
    3. The choice of [λ]

    Layer: Learning.
    Dependencies: Learning SignAverage, RademacherContract,
    RademacherLinear, RademacherMassart; Probability FiniteSpace,
    Expectation; Topology InnerNorm; LinearAlgebra DotProduct,
    EuclideanNorm; Algebra Module, FreeModule; Analysis Exp, Ln, Sqrt;
    Combinatorics FiniteSum, FiniteSumRing, FiniteSumTypes, ListSum;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs, AbsTriangle,
    Archimedean; Numbers Linarith; Hierarchy FinSets, Operations,
    Notations; HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct EuclideanNorm.
From Quince.Topology Require Import InnerNorm.
From Quince.Analysis Require Import Exp Ln Sqrt.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing FiniteSumTypes ListSum.
From Quince.Probability Require Import FiniteSpace Expectation.
From Quince.Learning Require Import SignAverage RademacherContract RademacherLinear
  RademacherMassart.

Local Open Scope hierarchy_scope.

#[local] Existing Instance isinnerproduct_dot.

(** * 1. Bounded differences and the exponential moment *)

(** [s] and [s'] agree off [k]. *)
Definition agree_off {m : nat} (k : Fin m) (s s' : Fin m -> Bool) : Type
  := forall i, i <> k -> s i = s' i.

Example agree_off_last2
  : agree_off (inr tt : Fin 2) (fun _ => true)
      (fun i => match i with inl _ => true | inr _ => false end).
Proof. intros [i | []] h; [reflexivity | elim (h idpath)]. Qed.

(** [Z] moves by at most [c k] when only the sign at [k] changes. *)
Definition IsSignBounded {m : nat} (Z : (Fin m -> Bool) -> R) (c : Fin m -> R) : Type
  := forall k s s', agree_off k s s' -> Rabs (Z s - Z s') ≤ c k.

(** The average of [Z] over the last sign. *)
Definition avg_last {m : nat} (Z : (Fin (S m) -> Bool) -> R) (t : Fin m -> Bool) : R
  := (Z (sign_ext t true) + Z (sign_ext t false)) / 2.

Example avg_last_rsign (t : Fin 1 -> Bool)
  : avg_last (fun s => rsign (s (inr tt))) t = (1 + - (1 : R)) / 2
  := idpath.

Lemma agree_off_ext {m : nat} (k : Fin m) (t t' : Fin m -> Bool) (b : Bool)
  (h : agree_off k t t')
  : agree_off (inl k : Fin (S m)) (sign_ext t b) (sign_ext t' b).
Proof.
  intros [i | []] hi; cbn.
  - apply h. intro e. exact (hi (ap inl e)).
  - reflexivity.
Qed.

Lemma agree_off_last {m : nat} (t : Fin m -> Bool)
  : agree_off (inr tt : Fin (S m)) (sign_ext t true) (sign_ext t false).
Proof. intros [i | []] hi; [reflexivity | elim (hi idpath)]. Qed.

Lemma avg_last_bounded {m : nat} (Z : (Fin (S m) -> Bool) -> R) (c : Fin (S m) -> R)
  (hZ : IsSignBounded Z c)
  : IsSignBounded (avg_last Z) (fun k => c (inl k)).
Proof.
  intros k t t' h. unfold avg_last.
  destruct (Rabs_le_bounds _ _ (hZ _ _ _ (agree_off_ext k t t' true h))) as [a1 a2].
  destruct (Rabs_le_bounds _ _ (hZ _ _ _ (agree_off_ext k t t' false h))) as [b1 b2].
  apply Rabs_le; linarith.
Qed.

(** [x² ≤ c²] from [|x| ≤ c]. *)
Lemma sqr_le_of_abs_le (x c : R) (h : Rabs x ≤ c) : x * x ≤ c * c.
Proof.
  rewrite <- (Rabs_square x).
  pose proof (Rabs_pos x) as h0.
  refine (Rle_trans _ (Rabs x * c) _ (Rmult_le_compat_l _ _ _ h0 h) _).
  exact (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ h0 h) h).
Qed.

Section Mgf.

  Context `{Funext} `{ExcludedMiddle}.

  (** The bounded-differences inequality in its exponential form. *)
  Theorem sign_bounded_mgf (m : nat)
    : forall (Z : (Fin m -> Bool) -> R) (c : Fin m -> R) (lam : R),
      IsSignBounded Z c ->
      expect (sign_space m) (fun s => exp (lam * (Z s - expect (sign_space m) Z)))
      ≤ exp (lam * lam * sum_fin m (fun k => c k * c k) / 8).
  Proof.
    induction m as [| m IH]; intros Z c lam hZ.
    - (* No signs: [Z] is constant. *)
      set (s0 := (fun k => Empty_rec k) : Fin 0 -> Bool).
      assert (eZ : forall s : Fin 0 -> Bool, Z s = Z s0).
      { intro s. apply ap, path_forall; intros []. }
      assert (eE : expect (sign_space 0) Z = Z s0).
      { refine (_ @ expect_const (sign_space 0) (Z s0)). apply ap, path_forall; exact eZ. }
      refine (Rle_rewrite_l (x := expect (sign_space 0)
                (fun _ => exp (lam * lam * sum_fin 0 (fun k : Fin 0 => c k * c k) / 8))) _ _).
      { apply ap, path_forall; intro s. symmetry. apply ap. rewrite eE, (eZ s). cbn. ring_paths. }
      rewrite expect_const. exact (Rle_refl _).
    - (* Average over the last sign, then use the bound for [m] signs. *)
      assert (h8 : (0 : R) < 8) by linarith.
      set (Z' := avg_last Z).
      set (mu := expect (sign_space m) Z').
      assert (eE : expect (sign_space (S m)) Z = mu) by exact (expect_sign_succ m Z).
      set (cl := c (inr tt)).
      set (K := exp (lam * lam * (cl * cl) / 8)).
      assert (hpt : forall t : Fin m -> Bool,
        (exp (lam * (Z (sign_ext t true) - mu)) + exp (lam * (Z (sign_ext t false) - mu))) / 2
        ≤ K * exp (lam * (Z' t - mu))).
      { intro t.
        set (a := Z (sign_ext t true)). set (b := Z (sign_ext t false)).
        set (d := lam * ((a - b) / 2)).
        assert (ea : exp (lam * (a - mu)) = exp (lam * (Z' t - mu)) * exp d).
        { rewrite <- exp_plus. apply ap. unfold Z', avg_last, d. fold a b.
          field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
        assert (eb : exp (lam * (b - mu)) = exp (lam * (Z' t - mu)) * exp (- d)).
        { rewrite <- exp_plus. apply ap. unfold Z', avg_last, d. fold a b.
          field_paths. exact (Rlt_Req_neq' _ Rlt_0_2). }
        rewrite ea, eb.
        assert (hab : (a - b) * (a - b) ≤ cl * cl)
          by exact (sqr_le_of_abs_le _ _ (hZ (inr tt) _ _ (agree_off_last t))).
        assert (hd : d * d / 2 ≤ lam * lam * (cl * cl) / 8).
        { assert (e : d * d / 2 = lam * lam * ((a - b) * (a - b)) / 8).
          { unfold d. field_paths.
            split; apply Rlt_Req_neq'; [exact (Rmult_lt_0_compat _ _ Rlt_0_2 (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2)) | exact Rlt_0_2]. }
          rewrite e. apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ h8)) |].
          apply Rmult_le_compat_l; [exact (Rle_0_sqr lam) | exact hab]. }
        (* [cosh d ≤ e^{d²/2}]. *)
        refine (Rle_rewrite_l (x := exp (lam * (Z' t - mu)) * ((exp d + exp (- d)) / 2)) _ _).
        { ring_paths. }
        rewrite (Rmult_comm K).
        apply Rmult_le_compat_l; [exact (Rlt_le_incl _ _ (exp_pos _)) |].
        exact (Rle_trans _ _ _ (cosh_le_exp d) (exp_le _ _ hd)). }
      rewrite eE, expect_sign_succ.
      refine (Rle_trans _ _ _
                (expect_le (sign_space m) _ (fun t => K * exp (lam * (Z' t - mu))) hpt) _).
      rewrite expect_scal.
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _))
                (IH Z' (fun k => c (inl k)) lam (avg_last_bounded Z c hZ))) _).
      unfold K. rewrite <- exp_plus. apply exp_le.
      change (sum_fin (S m) (fun k => c k * c k))
        with (sum_fin m (fun k => c (inl k) * c (inl k)) + cl * cl).
      refine (Rle_rewrite_r _ (Rle_refl _)). ring_paths.
  Qed.

End Mgf.

(** * 2. The norm of a signed sum of points *)

(** Signs that agree off [k] change a signed sum only by its term at [k]. *)
Lemma signed_sum_agree {m : nat} (k : Fin m) (s s' : Fin m -> Bool) (h : agree_off k s s')
  (a : Fin m -> R)
  : signed_sum s a - signed_sum s' a = (rsign (s k) - rsign (s' k)) * a k.
Proof.
  rewrite (signed_sum_pick k s a), (signed_sum_pick k s' a).
  assert (e : signed_rest k s a = signed_rest k s' a).
  { apply sum_fin_rest_ext. intros i hi. rewrite (h i hi). reflexivity. }
  rewrite e. ring_paths.
Qed.

Lemma rsign_sub_abs (b b' : Bool) : Rabs (rsign b - rsign b') ≤ 2.
Proof. apply Rabs_le; destruct b, b'; cbn; linarith. Qed.

Example sign_bounded_rsign
  : IsSignBounded (fun s : Fin 1 -> Bool => rsign (s (inr tt))) (fun _ => 2).
Proof. intros k s s' _. exact (rsign_sub_abs _ _). Qed.

Section SignedNorm.

  Context `{Funext} {m p : nat} (x : Fin m -> fvec (R := R) p).

  Local Notation nrm := (inner_norm (dot (n := p))).
  Local Notation sp := (signed_point m p x).

  Lemma signed_point_agree (k : Fin m) (s s' : Fin m -> Bool) (h : agree_off k s s')
    : sp s - sp s' = scalar (rsign (s k) - rsign (s' k)) (x k).
  Proof.
    apply path_forall; intro j. exact (signed_sum_agree k s s' h (fun i => x i j)).
  Qed.

  (** [M ‖Σ ε_i x_i‖] moves by at most [2 M ‖x_k‖] when [ε_k] changes. *)
  Lemma signed_norm_bounded (M : R) (hM : 0 ≤ M)
    : IsSignBounded (fun s => M * nrm (sp s)) (fun k => 2 * M * nrm (x k)).
  Proof.
    intros k s s' h.
    assert (e : M * nrm (sp s) - M * nrm (sp s') = M * (nrm (sp s) - nrm (sp s')))
      by ring_paths.
    rewrite e, Rabs_mult, (Rabs_pos_eq M hM).
    (* [|‖u‖ - ‖v‖| ≤ ‖u - v‖ = |ε_k - ε'_k| ‖x_k‖ ≤ 2 ‖x_k‖]. *)
    set (u := sp s). set (v := sp s').
    assert (hd : nrm (u - v) ≤ 2 * nrm (x k)).
    { unfold u, v. rewrite (signed_point_agree k s s' h).
      rewrite inner_norm_scalar; [| exact isinnerproduct_dot].
      exact (Rmult_le_compat_r _ _ _ (inner_norm_nonneg _ _) (rsign_sub_abs _ _)). }
    assert (e1 : u = (u - v) + v)
      by (apply path_forall; intro j; change (u j = u j - v j + v j); ring_paths).
    assert (e2 : v = - (u - v) + u)
      by (apply path_forall; intro j; change (v j = - (u j - v j) + u j); ring_paths).
    pose proof (inner_norm_triangle dot (u - v) v) as t1.
    pose proof (inner_norm_triangle dot (- (u - v)) u) as t2.
    rewrite <- e1 in t1. rewrite <- e2, inner_norm_neg in t2; [| exact isinnerproduct_dot].
    assert (ha : Rabs (nrm u - nrm v) ≤ 2 * nrm (x k)) by (apply Rabs_le; linarith).
    refine (Rle_rewrite_r _ (Rmult_le_compat_l _ _ _ hM ha)). ring_paths.
  Qed.

  (** [E ‖Σ ε_i x_i‖ ≤ √(Σ ‖x_i‖²)], by Jensen's inequality. *)
  Lemma expect_signed_norm
    : expect (sign_space m) (fun s => nrm (sp s)) ≤ sqrt (sum_fin m (fun i => dot (x i) (x i))).
  Proof.
    rewrite <- sign_orthogonal.
    exact (expect_sqrt_le (P := sign_space m) (fun s => dot (sp s) (sp s))
             (fun s => dot_self_nonneg _)).
  Qed.

End SignedNorm.

(** * 3. The choice of [λ] *)

Section Tail.

  Context `{Funext} `{ExcludedMiddle} {m p : nat} (x : Fin m -> fvec (R := R) p).

  Local Notation nrm := (inner_norm (dot (n := p))).
  Local Notation sp := (signed_point m p x).
  Local Notation S2 := (sum_fin m (fun i => dot (x i) (x i))).

  (** [ln E e^{λ Z} ≤ λ E Z + λ² M² Σ ‖x_i‖² / 2] for [Z = M ‖Σ ε_i x_i‖]:
      [Z] is sub-Gaussian with variance factor [M² Σ ‖x_i‖²]. *)
  Lemma signed_norm_log_mgf (M : R) (hM : 0 ≤ M) (lam : R)
    : ln (expect (sign_space m) (fun s => exp (lam * (M * nrm (sp s)))))
      ≤ lam * expect (sign_space m) (fun s => M * nrm (sp s)) + lam * lam * (M * M * S2) / 2.
  Proof.
    set (Z := fun s => M * nrm (sp s)).
    set (EZ := expect (sign_space m) Z).
    set (W := expect (sign_space m) (fun s => exp (lam * (Z s - EZ)))).
    assert (e : expect (sign_space m) (fun s => exp (lam * Z s)) = exp (lam * EZ) * W).
    { unfold W. rewrite <- expect_scal. apply ap, path_forall; intro s.
      rewrite <- exp_plus. apply ap. ring_paths. }
    change (ln (expect (sign_space m) (fun s => exp (lam * Z s)))
            ≤ lam * EZ + lam * lam * (M * M * S2) / 2).
    rewrite e.
    pose proof (sign_bounded_mgf m Z _ lam (signed_norm_bounded x M hM)) as hb.
    fold EZ W in hb.
    (* [Σ (2 M ‖x_k‖)² / 8 = M² Σ ‖x_k‖² / 2]. *)
    assert (es : lam * lam * sum_fin m (fun k => 2 * M * nrm (x k) * (2 * M * nrm (x k))) / 8
                 = lam * lam * (M * M * S2) / 2).
    { assert (ek : forall k, 2 * M * nrm (x k) * (2 * M * nrm (x k))
                             = 4 * (M * M) * dot (x k) (x k)).
      { intro k. rewrite <- (sqrt_sqrt (dot (x k) (x k)) (dot_self_nonneg _)).
        rewrite (inner_norm_at dot (x k)). ring_paths. }
      rewrite (sum_fin_ext m _ _ ek), <- sum_fin_mult_l.
      field_paths. split; apply Rlt_Req_neq';
        first [exact Rlt_0_2
              | exact (Rmult_lt_0_compat _ _ Rlt_0_2 (Rmult_lt_0_compat _ _ Rlt_0_2 Rlt_0_2))]. }
    rewrite es in hb.
    (* [W ≥ e^{E λ (Z - E Z)} = 1 > 0]. *)
    assert (hW : 0 < W).
    { refine (Rlt_le_trans _ _ _ (exp_pos (expect (sign_space m) (fun s => lam * (Z s - EZ)))) _).
      exact (exp_expect_le _). }
    refine (Rle_trans _ _ _ (ln_le _ _ (Rmult_lt_0_compat _ _ (exp_pos _) hW)
              (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ (exp_pos _)) hb)) _).
    rewrite (ln_mult _ _ (exp_pos _) (exp_pos _)), !ln_exp. exact (Rle_refl _).
  Qed.

  (** The end of the proof of Golowich, Rakhlin and Shamir's Theorem 1:
      eq. (9) with [D] layers gives
      [A ≤ M (√(2 ln 2 D) + 1) √(Σ ‖x_i‖²)]. *)
  Theorem grs_tail (D : nat) (hD : (0 < D)%nat) (M : R) (hM : 0 ≤ M) (A : R)
    (hA : forall lam, 0 < lam ->
       A ≤ (INR D * ln 2 + ln (expect (sign_space m) (fun s => exp (lam * (M * nrm (sp s))))))
           / lam)
    : A ≤ M * (sqrt (2 * ln 2 * INR D) + 1) * sqrt S2.
  Proof.
    set (EZ := expect (sign_space m) (fun s => M * nrm (sp s))).
    assert (hS : 0 ≤ S2) by (apply sum_fin_nonneg; intro i; exact (dot_self_nonneg _)).
    assert (hEZ : EZ ≤ M * sqrt S2).
    { unfold EZ. rewrite expect_scal. exact (Rmult_le_compat_l _ _ _ hM (expect_signed_norm x)). }
    assert (hln2 : 0 < ln 2).
    { rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 | linarith]. }
    assert (hL : 0 < ln 2 * INR D)
      by exact (Rmult_lt_0_compat _ _ hln2 (INR_lt 0 _ hD)).
    assert (hr0 : 0 ≤ M * sqrt S2) by exact (Rmult_le_pos _ _ hM (sqrt_pos _)).
    assert (hb : A - EZ ≤ M * sqrt S2 * sqrt (2 * (ln 2 * INR D))).
    { apply (bound_of_lam (A - EZ) (ln 2 * INR D) (M * sqrt S2) hL hr0).
      intros lam hl.
      pose proof (signed_norm_log_mgf M hM lam) as h2. fold EZ in h2.
      assert (h3 : A ≤ (INR D * ln 2 + (lam * EZ + lam * lam * (M * M * S2) / 2)) / lam).
      { refine (Rle_trans _ _ _ (hA lam hl) _).
        apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ hl)) |].
        apply Rplus_le_compat_l. exact h2. }
      assert (eS : M * sqrt S2 * (M * sqrt S2) = M * M * S2).
      { refine (_ @ ap (fun t => M * M * t) (sqrt_sqrt S2 hS)). ring_paths. }
      assert (e : (INR D * ln 2 + (lam * EZ + lam * lam * (M * M * S2) / 2)) / lam
                  = EZ + (ln 2 * INR D + lam * lam * (M * sqrt S2 * (M * sqrt S2)) / 2) / lam).
      { rewrite eS. field_paths.
        split; apply Rlt_Req_neq'; [exact hl | exact Rlt_0_2]. }
      rewrite e in h3. linarith. }
    assert (e2 : sqrt (2 * (ln 2 * INR D)) = sqrt (2 * ln 2 * INR D)) by (apply ap; ring_paths).
    rewrite e2 in hb.
    refine (Rle_rewrite_r (y := M * sqrt S2 * sqrt (2 * ln 2 * INR D) + M * sqrt S2) _ _);
      [ring_paths |].
    linarith.
  Qed.

End Tail.
