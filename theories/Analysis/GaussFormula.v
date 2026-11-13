(** Gauss's formula for [Γ] on [(0, ∞)]:
    [Γ x = lim nˣ n! / (x (x + 1) ⋯ (x + n))]. [rising x n] is the
    product [x (x + 1) ⋯ (x + n - 1)], so [Γ (x + n) = rising x n · Γ x]
    (Artin's (2.3)), and [gauss_seq x n] is the term under the limit.
    For [0 < x ≤ 1] and [n ≥ 1], log-convexity of [Γ] on the chords
    through [n + 1] gives [nˣ n! ≤ Γ (x + n + 1) ≤ (n + 1)ˣ n!], so
    [Γ x · n / (n + 1) ≤ gauss_seq x n ≤ Γ x] and the limit follows;
    [gauss_seq (x + 1) n = x · gauss_seq x n · n / (x + n + 1)] carries
    it to every [x > 0] ([gauss_formula]).

    Original. The statement is E. Artin, The Gamma Function (transl.
    M. Butler, 1964), eq. (2.7), p. 15, here on [(0, ∞)]
    ([Analysis/GammaNegative] gives it on the negative non-integers);
    (2.3) is on p. 12. The proof is Artin's (pp. 14–15): the
    difference quotients of [log Γ] about [n + 1] bound
    [Γ (x + n + 1)], whence [Γ x · n / (n + 1) ≤ gauss_seq x n ≤ Γ x]
    for [0 < x ≤ 1], and the recurrence of [gauss_seq] reaches every
    [x > 0]. Artin takes the quotients about [n] and has the factor
    [n / (x + n)] in place of [n / (n + 1)].

    Contents:
    1. The rising product
    2. Two bounds from log-convexity
    3. Gauss's sequence between them
    4. Gauss's formula

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Archimedean.
From Quince.Analysis Require Import Exp Ln Rpower TaylorPoly GammaReal LogConvexUnique
  ConvexFunction BohrMollerup Sequences LimitAlgebra LimitOrder.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** * 1. The rising product *)

(** [rising x n = x (x + 1) ⋯ (x + n - 1)]. *)
Fixpoint rising (x : R) (n : nat) : R :=
  match n with
  | O => 1
  | S k => rising x k * (x + INR k)
  end.

(** [1 · 2 = 2]. *)
Example rising_example : rising 1 2 = 1 + 1.
Proof. cbn. ring_paths. Qed.

Lemma rising_pos (x : R) (hx : 0 < x) (n : nat) : 0 < rising x n.
Proof.
  induction n as [| k IH]; cbn [rising].
  - exact Rlt_0_1.
  - apply Rmult_lt_0_compat; [exact IH |]. pose proof (INR_nonneg k). linarith.
Qed.

Lemma rising_shift (x : R) (n : nat) : rising x (S n) = x * rising (x + 1) n.
Proof.
  induction n as [| k IH].
  - cbn. ring_paths.
  - change (rising x (S k) * (x + INR (S k)) = x * (rising (x + 1) k * (x + 1 + INR k))).
    rewrite IH. cbn [INR]. ring_paths.
Qed.

(** The term of Gauss's limit, [nˣ n! / (x (x + 1) ⋯ (x + n))]. *)
Definition gauss_seq (x : R) (n : nat) : R := Rpower (INR n) x * Rfact n / rising x (S n).

(** [1¹ · 1! / (1 · 2) = 1/2]. *)
Example gauss_seq_example : gauss_seq 1 1 = / (1 + 1).
Proof.
  unfold gauss_seq. cbn [rising INR]. rewrite Rplus_0_r, Rpower_base_1.
  unfold Rfact. cbn. field_paths. exact (Rlt_Req_neq' _ Rlt_0_2).
Qed.

Lemma le_of_ln_le (a b : R) (ha : 0 < a) (hb : 0 < b) (h : ln a ≤ ln b) : a ≤ b.
Proof. rewrite <- (exp_ln a ha), <- (exp_ln b hb). exact (exp_le _ _ h). Qed.

(** For [x ≤ 1], [(N / (N + 1)) (N + 1)ˣ ≤ Nˣ]: the logarithms differ
    by [(1 - x) (ln (N + 1) - ln N) ≥ 0]. *)
Lemma rpower_ratio (N x : R) (hN : 0 < N) (hx1 : x ≤ 1)
  : N / (N + 1) * Rpower (N + 1) x ≤ Rpower N x.
Proof.
  assert (hN1 : 0 < N + 1) by linarith.
  assert (hq : 0 < N / (N + 1)) by exact (Rmult_lt_0_compat _ _ hN (Rinv_pos _ hN1)).
  apply le_of_ln_le; [exact (Rmult_lt_0_compat _ _ hq (Rpower_pos _ _)) | exact (Rpower_pos _ _) |].
  rewrite (ln_mult _ _ hq (Rpower_pos _ _)), (ln_div _ _ hN hN1), !ln_Rpower.
  pose proof (ln_le N (N + 1) hN ltac:(linarith)) as l.
  pose proof (Rmult_le_pos (1 - x) (ln (N + 1) - ln N) ltac:(linarith) ltac:(linarith)) as p.
  assert (e : (1 - x) * (ln (N + 1) - ln N) = ln (N + 1) - ln N - (x * ln (N + 1) - x * ln N))
    by ring_paths.
  rewrite e in p. linarith.
Qed.

Section Gauss.

  Context `{ExcludedMiddle}.

  (** Artin's (2.3): [Γ (x + n) = x (x + 1) ⋯ (x + n - 1) Γ x]. *)
  Lemma gamma_ext_rising (x : R) (hx : 0 < x) (n : nat)
    : gamma_ext (x + INR n) = rising x n * gamma_ext x.
  Proof.
    induction n as [| k IH].
    - cbn [rising INR]. rewrite Rplus_0_r. ring_paths.
    - assert (e : x + INR (S k) = (x + INR k) + 1) by (cbn [INR]; ring_paths).
      pose proof (INR_nonneg k).
      rewrite e, (gamma_ext_succ (x + INR k) ltac:(linarith)), IH. cbn [rising]. ring_paths.
  Qed.

  Lemma gamma_ext_nat_succ (n : nat) : gamma_ext (INR n + 1) = Rfact n.
  Proof.
    pose proof (INR_nonneg n) as h.
    assert (hs : 0 < INR n + 1) by linarith.
    exact (gamma_ext_eq _ hs @ gamma_nat_succ n hs).
  Qed.

  (** * 2. Two bounds from log-convexity *)

  Let lg := fun y => ln (gamma_ext y).

  Let conv : IsConvexOn (fun x => Build_HProp (0 < x)) lg
    := ln_log_convex gamma_ext gamma_ext_pos gamma_ext_log_convex.

  Let rec : forall x : R, 0 < x -> lg (x + 1) = ln x + lg x
    := ln_recurrence gamma_ext gamma_ext_pos gamma_ext_succ.

  (** The chord on [[N, N + 1 + x]] lies above [N + 1]. *)
  Lemma gamma_ext_lower (N x : R) (hN : 0 < N) (hx : 0 < x)
    : Rpower N x * gamma_ext (N + 1) ≤ gamma_ext (N + 1 + x).
  Proof.
    assert (hx1 : 0 < 1 + x) by linarith.
    assert (hb : 0 < N + 1 + x) by linarith.
    assert (ha : 0 < N + 1) by linarith.
    apply le_of_ln_le;
      [exact (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (gamma_ext_pos _ ha))
      | exact (gamma_ext_pos _ hb) |].
    rewrite (ln_mult _ _ (Rpower_pos _ _) (gamma_ext_pos _ ha)), ln_Rpower.
    set (y := / (1 + x)).
    assert (ey : (1 + x) * y = 1) by (unfold y; field_paths; exact (Rlt_Req_neq' _ hx1)).
    assert (hy : 0 < y) by exact (Rinv_pos _ hx1).
    assert (hl0 : 0 ≤ x * y) by exact (Rmult_le_pos x y (Rlt_le_incl _ _ hx) (Rlt_le_incl _ _ hy)).
    assert (hl1 : x * y ≤ 1)
      by (assert (e : x * y = 1 - y) by (rewrite <- ey; ring_paths); linarith).
    pose proof (conv N (N + 1 + x) (x * y) hN hb hl0 hl1) as c.
    assert (e1 : x * y * N + (1 - x * y) * (N + 1 + x) = N + 1)
      by (assert (e : x * y * N + (1 - x * y) * (N + 1 + x)
                       = N + 1 + x - (1 + x) * y * x) by ring_paths;
          rewrite e, ey; ring_paths).
    cbn in c. rewrite e1 in c. change (lg (N + 1) ≤ x * y * lg N + (1 - x * y) * lg (N + 1 + x)) in c.
    rewrite (rec N hN) in c.
    pose proof (Rmult_le_compat_l (1 + x) _ _ ltac:(linarith) c) as c'.
    assert (e2 : (1 + x) * (x * y * lg N + (1 - x * y) * lg (N + 1 + x))
                 = x * lg N + lg (N + 1 + x))
      by (assert (e : (1 + x) * (x * y * lg N + (1 - x * y) * lg (N + 1 + x))
                      = ((1 + x) * y) * (x * lg N - x * lg (N + 1 + x)) + (1 + x) * lg (N + 1 + x))
            by ring_paths;
          rewrite e, ey; ring_paths).
    rewrite e2 in c'.
    assert (e3 : (1 + x) * (ln N + lg N) = ln N + lg N + x * ln N + x * lg N) by ring_paths.
    rewrite e3 in c'. pose proof (rec N hN) as r. unfold lg in c', r. rewrite r. linarith.
  Qed.

  (** The chord on [[N, N + 1]] lies above [N + x]. *)
  Lemma gamma_ext_upper (N x : R) (hN : 0 < N) (hx : 0 < x) (hx1 : x ≤ 1)
    : gamma_ext (N + x) ≤ Rpower N x * gamma_ext N.
  Proof.
    assert (ha : 0 < N + x) by linarith.
    apply le_of_ln_le;
      [exact (gamma_ext_pos _ ha)
      | exact (Rmult_lt_0_compat _ _ (Rpower_pos _ _) (gamma_ext_pos _ hN)) |].
    rewrite (ln_mult _ _ (Rpower_pos _ _) (gamma_ext_pos _ hN)), ln_Rpower.
    pose proof (log_convex_upper lg conv rec N x hN hx hx1) as u. unfold lg in u. linarith.
  Qed.

  (** * 3. Gauss's sequence between them *)

  Lemma gauss_seq_gamma (x : R) (hx : 0 < x) (k : nat)
    : gauss_seq x (S k)
      = Rpower (INR (S k)) x * gamma_ext (INR (S k) + 1) * gamma_ext x
        / gamma_ext (INR (S k) + 1 + x).
  Proof.
    assert (e : INR (S k) + 1 + x = x + INR (S (S k))) by (cbn [INR]; ring_paths).
    rewrite e, (gamma_ext_rising x hx), gamma_ext_nat_succ. unfold gauss_seq.
    field_paths. split.
    - exact (Rlt_Req_neq' _ (gamma_ext_pos x hx)).
    - exact (Rlt_Req_neq' _ (rising_pos x hx _)).
  Qed.

  Lemma gauss_seq_le (x : R) (hx : 0 < x) (k : nat) : gauss_seq x (S k) ≤ gamma_ext x.
  Proof.
    rewrite (gauss_seq_gamma x hx k).
    pose proof (INR_S_pos k) as hN.
    set (B := gamma_ext (INR (S k) + 1 + x)).
    assert (hB : 0 < B) by (apply gamma_ext_pos; linarith).
    pose proof (gamma_ext_lower (INR (S k)) x hN hx : _ ≤ B) as l.
    pose proof (gamma_ext_pos x hx) as hG.
    pose proof (Rmult_le_compat_r (gamma_ext x / B) _ _
                  (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hG (Rinv_pos _ hB))) l) as m.
    assert (e1 : Rpower (INR (S k)) x * gamma_ext (INR (S k) + 1) * (gamma_ext x / B)
                 = Rpower (INR (S k)) x * gamma_ext (INR (S k) + 1) * gamma_ext x / B)
      by ring_paths.
    assert (e2 : B * (gamma_ext x / B) = gamma_ext x)
      by (field_paths; exact (Rlt_Req_neq' _ hB)).
    rewrite e1, e2 in m. exact m.
  Qed.

  Lemma gauss_seq_ge (x : R) (hx : 0 < x) (hx1 : x ≤ 1) (k : nat)
    : gamma_ext x * (1 - / INR (S (S k))) ≤ gauss_seq x (S k).
  Proof.
    rewrite (gauss_seq_gamma x hx k).
    pose proof (INR_S_pos k) as hN.
    set (N := INR (S k)).
    assert (eN : INR (S (S k)) = N + 1) by (unfold N; cbn [INR]; ring_paths).
    rewrite eN.
    set (B := gamma_ext (N + 1 + x)).
    set (F := gamma_ext (N + 1)).
    set (G := gamma_ext x).
    change (0 < N) in hN.
    assert (hB : 0 < B) by (apply gamma_ext_pos; linarith).
    assert (hF : 0 < F) by (apply gamma_ext_pos; linarith).
    assert (hG : 0 < G) by exact (gamma_ext_pos _ hx).
    assert (hN1 : 0 < N + 1) by linarith.
    pose proof (gamma_ext_upper (N + 1) x hN1 hx hx1 : B ≤ _) as u.
    pose proof (rpower_ratio N x hN hx1) as r.
    (* [G (1 - 1/(N+1)) = G (N/(N+1)) ≤ G (N/(N+1)) (N+1)ˣ F / B ≤ Nˣ F G / B]. *)
    assert (e0 : G * (1 - / (N + 1)) = G * (N / (N + 1)))
      by (field_paths; exact (Rlt_Req_neq' _ hN1)).
    rewrite e0.
    assert (s1 : 1 ≤ Rpower (N + 1) x * F / B).
    { pose proof (Rmult_le_compat_r (/ B) _ _ (Rlt_le_incl _ _ (Rinv_pos _ hB)) u) as m.
      assert (e : B * / B = 1) by (field_paths; exact (Rlt_Req_neq' _ hB)).
      rewrite e in m. exact m. }
    pose proof (Rmult_le_compat_l (G * (N / (N + 1))) _ _
                  (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hG
                                 (Rmult_lt_0_compat _ _ hN (Rinv_pos _ hN1)))) s1) as m1.
    pose proof (Rmult_le_compat_r (F * G / B) _ _
                  (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hF hG)
                                 (Rinv_pos _ hB))) r) as m2.
    assert (e1 : G * (N / (N + 1)) * (Rpower (N + 1) x * F / B)
                 = N / (N + 1) * Rpower (N + 1) x * (F * G / B)) by ring_paths.
    assert (e2 : Rpower N x * (F * G / B) = Rpower N x * F * G / B) by ring_paths.
    assert (e3 : G * (N / (N + 1)) * 1 = G * (N / (N + 1))) by ring_paths.
    rewrite e1, e3 in m1. rewrite e2 in m2. exact (Rle_trans _ _ _ m1 m2).
  Qed.

  (** * 4. Gauss's formula *)

  Lemma gauss_formula_unit (x : R) (hx : 0 < x) (hx1 : x ≤ 1)
    : Un_cv (gauss_seq x) (gamma_ext x).
  Proof.
    apply Un_cv_unshift_S.
    refine (Un_cv_squeeze (fun k => gamma_ext x * (1 - / INR (S (S k)))) _
              (fun _ => gamma_ext x) _ _ (Un_cv_const _)
              (gauss_seq_ge x hx hx1) (gauss_seq_le x hx)).
    assert (e : gamma_ext x = gamma_ext x * (1 - 0)) by ring_paths.
    refine (transport (Un_cv _) e^ _).
    apply CV_scal, (CV_minus (fun _ => 1) _ 1 0 (Un_cv_const 1)).
    exact (Un_cv_shift_S _ _ Un_cv_inv_INR).
  Qed.

  Lemma gauss_seq_succ (x : R) (hx : 0 < x) (k : nat)
    : gauss_seq (x + 1) (S k)
      = x * gauss_seq x (S k) * (INR (S k) / (x + INR (S k) + 1)).
  Proof.
    pose proof (INR_S_pos k) as hN.
    unfold gauss_seq.
    rewrite (rising_shift x (S k)).
    change (rising (x + 1) (S (S k))) with (rising (x + 1) (S k) * (x + 1 + INR (S k))).
    rewrite (Rpower_plus x 1), (Rpower_1 _ hN).
    pose proof (rising_pos (x + 1) ltac:(linarith) (S k)) as hr.
    assert (hD : 0 < x + INR (S k) + 1) by linarith.
    field_paths. repeat split; apply Rlt_Req_neq'; assumption.
  Qed.

  (** [n / (x + n + 1) → 1]: it lies between [1 - (x + 1) / n] and [1]. *)
  Lemma cv_ratio (x : R) (hx : 0 < x)
    : Un_cv (fun k => INR (S k) / (x + INR (S k) + 1)) 1.
  Proof.
    refine (Un_cv_squeeze (fun k => 1 - (x + 1) * / INR (S k)) _ (fun _ => 1) _ _
              (Un_cv_const 1) _ _).
    - assert (e : (1 : R) = 1 - (x + 1) * 0) by ring_paths.
      refine (transport (Un_cv _) e^ _).
      exact (CV_minus (fun _ => 1) _ 1 _ (Un_cv_const 1) (CV_scal _ _ _ Un_cv_inv_INR)).
    - intro k. pose proof (INR_S_pos k) as hN.
      assert (hD : 0 < x + INR (S k) + 1) by linarith.
      assert (e : INR (S k) / (x + INR (S k) + 1) = 1 - (x + 1) * / (x + INR (S k) + 1))
        by (field_paths; exact (Rlt_Req_neq' _ hD)).
      rewrite e.
      pose proof (Rinv_le_contravar (INR (S k)) (x + INR (S k) + 1) hN ltac:(linarith)) as l.
      pose proof (Rmult_le_compat_l (x + 1) _ _ ltac:(linarith) l). linarith.
    - intro k. pose proof (INR_S_pos k) as hN.
      assert (hD : 0 < x + INR (S k) + 1) by linarith.
      pose proof (Rmult_le_compat_r (/ (x + INR (S k) + 1)) (INR (S k)) (x + INR (S k) + 1)
                    (Rlt_le_incl _ _ (Rinv_pos _ hD)) ltac:(linarith)) as m.
      assert (e : (x + INR (S k) + 1) * / (x + INR (S k) + 1) = 1)
        by (field_paths; exact (Rlt_Req_neq' _ hD)).
      rewrite e in m. exact m.
  Qed.

  Lemma gauss_formula_succ (x : R) (hx : 0 < x) (c : Un_cv (gauss_seq x) (gamma_ext x))
    : Un_cv (gauss_seq (x + 1)) (gamma_ext (x + 1)).
  Proof.
    apply Un_cv_unshift_S.
    refine (Un_cv_ext _ _ _ (fun k => (gauss_seq_succ x hx k)^) _).
    rewrite (gamma_ext_succ x hx).
    assert (e : x * gamma_ext x = x * gamma_ext x * 1) by ring_paths.
    refine (transport (Un_cv _) e^ _).
    exact (CV_mult _ _ _ _ (CV_scal x _ _ (Un_cv_shift_S _ _ c)) (cv_ratio x hx)).
  Qed.

  Lemma gauss_formula_bounded (m : nat)
    : forall x : R, 0 < x -> x ≤ INR m + 1 -> Un_cv (gauss_seq x) (gamma_ext x).
  Proof.
    induction m as [| m IH]; intros x hx hm.
    - cbn [INR] in hm. exact (gauss_formula_unit x hx ltac:(linarith)).
    - destruct (Rle_lt_dec x 1) as [l | g].
      + exact (gauss_formula_unit x hx l).
      + assert (e : x = (x - 1) + 1) by ring_paths.
        rewrite e. apply (gauss_formula_succ (x - 1) ltac:(linarith)).
        apply IH; [linarith |]. cbn [INR] in hm. linarith.
  Qed.

  (** Artin's (2.7) on [(0, ∞)]. *)
  Theorem gauss_formula `{Funext} (x : R) (hx : 0 < x) : Un_cv (gauss_seq x) (gamma x hx).
  Proof.
    rewrite <- (gamma_ext_eq x hx).
    refine (Trunc_rec _ (archimedes x)). intros [m hm].
    exact (gauss_formula_bounded m x hx ltac:(linarith)).
  Qed.

End Gauss.
