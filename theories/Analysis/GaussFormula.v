(** Gauss's formula for [Γ] on [(0, ∞)]:
    [Γ x = lim nˣ n! / (x (x + 1) ⋯ (x + n))]. [gauss_seq x n] is the
    term under the limit, with [Analysis/RisingProduct]'s [rising] for
    the denominator. For [0 < x ≤ 1] and [n ≥ 1], the bounds of
    [Analysis/GammaChordBounds], from log-convexity of [Γ] on the chords
    through [n + 1], give [nˣ n! ≤ Γ (x + n + 1) ≤ (n + 1)ˣ n!], so
    [Γ x · n / (n + 1) ≤ gauss_seq x n ≤ Γ x] and the limit follows;
    [gauss_seq (x + 1) n = x · gauss_seq x n · n / (x + n + 1)] carries
    it to every [x > 0] ([gauss_formula]).

    Original. The statement is E. Artin, The Gamma Function (transl.
    M. Butler, 1964), eq. (2.7), p. 15, here on [(0, ∞)]
    ([Analysis/GaussFormulaAll] gives it on the negative non-integers).
    The proof is Artin's (pp. 14–15): the
    difference quotients of [log Γ] about [n + 1] bound
    [Γ (x + n + 1)], whence [Γ x · n / (n + 1) ≤ gauss_seq x n ≤ Γ x]
    for [0 < x ≤ 1], and the recurrence of [gauss_seq] reaches every
    [x > 0]. Artin takes the quotients about [n] and has the factor
    [n / (x + n)] in place of [n / (n + 1)].

    Contents:
    1. Gauss's sequence between the bounds
    2. Gauss's formula

    Layer: Analysis.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Archimedean.
From Quince.Analysis Require Import Exp Ln Rpower TaylorPoly GammaReal LogConvexUnique
  ConvexFunction BohrMollerup RisingProduct GammaChordBounds Sequences LimitAlgebra LimitOrder.
From Quince.Numbers Require Import Linarith.

Local Open Scope hierarchy_scope.

(** The term of Gauss's limit, [nˣ n! / (x (x + 1) ⋯ (x + n))]. *)
Definition gauss_seq `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (n : nat) : R := Rpower (INR n) x * Rfact n / rising x (S n).

(** [1¹ · 1! / (1 · 2) = 1/2]. *)
Example gauss_seq_example `{lem : ExcludedMiddle} `{ua : Univalence} : gauss_seq 1 1 = / (1 + 1).
Proof.
  unfold gauss_seq. cbn [rising INR]. rewrite Rplus_0_r, Rpower_base_1.
  unfold Rfact. cbn. cfield_paths. exact (Rlt_neq _ Rlt_0_2).
Qed.

(** For [x ≤ 1], [(N / (N + 1)) (N + 1)ˣ ≤ Nˣ]: the logarithms differ
    by [(1 - x) (ln (N + 1) - ln N) ≥ 0]. *)
Lemma rpower_ratio `{lem : ExcludedMiddle} `{ua : Univalence} (N x : R) (hN : 0 < N) (hx1 : x ≤ 1)
  : N / (N + 1) * Rpower (N + 1) x ≤ Rpower N x.
Proof.
  assert (hN1 : 0 < N + 1) by linarith.
  assert (hq : 0 < N / (N + 1)) by exact (Rmult_lt_0_compat _ _ hN (Rinv_pos _ hN1)).
  apply ln_le_inv; [exact (Rmult_lt_0_compat _ _ hq (Rpower_pos _ _)) | exact (Rpower_pos _ _) |].
  rewrite (ln_mult _ _ hq (Rpower_pos _ _)), (ln_div _ _ hN hN1), !ln_Rpower.
  pose proof (ln_le N (N + 1) hN ltac:(linarith)) as l.
  pose proof (Rmult_le_pos (1 - x) (ln (N + 1) - ln N) ltac:(linarith) ltac:(linarith)) as p.
  assert (e : (1 - x) * (ln (N + 1) - ln N) = ln (N + 1) - ln N - (x * ln (N + 1) - x * ln N))
    by cring_paths.
  rewrite e in p. linarith.
Qed.

Section Gauss.

  (** * 1. Gauss's sequence between the bounds *)

  Lemma gauss_seq_gamma `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x) (k : nat)
    : gauss_seq x (S k)
      = Rpower (INR (S k)) x * gamma_ext (INR (S k) + 1) * gamma_ext x
        / gamma_ext (INR (S k) + 1 + x).
  Proof.
    assert (e : INR (S k) + 1 + x = x + INR (S (S k))) by (cbn [INR]; cring_paths).
    rewrite e, (gamma_ext_rising x hx), gamma_ext_nat_succ. unfold gauss_seq.
    cfield_paths. split.
    - exact (Rlt_neq _ (rising_pos x hx _)).
    - exact (Rlt_neq _ (gamma_ext_pos x hx)).
  Qed.

  Lemma gauss_seq_le `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) (k : nat) : gauss_seq x (S k) ≤ gamma_ext x.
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
      by cring_paths.
    assert (e2 : B * (gamma_ext x / B) = gamma_ext x)
      by (cfield_paths; exact (Rlt_neq _ hB)).
    rewrite e1, e2 in m. exact m.
  Qed.

  Lemma gauss_seq_ge `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) (hx1 : x ≤ 1) (k : nat)
    : gamma_ext x * (1 - / INR (S (S k))) ≤ gauss_seq x (S k).
  Proof.
    rewrite (gauss_seq_gamma x hx k).
    pose proof (INR_S_pos k) as hN.
    set (N := INR (S k)).
    assert (eN : INR (S (S k)) = N + 1) by (unfold N; cbn [INR]; cring_paths).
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
      by (cfield_paths; exact (Rlt_neq _ hN1)).
    rewrite e0.
    assert (s1 : 1 ≤ Rpower (N + 1) x * F / B).
    { pose proof (Rmult_le_compat_r (/ B) _ _ (Rlt_le_incl _ _ (Rinv_pos _ hB)) u) as m.
      assert (e : B * / B = 1) by (cfield_paths; exact (Rlt_neq _ hB)).
      rewrite e in m. exact m. }
    pose proof (Rmult_le_compat_l (G * (N / (N + 1))) _ _
                  (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ hG
                                 (Rmult_lt_0_compat _ _ hN (Rinv_pos _ hN1)))) s1) as m1.
    pose proof (Rmult_le_compat_r (F * G / B) _ _
                  (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (Rmult_lt_0_compat _ _ hF hG)
                                 (Rinv_pos _ hB))) r) as m2.
    assert (e1 : G * (N / (N + 1)) * (Rpower (N + 1) x * F / B)
                 = N / (N + 1) * Rpower (N + 1) x * (F * G / B)) by cring_paths.
    assert (e2 : Rpower N x * (F * G / B) = Rpower N x * F * G / B) by cring_paths.
    assert (e3 : G * (N / (N + 1)) * 1 = G * (N / (N + 1))) by cring_paths.
    rewrite e1, e3 in m1. rewrite e2 in m2. exact (Rle_trans _ _ _ m1 m2).
  Qed.

  (** * 2. Gauss's formula *)

  Lemma gauss_formula_unit `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) (hx1 : x ≤ 1)
    : Un_cv (gauss_seq x) (gamma_ext x).
  Proof.
    apply Un_cv_unshift_S.
    refine (Un_cv_squeeze (fun k => gamma_ext x * (1 - / INR (S (S k)))) _
              (fun _ => gamma_ext x) _ _ (Un_cv_const _)
              (gauss_seq_ge x hx hx1) (gauss_seq_le x hx)).
    assert (e : gamma_ext x = gamma_ext x * (1 - 0)) by cring_paths.
    refine (transport (Un_cv _) e^ _).
    apply CV_scal, (CV_minus (fun _ => 1) _ 1 0 (Un_cv_const 1)).
    exact (Un_cv_shift_S _ _ Un_cv_inv_INR).
  Qed.

  Lemma gauss_seq_succ `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x) (k : nat)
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
    cfield_paths. repeat split; apply Rlt_neq; first [assumption | linarith].
  Qed.

  (** [n / (x + n + 1) → 1]: it lies between [1 - (x + 1) / n] and [1]. *)
  Lemma cv_ratio `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (hx : 0 < x)
    : Un_cv (fun k => INR (S k) / (x + INR (S k) + 1)) 1.
  Proof.
    refine (Un_cv_squeeze (fun k => 1 - (x + 1) * / INR (S k)) _ (fun _ => 1) _ _
              (Un_cv_const 1) _ _).
    - assert (e : (1 : R) = 1 - (x + 1) * 0) by cring_paths.
      refine (transport (Un_cv _) e^ _).
      exact (CV_minus (fun _ => 1) _ 1 _ (Un_cv_const 1) (CV_scal _ _ _ Un_cv_inv_INR)).
    - intro k. pose proof (INR_S_pos k) as hN.
      assert (hD : 0 < x + INR (S k) + 1) by linarith.
      assert (e : INR (S k) / (x + INR (S k) + 1) = 1 - (x + 1) * / (x + INR (S k) + 1))
        by (cfield_paths; exact (Rlt_neq _ hD)).
      rewrite e.
      pose proof (Rinv_le_contravar (INR (S k)) (x + INR (S k) + 1) hN ltac:(linarith)) as l.
      pose proof (Rmult_le_compat_l (x + 1) _ _ ltac:(linarith) l). linarith.
    - intro k. pose proof (INR_S_pos k) as hN.
      assert (hD : 0 < x + INR (S k) + 1) by linarith.
      pose proof (Rmult_le_compat_r (/ (x + INR (S k) + 1)) (INR (S k)) (x + INR (S k) + 1)
                    (Rlt_le_incl _ _ (Rinv_pos _ hD)) ltac:(linarith)) as m.
      assert (e : (x + INR (S k) + 1) * / (x + INR (S k) + 1) = 1)
        by (cfield_paths; exact (Rlt_neq _ hD)).
      rewrite e in m. exact m.
  Qed.

  Lemma gauss_formula_succ `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) (hx : 0 < x) (c : Un_cv (gauss_seq x) (gamma_ext x))
    : Un_cv (gauss_seq (x + 1)) (gamma_ext (x + 1)).
  Proof.
    apply Un_cv_unshift_S.
    refine (Un_cv_ext _ _ _ (fun k => (gauss_seq_succ x hx k)^) _).
    rewrite (gamma_ext_succ x hx).
    assert (e : x * gamma_ext x = x * gamma_ext x * 1) by cring_paths.
    refine (transport (Un_cv _) e^ _).
    exact (CV_mult _ _ _ _ (CV_scal x _ _ (Un_cv_shift_S _ _ c)) (cv_ratio x hx)).
  Qed.

  Lemma gauss_formula_bounded `{lem : ExcludedMiddle} `{ua : Univalence} (m : nat)
    : forall x : R, 0 < x -> x ≤ INR m + 1 -> Un_cv (gauss_seq x) (gamma_ext x).
  Proof.
    induction m as [| m IH]; intros x hx hm.
    - cbn [INR] in hm. exact (gauss_formula_unit x hx ltac:(linarith)).
    - destruct (Rle_lt_dec x 1) as [l | g].
      + exact (gauss_formula_unit x hx l).
      + assert (e : x = (x - 1) + 1) by cring_paths.
        rewrite e. apply (gauss_formula_succ (x - 1) ltac:(linarith)).
        apply IH; [linarith |]. cbn [INR] in hm. linarith.
  Qed.

  (** Artin's (2.7) on [(0, ∞)]. *)
  Theorem gauss_formula `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (x : R) (hx : 0 < x) : Un_cv (gauss_seq x) (gamma x hx).
  Proof.
    rewrite <- (gamma_ext_eq x hx).
    refine (Trunc_rec _ (archimedes x)). intros [m hm].
    exact (gauss_formula_bounded m x hx ltac:(linarith)).
  Qed.

End Gauss.
