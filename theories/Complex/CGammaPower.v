(** The complex power [tˢ] of a real [t] (GammaComplex's [Rpower_C]) as
    an exponential, and the bounds that differentiate [Γ] under the
    integral sign. [tˢ = e^(s ln t)] ([Rpower_C_Cexp]), so
    [t^(s+h) = tˢ tʰ] ([Rpower_C_plus]), [|tˢ| = t^(Re s)]
    ([Cmod_Rpower_C]) and [d/ds tˢ = ln t · tˢ]
    ([C_derivable_pt_lim_Rpower_C]). For every complex [w],
    [|eʷ − 1 − w| ≤ |w|² e^|w|] ([Cexp_remainder_le]): [eʷ − 1 − w] is
    the exponential series from its third term, whose [k]-th term has
    modulus at most [|w|² |w|ᵏ / k!], and a complex series dominated in
    modulus by a convergent real series has sum of modulus at most the
    real sum ([C_infinite_sum_Cmod_le]). At [w = h ln t] this gives
    [|tʰ − 1 − h ln t| ≤ |h|² (ln t)² (t^|h| + t^(−|h|))]
    ([Rpower_C_increment_le]). Last, [|ln t| ≤ t^(−e) / e] on [(0, 1]]
    for [e > 0] ([ln_abs_le_Rpower]) and [|ln t| ≤ t] for [t ≥ 1]
    ([ln_abs_le_self]).

    Original, no source: lemmas 1 to 8 of the route in
    docs/hints/05-analysis.md, "The Gamma function (b4b)" (route A),
    block 1. Lemma 5 is proved for every [w] with the constant [1], and
    lemma 6 needs no hypothesis on [t], since [Rpower_C] and [Rpower] are
    defined through [ln] at every [t]. Each statement takes
    [ExcludedMiddle] and [Univalence] itself, as the Dedekind-cut reals'
    structure needs (owner, 2026-11-18: per theorem); [sum_f_R0_shift]
    takes only [Univalence].

    Contents:
    1. The complex power as an exponential
    2. Series: shifts and a modulus bound
    3. The exponential's remainder
    4. The logarithm against powers

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Sum Pow Ring.
From Quince.Analysis Require Import Exp ExpSeries Ln Rpower TrigSeries TrigIdentities Sequences
  Series LimitAlgebra Complex ComplexModulus ComplexSeries ComplexPowerSeries ComplexExp
  GammaComplex TaylorPoly.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import ClosedLimit.
From Quince.Complex Require Import CExpAdd CDerivative CPowerDerivative CPowerRemainder.

Local Open Scope hierarchy_scope.

(** * 1. The complex power as an exponential *)

(** Lemma 1: [tˢ = e^(s ln t)]. *)
Lemma Rpower_C_Cexp `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) (s : C) : Rpower_C t s = Cexp (s * C_of_R (ln t)).
Proof.
  rewrite Cexp_Re_Im. apply path_C; cbn.
  all: assert (e1 : Re s * ln t - Im s * 0 = Re s * ln t) by cring_paths;
    assert (e2 : Re s * 0 + Im s * ln t = Im s * ln t) by cring_paths;
    rewrite e1, e2, <- exp_is_series, <- Rpower_unfold; cring_paths.
Qed.

(** Lemma 2: [t^(s+h) = tˢ tʰ]. *)
Lemma Rpower_C_plus `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) (s h : C) : Rpower_C t (s + h) = Rpower_C t s * Rpower_C t h.
Proof. rewrite !Rpower_C_Cexp, <- Cexp_add. apply ap. cring_paths. Qed.

Example Rpower_C_zero `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : Rpower_C t 0 = 1.
Proof.
  apply path_C; cbn.
  - assert (e : 0 * ln t = 0) by cring_paths. rewrite e, cos_0. unfold Rpower. rewrite e, exp_0.
    cring_paths.
  - assert (e : 0 * ln t = 0) by cring_paths. rewrite e, sin_0. cring_paths.
Qed.

(** Lemma 3: [|tˢ| = t^(Re s)]. *)
Lemma Cmod_Rpower_C `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) (s : C) : Cmod (Rpower_C t s) = Rpower t (Re s).
Proof.
  assert (e : Rpower_C t s
              = C_of_R (Rpower t (Re s)) * Build_C (cos (Im s * ln t)) (sin (Im s * ln t))).
  { apply path_C; cbn; cring_paths. }
  rewrite e, Cmod_mult, Cmod_C_of_R, Rabs_pos_eq by exact (inl (Rpower_pos _ _)).
  assert (n : C_norm_sq (Build_C (cos (Im s * ln t)) (sin (Im s * ln t))) = 1).
  { unfold C_norm_sq; cbn. pose proof (sin2_cos2 (Im s * ln t)) as q. rewrite <- q.
    cring_paths. }
  unfold Cmod. rewrite n, Sqrt.sqrt_1. cring_paths.
Qed.

(** Lemma 4: [d/ds tˢ = ln t · tˢ]. *)
Lemma C_derivable_pt_lim_Rpower_C `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) (s : C)
  : C_derivable_pt_lim (fun w => Rpower_C t w) s (C_of_R (ln t) * Rpower_C t s).
Proof.
  assert (ef : (fun w => Rpower_C t w) = (fun w => Cexp (w * C_of_R (ln t)))).
  { apply path_forall; intros w. apply Rpower_C_Cexp. }
  pose proof (C_derivable_pt_lim_comp (fun w => w * C_of_R (ln t)) Cexp s _ _
    (C_derivable_pt_lim_mult idmap (fun _ => C_of_R (ln t)) s _ _
      (C_derivable_pt_lim_id s) (C_derivable_pt_lim_const _ s))
    (C_derivable_pt_lim_Cexp _)) as d.
  rewrite ef, Rpower_C_Cexp.
  assert (e : Cexp (s * C_of_R (ln t)) * (1 * C_of_R (ln t) + s * 0)
              = C_of_R (ln t) * Cexp (s * C_of_R (ln t))) by cring_paths.
  cbn in d. rewrite e in d. exact d.
Qed.

(** * 2. Series: shifts and a modulus bound *)

Lemma sum_f_R0_shift `{ua : Univalence} (f : nat -> R) (n : nat)
  : sum_f_R0 (fun k => f (S k)) n = sum_f_R0 f (S n) - f 0%nat.
Proof.
  induction n as [|n IH].
  - rewrite tech5. cbn. cring_paths.
  - rewrite tech5, IH, (tech5 f (S n)). cring_paths.
Qed.

(** Dropping the first term of a convergent series. *)
Lemma infinite_sum_shift `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (l : R)
  (hf : infinite_sum f l) : infinite_sum (fun k => f (S k)) (l - f 0%nat).
Proof.
  unfold infinite_sum.
  pose proof (CV_minus _ _ _ _ (Un_cv_shift_S _ _ hf) (Un_cv_const (f 0%nat))) as c.
  refine (transport (fun u => Un_cv u _) _ c). apply path_forall; intros n. cbn beta.
  symmetry. apply sum_f_R0_shift.
Qed.

Lemma C_infinite_sum_shift `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> C) (l : C)
  (hf : C_infinite_sum f l) : C_infinite_sum (fun k => f (S k)) (l - f 0%nat).
Proof.
  apply C_infinite_sum_of_parts.
  - exact (infinite_sum_shift _ _ (C_infinite_sum_Re _ _ hf)).
  - exact (infinite_sum_shift _ _ (C_infinite_sum_Im _ _ hf)).
Qed.

Lemma C_infinite_sum_scal `{lem : ExcludedMiddle} `{ua : Univalence} (c : C) (f : nat -> C) (l : C)
  (hf : C_infinite_sum f l) : C_infinite_sum (fun k => c * f k) (c * l).
Proof.
  pose proof (C_infinite_sum_Re _ _ hf) as hr. pose proof (C_infinite_sum_Im _ _ hf) as hi.
  apply C_infinite_sum_of_parts; cbn.
  - exact (infinite_sum_minus _ _ _ _ (infinite_sum_scal (Re c) _ _ hr)
             (infinite_sum_scal (Im c) _ _ hi)).
  - exact (infinite_sum_plus _ _ _ _ (infinite_sum_scal (Re c) _ _ hi)
             (infinite_sum_scal (Im c) _ _ hr)).
Qed.

(** A complex series dominated termwise in modulus by a convergent real
    series has sum of modulus at most the real sum: rotate by [conj l],
    so that the real part of the rotated sum is [|l|²]. *)
Lemma C_infinite_sum_Cmod_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> C) (g : nat -> R) (l : C) (L : R)
  (hfg : forall k, Cmod (f k) ≤ g k) (hf : C_infinite_sum f l) (hg : infinite_sum g L)
  : Cmod l ≤ L.
Proof.
  pose proof (C_infinite_sum_Re _ _ (C_infinite_sum_scal (Cconj l) _ _ hf)) as hr.
  assert (hb : forall k, Re (Cconj l * f k) ≤ Cmod l * g k).
  { intros k. refine (Rle_trans _ _ _ (Rle_trans _ _ _ (Rle_abs _) (Rabs_Re_le _)) _).
    rewrite Cmod_mult, Cmod_conj. apply Rmult_le_compat_l; [apply Cmod_nonneg | apply hfg]. }
  pose proof (infinite_sum_le _ _ _ _ hb hr (infinite_sum_scal (Cmod l) _ _ hg)) as q.
  assert (e : Re (Cconj l * l) = Cmod l * Cmod l).
  { rewrite Cmod_sq. unfold C_norm_sq. cbn. cring_paths. }
  rewrite e in q.
  destruct (Cmod_nonneg l) as [p | p].
  - exact (Rmult_le_reg_l _ _ _ p q).
  - rewrite <- p. refine (infinite_sum_nonneg _ _ _ hg). intros k.
    exact (Rle_trans _ _ _ (Cmod_nonneg _) (hfg k)).
Qed.

(** * 3. The exponential's remainder *)

(** The [k]-th term of the exponential series at [w] has modulus the
    [k]-th term at [|w|]. *)
Lemma Cmod_Cexp_term `{lem : ExcludedMiddle} `{ua : Univalence}
  (w : C) (k : nat) : Cmod (Cexp_term w k) = exp_term (Cmod w) k.
Proof.
  unfold Cexp_term. rewrite Cmod_ps_term, exp_term_unfold. unfold Cexp_coef.
  rewrite Cmod_C_of_R. unfold exp_coef.
  assert (p : 0 < / Rfact k) by exact (Rinv_pos _ (Rfact_pos k)).
  rewrite (Rabs_pos_eq (/ Rfact k)) by exact (inl p).
  apply Rabs_pos_eq; apply Rmult_le_pos; [exact (inl p) | apply pow_le, Cmod_nonneg].
Qed.

Lemma Cexp_term_1 `{lem : ExcludedMiddle} `{ua : Univalence} (w : C) : Cexp_term w 1 = w.
Proof.
  pose proof (Cexp_term_S w 0) as e. rewrite Cexp_term_0, C_of_R_INR_1 in e.
  refine ((_ : Cexp_term w 1 = 1 * Cexp_term w 1) @ e @ _); cring_paths.
Qed.

(** [rᵏ⁺² / (k + 2)! ≤ r² rᵏ / k!] for [r ≥ 0]. *)
Lemma exp_term_SS_le `{lem : ExcludedMiddle} `{ua : Univalence} (r : R) (hr : 0 ≤ r) (k : nat)
  : exp_term r (S (S k)) ≤ r * r * exp_term r k.
Proof.
  rewrite !exp_term_S.
  assert (h0 : 0 ≤ exp_term r k).
  { rewrite exp_term_unfold.
    apply Rmult_le_pos; [exact (inl (Rinv_pos _ (Rfact_pos k))) | apply pow_le, hr]. }
  pose proof (Rinv_INR_S_le_1 k) as a1. pose proof (Rinv_INR_S_le_1 (S k)) as a2.
  assert (p : forall n, 0 ≤ / INR (S n)).
  { intros n. apply inl, Rinv_pos. change (INR (S n)) with (1 + INR n).
    pose proof (INR_nonneg n). linarith. }
  assert (hB : / INR (S k) * / INR (S (S k)) ≤ 1).
  { refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (p k) a2) _).
    assert (e2 : / INR (S k) * 1 = / INR (S k)) by cring_paths. rewrite e2. exact a1. }
  assert (hA : 0 ≤ exp_term r k * r * r)
    by (apply Rmult_le_pos; [apply Rmult_le_pos|]; assumption).
  pose proof (Rmult_le_compat_l _ _ _ hA hB) as q.
  assert (e : exp_term r k * (r / INR (S k)) * (r / INR (S (S k)))
              = exp_term r k * r * r * (/ INR (S k) * / INR (S (S k)))) by cring_paths.
  rewrite e. refine (Rle_trans _ _ _ q _). apply inr. cring_paths.
Qed.

(** Lemma 5: [|eʷ − 1 − w| ≤ |w|² e^|w|] for every [w]. *)
Lemma Cexp_remainder_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (w : C) : Cmod (Cexp w - 1 - w) ≤ Cmod w * Cmod w * exp (Cmod w).
Proof.
  pose proof (C_infinite_sum_shift _ _ (C_infinite_sum_shift _ _ (Cexp_sum w))) as h.
  cbn beta in h. rewrite Cexp_term_0, Cexp_term_1 in h.
  refine (C_infinite_sum_Cmod_le _ (fun k => Cmod w * Cmod w * exp_term (Cmod w) k) _ _ _ h _).
  - intros k. rewrite Cmod_Cexp_term. apply exp_term_SS_le, Cmod_nonneg.
  - rewrite exp_is_series. exact (infinite_sum_scal _ _ _ (exps_sum _)).
Qed.

(** Lemma 6: lemma 5 at [w = h ln t], with [e^(|h| |ln t|)] at most
    [t^|h| + t^(−|h|)]. *)
Lemma Rpower_C_increment_le `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) (h : C)
  : Cmod (Rpower_C t h - 1 - h * C_of_R (ln t))
    ≤ Cmod h * Cmod h * (ln t * ln t * (Rpower t (Cmod h) + Rpower t (- Cmod h))).
Proof.
  rewrite Rpower_C_Cexp. refine (Rle_trans _ _ _ (Cexp_remainder_le _) _).
  rewrite Cmod_mult, Cmod_C_of_R.
  assert (hexp : exp (Cmod h * Rabs (ln t)) ≤ Rpower t (Cmod h) + Rpower t (- Cmod h)).
  { pose proof (Rpower_pos t (Cmod h)). pose proof (Rpower_pos t (- Cmod h)).
    destruct (Rle_lt_dec 0 (ln t)) as [p | p].
    - rewrite (Rabs_pos_eq _ p), <- Rpower_unfold. linarith.
    - rewrite (Rabs_left _ p).
      assert (e : Cmod h * - ln t = - Cmod h * ln t) by cring_paths.
      rewrite e, <- Rpower_unfold. linarith. }
  assert (e : Cmod h * Rabs (ln t) * (Cmod h * Rabs (ln t)) = Cmod h * Cmod h * (ln t * ln t)).
  { rewrite <- (Rabs_square (ln t)). cring_paths. }
  rewrite e.
  assert (e2 : Cmod h * Cmod h * (ln t * ln t * (Rpower t (Cmod h) + Rpower t (- Cmod h)))
               = Cmod h * Cmod h * (ln t * ln t) * (Rpower t (Cmod h) + Rpower t (- Cmod h)))
    by cring_paths.
  rewrite e2. apply Rmult_le_compat_l; [|exact hexp].
  apply Rmult_le_pos; [apply Rmult_le_pos; apply Cmod_nonneg|].
  rewrite <- Rabs_square; apply Rmult_le_pos; apply Rabs_pos.
Qed.

(** * 4. The logarithm against powers *)

(** Lemma 7: [|ln t| ≤ t^(−e) / e] on [(0, 1]], from
    [ln x ≤ x − 1] at [x = t^(−e)]. *)
Lemma ln_abs_le_Rpower `{lem : ExcludedMiddle} `{ua : Univalence}
  (t e : R) (ht : 0 < t) (t1 : t ≤ 1) (he : 0 < e)
  : Rabs (ln t) ≤ / e * Rpower t (- e).
Proof.
  rewrite (Rabs_left1 _ (ln_le_0 t ht t1)).
  pose proof (Rpower_pos t (- e)) as px.
  pose proof (ln_le_sub1 _ px) as q. rewrite ln_Rpower in q.
  assert (q2 : e * - ln t ≤ Rpower t (- e)).
  { assert (e1 : e * - ln t = - e * ln t) by cring_paths. rewrite e1. linarith. }
  pose proof (Rmult_le_compat_l _ _ _ (inl (Rinv_pos _ he)) q2) as q3.
  assert (e2 : / e * (e * - ln t) = - ln t).
  { assert (n : e <> 0). { intros z. rewrite z in he. exact (Rlt_irrefl _ he). }
    transitivity (/ e * e * - ln t); [cring_paths|]. rewrite (Rinv_l_left e n).
    cring_paths. }
  rewrite e2 in q3. exact q3.
Qed.

(** Lemma 8: [|ln t| ≤ t] for [t ≥ 1]. *)
Lemma ln_abs_le_self `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) (t1 : 1 ≤ t) : Rabs (ln t) ≤ t.
Proof.
  assert (ht : 0 < t) by linarith.
  pose proof (ln_le 1 t Rlt_0_1 t1) as p. rewrite ln_1 in p.
  rewrite (Rabs_pos_eq _ p). pose proof (ln_le_sub1 t ht). linarith.
Qed.
