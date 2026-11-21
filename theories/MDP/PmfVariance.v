(** The variance of a real function under a finitely supported mass
    function, [E[(f - E f)²]], and the total variance of a list of such
    pairs. The variance is non-negative, equals [E[f²] - (E f)²] and so
    is at most [E[f²]]; it vanishes under return, is unchanged by adding
    a constant and scales by [c²] under multiplication by [c]. Under a
    map it is the variance of the composite, and under a bind it obeys
    the law of total variance, [Var = E[Var | a] + Var(E[· | a])]. The
    standard deviation moves by at most [D] when the function moves by at
    most [D], and the variances of a function bounded by [D] under two
    mass functions differ by at most the difference of the second moments
    plus [2D] times that of the means. The total
    variance of a list of mass functions and functions is the sum of the
    second moments less the sum of the squared means, at most the sum of
    the second moments.

    Re-proved from FormalML CertRL/pmf_monad ([variance], [variance_eq],
    [variance_le_expt_value_sqr], [total_variance], [list_sum_sqr_pos],
    [total_variance_eq_sum], [total_variance_le_expt_sqr]; the module
    names no author; IBM's FormalML project).
    Changes: restated: the total variance over one list of pairs of a
    mass function and a function, rather than two lists zipped; the
    variance under return, a shift, a scaling, a map and a bind (the
    law of total variance), and the comparisons of section 2, added
    (original).

    Contents:
    1. Variance
    2. Comparing variances
    3. Total variance

    Layer: MDP.

    Provenance: FormalML-MDP; module CertRL/pmf_monad (`variance`,
    `variance_eq`, `variance_le_expt_value_sqr`, `total_variance`,
    `list_sum_sqr_pos`, `total_variance_eq_sum`, `total_variance_le_expt_sqr`,
    lines 835-909 read); commit 8ee433dc802fca35f6bceb6dacb69d3c1315e886; 909
    upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Numbers Require Import Linarith.
From Quince.Reals Require Import Axioms Derived Inequalities Abs
  AbsTriangle.
From Quince.Analysis Require Import Sqrt.
From Quince.MDP Require Import Pmf PmfFunctor PmfExpectation.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Variance *)

Definition pmf_variance {A : Type} (p : Pmf A) (f : A -> R) : R
  := pmf_expect p (fun a => (f a - pmf_expect p f) * (f a - pmf_expect p f)).

Example pmf_variance_ret_compute `{ua : Univalence} (a : nat) (f : nat -> R)
  : pmf_variance (pmf_ret a) f = (f a - (f a * 1 + 0)) * (f a - (f a * 1 + 0)) * 1 + 0
  := idpath.

Section Variance.

  Lemma pmf_variance_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} (p : Pmf A) (f : A -> R) : 0 ≤ pmf_variance p f.
  Proof. apply pmf_expect_nonneg. intro a. exact (Rle_0_sqr _). Qed.

  Lemma pmf_variance_ext {A : Type} (p : Pmf A) (f g : A -> R) (h : forall a, f a = g a)
    : pmf_variance p f = pmf_variance p g.
  Proof.
    unfold pmf_variance. rewrite (pmf_expect_ext p f g h).
    apply pmf_expect_ext. intro a. rewrite h. reflexivity.
  Qed.

  Theorem pmf_variance_eq `{ua : Univalence} {A : Type} (p : Pmf A) (f : A -> R)
    : pmf_variance p f
      = pmf_expect p (fun a => f a * f a) - pmf_expect p f * pmf_expect p f.
  Proof.
    unfold pmf_variance. set (m := pmf_expect p f).
    rewrite (pmf_expect_ext p (fun a => (f a - m) * (f a - m))
               (fun a => f a * f a + (m * m - (m + m) * f a)) (fun a => ltac:(cbv beta; cring_paths))).
    rewrite pmf_expect_plus, pmf_expect_minus, pmf_expect_const, pmf_expect_scal.
    change (pmf_expect p f) with m. cring_paths.
  Qed.

  Corollary pmf_variance_le_second_moment `{lem : ExcludedMiddle} `{ua : Univalence}
      {A : Type} (p : Pmf A) (f : A -> R)
    : pmf_variance p f ≤ pmf_expect p (fun a => f a * f a).
  Proof.
    rewrite (pmf_variance_eq p). pose proof (Rle_0_sqr (pmf_expect p f)). linarith.
  Qed.

  Lemma pmf_variance_shift `{ua : Univalence} {A : Type} (p : Pmf A) (f : A -> R) (d : R)
    : pmf_variance p (fun a => f a + d) = pmf_variance p f.
  Proof.
    unfold pmf_variance. rewrite pmf_expect_plus, pmf_expect_const.
    apply pmf_expect_ext. intro a. cring_paths.
  Qed.

  Lemma pmf_variance_scal `{ua : Univalence} {A : Type} (p : Pmf A) (c : R) (f : A -> R)
    : pmf_variance p (fun a => c * f a) = c * c * pmf_variance p f.
  Proof.
    unfold pmf_variance. refine (_ @ (pmf_expect_scal p (c * c)
      (fun a => (f a - pmf_expect p f) * (f a - pmf_expect p f)))).
    apply pmf_expect_ext. intro a. rewrite pmf_expect_scal. cring_paths.
  Qed.

End Variance.

Theorem pmf_variance_ret `{ua : Univalence}
    {A : Type} (a : A) (f : A -> R) : pmf_variance (pmf_ret a) f = 0.
Proof. unfold pmf_variance. rewrite !pmf_expect_ret. cring_paths. Qed.

Theorem pmf_variance_map `{ua : Univalence} {A B : Type} (h : A -> B) (p : Pmf A) (f : B -> R)
  : pmf_variance (pmf_map h p) f = pmf_variance p (fun a => f (h a)).
Proof. unfold pmf_variance. rewrite !pmf_expect_map. reflexivity. Qed.

(** The law of total variance. *)
Theorem pmf_variance_bind `{ua : Univalence} {A B : Type} (p : Pmf A) (k : A -> Pmf B) (f : B -> R)
  : pmf_variance (pmf_bind p k) f
    = pmf_expect p (fun a => pmf_variance (k a) f)
      + pmf_variance p (fun a => pmf_expect (k a) f).
Proof.
  rewrite !pmf_variance_eq, !pmf_expect_bind.
  rewrite (pmf_expect_ext p (fun a => pmf_variance (k a) f)
    (fun a => pmf_expect (k a) (fun b => f b * f b) - pmf_expect (k a) f * pmf_expect (k a) f)
    (fun a => pmf_variance_eq (k a) f)).
  rewrite pmf_expect_minus. cring_paths.
Qed.

(** * 2. Comparing variances *)

(** The mean absolute deviation is at most the standard deviation. *)
Lemma pmf_expect_abs_dev_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} (p : Pmf A) (f : A -> R)
  : pmf_expect p (fun a => Rabs (f a - pmf_expect p f)) ≤ sqrt (pmf_variance p f).
Proof.
  set (m := pmf_expect p f).
  pose proof (pmf_variance_nonneg p (fun a => Rabs (f a - m))) as h.
  rewrite pmf_variance_eq in h.
  rewrite (pmf_expect_ext p (fun a => Rabs (f a - m) * Rabs (f a - m))
             (fun a => (f a - m) * (f a - m))
             (fun a => (Rabs_mult _ _)^ @ Rabs_pos_eq _ (Rle_0_sqr _))) in h.
  change (pmf_expect p (fun a => (f a - m) * (f a - m))) with (pmf_variance p f) in h.
  pose proof (pmf_expect_nonneg p _ (fun a => Rabs_pos (f a - m))) as h0.
  rewrite <- (sqrt_square _ h0). apply sqrt_le_mono; [exact (Rle_0_sqr _) | linarith].
Qed.

Theorem pmf_sd_triangle `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} (p : Pmf A) (f g : A -> R) (D : R) (hD : 0 ≤ D)
  (h : forall a, Rabs (f a - g a) ≤ D)
  : sqrt (pmf_variance p f) ≤ sqrt (pmf_variance p g) + D.
Proof.
  set (mg := pmf_expect p g). set (mh := pmf_expect p (fun a => f a - g a)).
  assert (ef : pmf_expect p f = mg + mh).
  { rewrite <- pmf_expect_plus. apply pmf_expect_ext. intro a. cring_paths. }
  assert (ev : pmf_variance p f
               = pmf_variance p g + pmf_variance p (fun a => f a - g a)
                 + 2 * pmf_expect p (fun a => (g a - mg) * (f a - g a))).
  { unfold pmf_variance at 1. rewrite ef.
    rewrite (pmf_expect_ext p (fun a => (f a - (mg + mh)) * (f a - (mg + mh)))
               (fun a => (g a - mg) * (g a - mg) + (f a - g a - mh) * (f a - g a - mh)
                         + 2 * ((g a - mg) * (f a - g a)) + - (2 * mh) * (g a - mg))
               (fun a => ltac:(cbv beta; cring_paths))).
    rewrite !pmf_expect_plus, !pmf_expect_scal, pmf_expect_minus, pmf_expect_const.
    change (pmf_expect p (fun a => (g a - mg) * (g a - mg))) with (pmf_variance p g).
    change (pmf_expect p (fun a => (f a - g a - mh) * (f a - g a - mh)))
      with (pmf_variance p (fun a => f a - g a)).
    change (pmf_expect p g) with mg. cring_paths. }
  set (sd := sqrt (pmf_variance p g)).
  assert (hsd : sd * sd = pmf_variance p g) by exact (sqrt_sqrt _ (pmf_variance_nonneg p g)).
  pose proof (sqrt_pos (pmf_variance p g)) as hsd0. change (0 ≤ sd) in hsd0.
  (** The cross term is at most [D] times the mean absolute deviation. *)
  assert (hc : pmf_expect p (fun a => (g a - mg) * (f a - g a)) ≤ D * sd).
  { refine (Rle_trans _ _ _ (Rle_abs _) _).
    refine (Rle_trans _ _ _ (pmf_expect_abs _ _) _).
    refine (Rle_trans _ _ _ (pmf_expect_le p _ (fun a => D * Rabs (g a - mg)) _) _).
    - intro a. cbn beta. rewrite Rabs_mult, (Rmult_comm D).
      apply Rmult_le_compat_l; [exact (Rabs_pos _) | exact (h a)].
    - rewrite pmf_expect_scal. apply Rmult_le_compat_l; [exact hD |].
      exact (pmf_expect_abs_dev_le p g). }
  assert (hv : pmf_variance p (fun a => f a - g a) ≤ D * D).
  { refine (Rle_trans _ _ _ (pmf_variance_le_second_moment p _) _).
    refine (Rle_trans _ _ _ (pmf_expect_le p _ (fun _ => D * D) _) _).
    - intro a. pose proof (h a) as ha. pose proof (Rabs_pos (f a - g a)) as ha0.
      rewrite <- (Rabs_pos_eq _ (Rle_0_sqr (f a - g a))), Rabs_mult.
      refine (Rle_trans _ _ _ (Rmult_le_compat_r (Rabs (f a - g a)) _ _ ha0 ha) _).
      apply Rmult_le_compat_l; assumption.
    - rewrite pmf_expect_const. exact (Rle_refl _). }
  assert (hs : 0 ≤ sd + D) by linarith.
  rewrite <- (sqrt_square _ hs). apply sqrt_le_mono; [exact (pmf_variance_nonneg p f) |].
  rewrite ev, <- hsd.
  assert (2 * pmf_expect p (fun a => (g a - mg) * (f a - g a)) ≤ 2 * (D * sd)) by linarith.
  assert (e : (sd + D) * (sd + D) = sd * sd + D * D + 2 * (D * sd)) by cring_paths.
  rewrite e. linarith.
Qed.

(** The variances of one bounded function under two mass functions. *)
Theorem pmf_variance_model `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} (p q : Pmf A) (f : A -> R) (D : R)
  (hf : forall a, Rabs (f a) ≤ D)
  : Rabs (pmf_variance p f - pmf_variance q f)
    ≤ Rabs (pmf_expect p (fun a => f a * f a) - pmf_expect q (fun a => f a * f a))
      + 2 * D * Rabs (pmf_expect p f - pmf_expect q f).
Proof.
  rewrite !pmf_variance_eq.
  pose proof (pmf_expect_abs_bound p D f hf) as ha.
  pose proof (pmf_expect_abs_bound q D f hf) as hb.
  set (a := pmf_expect p f) in *. set (b := pmf_expect q f) in *.
  set (a2 := pmf_expect p (fun a => f a * f a)). set (b2 := pmf_expect q (fun a => f a * f a)).
  rewrite (ltac:(cring_paths) : a2 - a * a - (b2 - b * b) = (a2 - b2) + - ((a + b) * (a - b))).
  refine (Rle_trans _ _ _ (Rabs_triang _ _) _). rewrite Rabs_Ropp, Rabs_mult.
  assert (hs : Rabs (a + b) ≤ 2 * D)
    by (refine (Rle_trans _ _ _ (Rabs_triang _ _) _); linarith).
  pose proof (Rabs_pos (a - b)).
  assert (Rabs (a + b) * Rabs (a - b) ≤ 2 * D * Rabs (a - b))
    by (apply Rmult_le_compat_r; assumption).
  linarith.
Qed.

(** * 3. Total variance *)

Definition pmf_total_variance {A : Type} (l : list (Pmf A * (A -> R))) : R
  := list_sum (list_map (fun pf => pmf_variance (fst pf) (snd pf)) l).

Example pmf_total_variance_nil (A : Type) : pmf_total_variance (A := A) nil = 0 := idpath.

Theorem pmf_total_variance_eq `{ua : Univalence} {A : Type} (l : list (Pmf A * (A -> R)))
  : pmf_total_variance l
    = list_sum (list_map (fun pf => pmf_expect (fst pf) (fun a => snd pf a * snd pf a)) l)
      - list_sum (list_map (fun pf => pmf_expect (fst pf) (snd pf)
                                      * pmf_expect (fst pf) (snd pf)) l).
Proof.
  unfold pmf_total_variance.
  induction l as [| pf l IH]; [cbn; cring_paths |].
  change (pmf_variance (fst pf) (snd pf) + list_sum (list_map (fun pf => pmf_variance (fst pf) (snd pf)) l)
    = (pmf_expect (fst pf) (fun a => snd pf a * snd pf a)
       + list_sum (list_map (fun pf => pmf_expect (fst pf) (fun a => snd pf a * snd pf a)) l))
      - (pmf_expect (fst pf) (snd pf) * pmf_expect (fst pf) (snd pf)
         + list_sum (list_map (fun pf => pmf_expect (fst pf) (snd pf)
                                         * pmf_expect (fst pf) (snd pf)) l))).
  rewrite IH, pmf_variance_eq. cring_paths.
Qed.

Corollary pmf_total_variance_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {A : Type} (l : list (Pmf A * (A -> R)))
  : pmf_total_variance l
    ≤ list_sum (list_map (fun pf => pmf_expect (fst pf) (fun a => snd pf a * snd pf a)) l).
Proof.
  rewrite pmf_total_variance_eq.
  assert (h : 0 ≤ list_sum (list_map (fun pf => pmf_expect (fst pf) (snd pf)
                                                * pmf_expect (fst pf) (snd pf)) l))
    by exact (list_sum_map_nonneg _ l (fun pf _ => Rle_0_sqr (pmf_expect (fst pf) (snd pf)))).
  linarith.
Qed.
