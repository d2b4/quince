(** The posterior on a finite parameter set concentrates at the true
    parameter. Take finitely many parameters [Th], a positive prior
    [π], positive densities [p θ] over [μ], and a sample [Y k] with law
    [p θ₀ μ] (Statistics/WaldSample). The likelihood of the first
    [n + 1] observations is [Lₙ θ = Π_{k ≤ n} p θ (Y k)] ([lik]), and the
    posterior is

      [πₙ θ = π θ Lₙ θ / Σ_θ' π θ' Lₙ θ']               ([posterior]),

    Bayes' formula on a finite set. If every [p θ] with [θ ≠ θ₀] differs
    from [p θ₀] on a set of positive measure (identifiability), then off
    a null event [πₙ θ₀ → 1] ([posterior_consistent]). Dividing by
    [Lₙ θ₀], the posterior of [θ₀] is [π θ₀ / Σ_θ π θ eˢ] with [s] the
    log likelihood ratio sum of Statistics/LikelihoodRatio; each ratio
    with [θ ≠ θ₀] tends to [0] off a null event, finitely many null
    events join into one, and the denominator tends to [π θ₀].

    Original; Doob's consistency of the posterior, in the case of a
    finite parameter set, by the strong-law argument of Wald.

    Contents:
    1. Limits of finite sums
    2. The likelihood and the posterior
    3. Consistency

    Layer: Statistics.
    Dependencies: Statistics LikelihoodRatio, WaldLocal, WaldSample;
    Probability ProbabilityMeasure, LebesgueExpectation; Combinatorics
    FiniteType, FiniteDecidable, FiniteSum, FiniteSumRing, ListSum;
    Measure Integrable, AlmostEverywhere, Pushforward, ChangeOfVariables,
    WithDensity, Measure, ExtendedReal, Borel, MeasurableMap,
    SigmaAlgebra; Analysis Exp, Ln, Sequences, LimitAlgebra, Continuity,
    Reciprocal, InfiniteProduct; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities; Hierarchy Operations, Notations, RangeSum,
    FinSets, Projective; HoTT Basics, Types, Truncations.Core,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets RangeSum FinSets Projective.
From Quince.Combinatorics Require Import FiniteType FiniteDecidable ListSum FiniteSum
  FiniteSumRing.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Ln Sequences LimitAlgebra Continuity Reciprocal
  InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  FiniteMeasure Integrable AlmostEverywhere Pushforward ChangeOfVariables WithDensity.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation.
From Quince.Statistics Require Import WaldLocal WaldSample LikelihoodRatio.

Local Open Scope hierarchy_scope.

(** * 1. Limits of finite sums *)

Lemma sum_fin_cv (m : nat) (u : nat -> Fin m -> R) (l : Fin m -> R)
  (h : forall k, Un_cv (fun n => u n k) (l k))
  : Un_cv (fun n => sum_fin m (u n)) (sum_fin m l).
Proof.
  induction m as [| m IH].
  - exact (Un_cv_const 0).
  - exact (CV_plus _ _ _ _ (IH (fun n k => u n (inl k)) (fun k => l (inl k)) (fun k => h (inl k)))
             (h (inr tt))).
Qed.

(** A finite sum of convergent sequences converges to the sum of the limits. *)
Lemma fsum_cv `{Funext} {I : Type} `{Finite I} (u : nat -> I -> R) (l : I -> R)
  (h : forall i, Un_cv (fun n => u n i) (l i))
  : Un_cv (fun n => fsum (u n)) (fsum l).
Proof.
  pose proof (merely_equiv_fin I) as e. strip_truncations.
  rewrite (fsum_enum _ e l). unfold sum_along.
  assert (r : (fun n => fsum (u n)) = (fun n => sum_fin _ (fun k => u n (e^-1 k)))).
  { apply path_forall. intro n. exact (fsum_enum _ e (u n)). }
  rewrite r. exact (sum_fin_cv _ (fun n k => u n (e^-1 k)) _ (fun k => h _)).
Qed.

(** * 2. The likelihood and the posterior *)

Section PosteriorFinite.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    {Th : Type} `{Finite Th} (p : Th -> X -> R) (th0 : Th) (hpos : forall th x, 0 < p th x)
    `{hint : forall th, IsIntegrable mu (p th)} (htot : forall th, integral mu (p th) = 1)
    {Om : Type} `{Measurable Om} `{!IsSigmaAlgebra Om}
    (P : (Om -> HProp) -> R) `{!IsProbabilityMeasure P}
    (Y : nat -> Om -> X) `{hY : forall k, IsMeasurableMap (Y k)}
    (hind : PairwiseIndependentObs P Y)
    (hident : forall k, pushforward (Y k) P = pushforward (Y O) P)
    (hlaw : epushforward (Y O) (pmeasure P) = with_density mu (p th0))
    (prior : Th -> R) (hprior : forall th, 0 < prior th).

  (** The likelihood of the first [n + 1] observations. *)
  Definition lik (th : Th) (n : nat) (w : Om) : R := prod_range (fun k => p th (Y k w)) (S n).

  Example lik_zero (th : Th) (w : Om) : lik th 0 w = 1 * p th (Y O w) := idpath.

  (** The posterior weight of [θ] after [n + 1] observations. *)
  Definition posterior_fin (th : Th) (n : nat) (w : Om) : R
    := prior th * lik th n w / fsum (fun th' => prior th' * lik th' n w).

  Example posterior_fin_at (th : Th) (n : nat) (w : Om)
    : posterior_fin th n w = prior th * lik th n w / fsum (fun th' => prior th' * lik th' n w)
    := idpath.

  Local Notation s := (llr_sum p th0 Y).

  Lemma lik_pos (th : Th) (n : nat) (w : Om) : 0 < lik th n w.
  Proof. exact (prod_range_pos _ (fun k => hpos th _) _). Qed.

  (** [Lₙ θ = Lₙ θ₀ e^{sₙ θ}]. *)
  Lemma lik_ratio (th : Th) (n : nat) (w : Om) : lik th n w = lik th0 n w * exp (s th n w).
  Proof.
    unfold lik, llr_sum. generalize (S n). intro m. induction m as [| m IH].
    - cbn. rewrite exp_0. ring_paths.
    - change (prod_range ?f (S m)) with (prod_range f m * f m).
      change (sum_range ?f (S m)) with (sum_range f m + f m).
      rewrite IH, exp_plus. unfold llr.
      assert (e : exp (ln (p th (Y m w)) - ln (p th0 (Y m w))) * p th0 (Y m w) = p th (Y m w)).
      { transitivity (exp (ln (p th (Y m w)) - ln (p th0 (Y m w))) * exp (ln (p th0 (Y m w)))).
        - rewrite (exp_ln _ (hpos th0 _)). reflexivity.
        - rewrite <- exp_plus. transitivity (exp (ln (p th (Y m w)))); [apply ap; ring_paths |].
          exact (exp_ln _ (hpos th _)). }
      transitivity (prod_range (fun k => p th0 (Y k w)) m
                    * exp (sum_range (fun k => llr p th0 th (Y k w)) m)
                    * (exp (ln (p th (Y m w)) - ln (p th0 (Y m w))) * p th0 (Y m w)));
        [rewrite e; reflexivity | unfold llr; ring_paths].
  Qed.

  Lemma llr_sum_self (n : nat) (w : Om) : s th0 n w = 0.
  Proof.
    unfold llr_sum. generalize (S n). intro m. induction m as [| m IH]; [reflexivity |].
    change (sum_range ?f (S m)) with (sum_range f m + f m). rewrite IH. unfold llr. ring_paths.
  Qed.

  (** The denominator, divided by [Lₙ θ₀]. *)
  Local Notation F n w := (fsum (fun th => prior th * exp (s th n w))).

  Lemma posterior_fin_true (n : nat) (w : Om) : posterior_fin th0 n w = prior th0 * / F n w.
  Proof.
    unfold posterior_fin.
    assert (d : fsum (fun th => prior th * lik th n w) = lik th0 n w * F n w).
    { rewrite fsum_mult_l. apply fsum_ext. intro th. rewrite lik_ratio. ring_paths. }
    rewrite d.
    pose proof (lik_pos th0 n w) as hl.
    assert (hf : 0 < F n w).
    { refine (Rlt_le_trans _ _ _ _ (fsum_term_le _ _ th0)).
      - exact (Rmult_lt_0_compat _ _ (hprior th0) (exp_pos _)).
      - intro th. exact (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (hprior th) (exp_pos _))). }
    pose proof (Rmult_lt_0_compat _ _ hl hf) as hlf.
    assert (ln0 : lik th0 n w <> 0) by (intro e; rewrite e in hl; exact (Rlt_irrefl _ hl)).
    assert (lf0 : lik th0 n w * F n w <> 0)
      by (intro e; rewrite e in hlf; exact (Rlt_irrefl _ hlf)).
    assert (f0 : F n w <> 0) by (intro e; rewrite e in hf; exact (Rlt_irrefl _ hf)).
    transitivity (prior th0 * lik th0 n w * / (lik th0 n w * F n w) * (F n w * / F n w)).
    - rewrite (Rinv_l _ f0). ring_paths.
    - transitivity (prior th0 * / F n w * ((lik th0 n w * F n w) * / (lik th0 n w * F n w)));
        [ring_paths |].
      rewrite (Rinv_l _ lf0). ring_paths.
  Qed.

  (** * 3. Consistency *)

  (** Off a null event, the posterior weight of the true parameter tends to [1]. *)
  Theorem posterior_consistent (hid : forall th, th <> th0 -> ~ ae mu (fun x => p th x = p th0 x))
    : merely (HoldsAS P (fun w => Un_cv (fun n => posterior_fin th0 n w) 1)).
  Proof.
    pose (Q := fun th w => th <> th0 -> Un_cv (fun n => exp (s th n w)) 0).
    assert (hQ : forall th, HoldsAS P (Q th)).
    { intro th. destruct (dec_paths th th0) as [e | ne].
      - exists ⊥. refine ((measurable_bot, measure_bot), _).
        intros w _ ne. exact (Empty_rec (ne e)).
      - destruct (lik_ratio_cv mu p th0 hpos htot P Y hind hident hlaw th (hid th ne))
          as [N [mp h]].
        exists N. refine (mp, _). intros w nw _. exact (h w nw). }
    pose proof (holds_as_finite P Q hQ) as a. strip_truncations. apply tr.
    destruct a as [N [mp h]]. exists N. refine (mp, _). intros w nw.
    (* The limit of each term: [π θ₀] at [θ₀], and [0] elsewhere. *)
    pose (l := fun th => match dec_paths th th0 with inl _ => prior th | inr _ => 0 end).
    assert (cv : forall th, Un_cv (fun n => prior th * exp (s th n w)) (l th)).
    { intro th. unfold l. destruct (dec_paths th th0) as [e | ne].
      - rewrite e. assert (c : (fun n => prior th0 * exp (s th0 n w)) = (fun _ => prior th0)).
        { apply path_forall. intro n. rewrite llr_sum_self, exp_0. ring_paths. }
        rewrite c. exact (Un_cv_const _).
      - pose proof (CV_scal (prior th) _ _ (h w nw th ne)) as c.
        assert (z : prior th * 0 = 0) by ring_paths. rewrite z in c. exact c. }
    pose proof (fsum_cv _ l cv) as cF.
    assert (lF : fsum l = prior th0).
    { rewrite (fsum_single l th0).
      - unfold l. destruct (dec_paths th0 th0) as [_ | ne]; [reflexivity |]. destruct (ne idpath).
      - intros th ne. unfold l. destruct (dec_paths th th0) as [e | _]; [destruct (ne e) |].
        reflexivity. }
    rewrite lF in cF.
    assert (p0 : prior th0 <> 0)
      by (intro e; pose proof (hprior th0) as q; rewrite e in q; exact (Rlt_irrefl _ q)).
    pose proof (continuity_pt_inv (fun x => x) (prior th0) p0 (continuity_pt_id _)) as ci.
    pose proof (CV_scal (prior th0) _ _ (continuity_seq _ _ _ ci cF)) as c. cbn beta in c.
    rewrite (Rinv_l _ p0) in c.
    assert (r : (fun n => posterior_fin th0 n w) = (fun n => prior th0 * / F n w)).
    { apply path_forall. intro n. exact (posterior_fin_true n w). }
    rewrite r. exact c.
  Qed.

End PosteriorFinite.
