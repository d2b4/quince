(** Wald's consistency of maximum likelihood. A model of positive
    densities [p θ] over [μ], indexed by a compact metric space [Θ], is
    observed through a sample [Y k] with law [p θ₀ μ]
    (Statistics/WaldSample). The log-likelihood of the first [n + 1]
    observations is [ℓₙ(θ) = Σ_{k ≤ n} ln p(Y k, θ)], and a maximum
    likelihood estimator [θ̂ₙ] maximises it ([IsMLE]).

    Fix [ρ > 0]. Every [θ] with [d(θ₀, θ) ≥ ρ] is not [θ₀], so
    Statistics/WaldLocal gives a ball around it and a [c > 0] whose
    truncated local supremum [max(ln c, ψ)] of the log-likelihood ratio
    has negative mean. These balls and the ball [B(θ₀, ρ)] cover [Θ];
    finitely many suffice. The strong law for each of the finitely many
    truncated suprema, off a finite union of null events, makes their
    sums over the sample eventually negative, and each bounds
    [ℓₙ(θ) - ℓₙ(θ₀)] for the [θ] of its ball. So eventually
    [ℓₙ(θ) < ℓₙ(θ₀)] for every [θ] with [d(θ₀, θ) ≥ ρ]
    ([wald_separation]), where no maximiser can lie. Countable choice
    over [ρ = 1/(r+1)] and a countable union of null events give
    [θ̂ₙ → θ₀] almost surely ([wald_consistency]).

    Covering all of [Θ], with [B(θ₀, ρ)] as one of the sets, avoids
    the compactness of the closed set [{θ | d(θ₀, θ) ≥ ρ}].

    Original, following Wellner, Statistics 581 handout "Revision of
    Section 4.4: Consistency of Maximum Likelihood Estimates"
    (2001-11-30): the proof of Theorem 2 (pp. 2–3), for the finite
    cover and the strong law on each ball, and Theorem 3 (p. 5), Wald's
    theorem, whose conditions (a)–(e) are this file's hypotheses with
    (a) compactness of [Θ] for the open sets of its metric, and with
    three differences: the densities are positive, where Wellner's may
    vanish; (d) is Statistics/WaldLocal's, measurable suprema of the
    log-likelihood ratio given at every radius [1/(n+1)]; and the laws
    of the observations agree on every subset of [X]
    (Statistics/WaldSample), not only on measurable ones. Wellner's
    i.i.d. observations are here only pairwise independent, which is
    more general.

    Contents:
    1. The log-likelihood
    2. Separation from the true parameter
    3. Consistency
    4. Examples

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Subsets List RangeSum Projective.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist MinMax Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Sequences.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable AlmostEverywhere Pushforward ChangeOfVariables WithDensity.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation NullEvents.
From Quince.Topology Require Import Space Metric Compact.
From Quince.Statistics Require Import WaldLocal WaldSample.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section Consistency.

  (** * 1. The log-likelihood *)

  (** [ℓₙ(θ) = Σ_{k ≤ n} ln p(Y k, θ)]. *)
  Definition log_lik `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {Th : Type} (p : Th -> X -> R) {Om : Type} (Y : nat -> Om -> X)
      (n : nat) (th : Th) (w : Om) : R
    := sum_range (fun k => ln (p th (Y k w))) (S n).

  (** [θ̂] maximises [ℓₙ] at every outcome. *)
  Definition IsMLE `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {Th : Type} (p : Th -> X -> R) {Om : Type} (Y : nat -> Om -> X)
      (n : nat) (that : Om -> Th) : Type
    := forall w th, (log_lik p Y) n th w ≤ (log_lik p Y) n (that w) w.

  Example ismle_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {Th : Type} (p : Th -> X -> R) {Om : Type} (Y : nat -> Om -> X)
      (n : nat) (that : Om -> Th)
    : IsMLE p Y n that = forall w th, (log_lik p Y) n th w ≤ (log_lik p Y) n (that w) w
    := idpath.

  Lemma log_lik_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} {Th : Type} (p : Th -> X -> R) (th0 : Th) {Om : Type} (Y : nat -> Om -> X)
      (n : nat) (th : Th) (w : Om)
    : log_lik p Y n th w - (log_lik p Y) n th0 w = sum_range (fun k => llr p th0 th (Y k w)) (S n).
  Proof. unfold log_lik, llr. exact (sum_range_minus _ _ _)^. Qed.

  (** * 2. Separation from the true parameter *)

  (** A ball around [θ] of radius [1/(n+1)] and a [c > 0] whose truncated
      local supremum has negative mean. *)
  Definition WaldBall `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) {Th : Type} (p : Th -> X -> R)
      (th0 : Th) (psi : Th -> nat -> X -> R) : Type
    := {th : Th & {n : nat & {c : R & prod (0 < c)
         (integral mu (fun x => Rmax (ln c) (psi th n x) * p th0 x) < 0)}}}.

  Definition wald_trunc `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) {Th : Type} (p : Th -> X -> R)
      (th0 : Th) (psi : Th -> nat -> X -> R)
      (j : WaldBall mu p th0 psi) (x : X) : R := Rmax (ln j.2.2.1) (psi j.1 j.2.1 x).

  Example wald_trunc_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) {Th : Type} (p : Th -> X -> R)
      (th0 : Th) (psi : Th -> nat -> X -> R) (th : Th) (n : nat) (c : R) (cp : 0 < c)
    (neg : integral mu (fun x => Rmax (ln c) (psi th n x) * p th0 x) < 0) (x : X)
    : wald_trunc mu p th0 psi (th; n; c; (cp, neg)) x = Rmax (ln c) (psi th n x)
    := idpath.

  (** The truncated supremum's sums over the sample are eventually
      negative. *)
  Lemma wald_ball_negative `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} {Th : Type} (dTh : Th -> Th -> R)
      (p : Th -> X -> R) (th0 : Th) (hpos : forall th x, 0 < p th x)
      `{hint : forall th, IsIntegrable mu (p th)} (psi : Th -> nat -> X -> R)
      (hsup : forall th n, IsLocalSup dTh p th0 th (/ INR (S n)) (psi th n))
      `{hpsi : forall th n, IsMeasurableMap (psi th n)} (F : X -> R)
      (hF : forall x th, llr p th0 th x ≤ F x)
      `{IsIntegrable0 : !IsIntegrable mu (fun x => F x * p th0 x)} {Om : Type} `{H0 : Measurable Om}
      `{IsSigmaAlgebra1 : !IsSigmaAlgebra Om} (P : (Om -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Y : nat -> Om -> X)
      `{hY : forall k, IsMeasurableMap (Y k)} (hind : PairwiseIndependentObs P Y)
      (hident : forall k, pushforward (Y k) P = pushforward (Y O) P)
      (hlaw : epushforward (Y O) (pmeasure P) = with_density mu (p th0)) (j : WaldBall mu p th0 psi)
    : ae (pmeasure P) (fun w => merely {M : nat & forall n, (M <= n)%nat
                          -> sum_range (fun k => (wald_trunc mu p th0 psi) j (Y k w)) (S n) < 0}).
  Proof.
    destruct j as [th [m [c [cp neg]]]]. unfold wald_trunc; cbn.
    pose proof (@integrable_measurable _ _ _ _ mu (p th0) _) as m0.
    pose proof (truncated_sup_integrable mu dTh p th0 hpos th (psi th) (hsup th) c F hF m) as gi.
    refine (ae_mono _ _ _ _ (sample_average_cv mu (p th0) (fun x => Rlt_le_incl _ _ (hpos th0 x))
                              P Y hind hident hlaw (fun x => Rmax (ln c) (psi th m x)))).
    intros w cv.
    assert (ng : 0 < - integral mu (fun x => Rmax (ln c) (psi th m x) * p th0 x)) by linarith.
    pose proof (cv _ ng) as k. strip_truncations.
    destruct k as [M hM]. apply tr. exists M. intros n hn.
    pose proof (Rdist_lt_bounds _ _ _ (hM n hn)) as [_ u].
    pose proof (INR_S_pos n) as ip.
    assert (avg : sum_range (fun k => Rmax (ln c) (psi th m (Y k w))) (S n) * / INR (S n) < 0)
      by linarith.
    set (s := sum_range (fun k => Rmax (ln c) (psi th m (Y k w))) (S n)) in avg |- *.
    destruct (Rle_lt_dec 0 s) as [h0 | h0]; [| exact h0].
    pose proof (Rmult_le_pos _ _ h0 (Rlt_le_incl _ _ (Rinv_pos _ ip))). linarith.
  Qed.

  (** The ball [B(θ₀, ρ)] and the Wald balls. *)
  Definition wald_cover `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) {Th : Type}
      (dTh : Th -> Th -> R) (p : Th -> X -> R) (th0 : Th) (psi : Th -> nat -> X -> R)
      (rho : R) (i : Unit + (WaldBall mu p th0 psi)) : Th -> HProp
    := match i with
       | inl _ => ball dTh th0 rho
       | inr j => ball dTh j.1 (/ INR (S j.2.1))
       end.

  Example wald_cover_center `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal) {Th : Type}
      (dTh : Th -> Th -> R) (p : Th -> X -> R) (th0 : Th) (psi : Th -> nat -> X -> R)
      (rho : R) (th : Th)
    : wald_cover mu dTh p th0 psi rho (inl tt) th = ball dTh th0 rho th
    := idpath.

  (** Off a null event, eventually [ℓₙ(θ) < ℓₙ(θ₀)] for every [θ] at
      distance at least [ρ] from [θ₀]. *)
  Theorem wald_separation `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} {Th : Type} (dTh : Th -> Th -> R)
      `{IsMetric0 : !IsMetric dTh} (p : Th -> X -> R) (th0 : Th) (hpos : forall th x, 0 < p th x)
      `{hint : forall th, IsIntegrable mu (p th)} (htot : forall th, integral mu (p th) = 1)
      (husc : forall th x eps, 0 < eps -> merely {delta : R & prod (0 < delta)
               (forall th', dTh th th' < delta -> p th' x < p th x + eps)})
      (psi : Th -> nat -> X -> R)
      (hsup : forall th n, IsLocalSup dTh p th0 th (/ INR (S n)) (psi th n))
      `{hpsi : forall th n, IsMeasurableMap (psi th n)}
      (hid : forall th, ae mu (fun x => p th x = p th0 x) -> th = th0) (F : X -> R)
      (hF : forall x th, llr p th0 th x ≤ F x)
      `{IsIntegrable0 : !IsIntegrable mu (fun x => F x * p th0 x)} {Om : Type} `{H0 : Measurable Om}
      `{IsSigmaAlgebra1 : !IsSigmaAlgebra Om} (P : (Om -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Y : nat -> Om -> X)
      `{hY : forall k, IsMeasurableMap (Y k)} (hind : PairwiseIndependentObs P Y)
      (hident : forall k, pushforward (Y k) P = pushforward (Y O) P)
      (hlaw : epushforward (Y O) (pmeasure P) = with_density mu (p th0))
      (cTh : @IsCompact Th (open_metric dTh) ⊤) (rho : R) (hr : 0 < rho)
    : merely (ae (pmeasure P) (fun w => merely {M : nat & forall n, (M <= n)%nat
                 -> forall th, rho ≤ dTh th0 th -> (log_lik p Y) n th w < (log_lik p Y) n th0 w})).
  Proof.
    assert (op : forall i, @is_open Th (open_metric dTh) (wald_cover mu dTh p th0 psi rho i)).
    { intros [t | j]; apply open_ball. }
    assert (cov : covers (wald_cover mu dTh p th0 psi rho) ⊤).
    { intros th _. destruct (Rle_lt_dec rho (dTh th0 th)) as [far | near].
      2: exact (tr (inl tt; near)).
      assert (ne : th <> th0).
      { intro e. rewrite e, dist_self in far. linarith. }
      pose proof (local_sup_negative mu dTh p th0 hpos htot th (dist_self th) (husc th)
                    (psi th) (hsup th) hid ne F hF) as k.
      strip_truncations. destruct k as [n [c [cp neg]]].
      apply tr. exists (inr (th; n; c; (cp, neg))). cbn.
      rewrite dist_self. exact (Rinv_pos _ (INR_S_pos n)). }
    pose proof (cTh _ _ op cov) as k. strip_truncations. destruct k as [l hl].
    apply tr.
    (* Given inline, not by [pose]: a [pose] fixes the universes of
       [WaldBall] apart from those of [l]. *)
    refine (ae_mono (pmeasure P) _ _ _ (ae_eventually_list P
                (fun (i : Unit + (WaldBall mu p th0 psi)) w n =>
                   match i with
                   | inl _ => Unit
                   | inr j => sum_range (fun k => (wald_trunc mu p th0 psi) j (Y k w)) (S n) < 0
                   end)
                (fun i => match i with
                          | inl _ => ae_of_all (pmeasure P) _ (fun _ => tr (O; fun _ _ => tt))
                          | inr j => (wald_ball_negative mu dTh p th0 hpos psi hsup F hF P Y hind hident hlaw) j
                          end) l)).
    intros w k. strip_truncations. destruct k as [M hM].
    apply tr. exists M. intros n hn th far.
    pose proof (hl th tt) as k. strip_truncations. destruct k as [[t | j] [inl' b]].
    - cbn in b. linarith.
    - pose proof (hM n hn (inr j) inl' : sum_range (fun k => (wald_trunc mu p th0 psi) j (Y k w)) (S n) < 0)
        as s.
      assert (le : sum_range (fun k => llr p th0 th (Y k w)) (S n)
                   ≤ sum_range (fun k => (wald_trunc mu p th0 psi) j (Y k w)) (S n)).
      { apply sum_range_le. intros k _. unfold wald_trunc.
        exact (Rle_trans _ _ _ (fst (hsup j.1 j.2.1) (Y k w) th b) (Rmax_r _ _)). }
      pose proof (log_lik_minus p th0 Y n th w). linarith.
  Qed.

  (** * 3. Consistency *)

  (** Wald's theorem: maximum likelihood estimators converge to [θ₀]
      almost surely. *)
  Theorem wald_consistency `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} {Th : Type} (dTh : Th -> Th -> R)
      `{IsMetric0 : !IsMetric dTh} (p : Th -> X -> R) (th0 : Th) (hpos : forall th x, 0 < p th x)
      `{hint : forall th, IsIntegrable mu (p th)} (htot : forall th, integral mu (p th) = 1)
      (husc : forall th x eps, 0 < eps -> merely {delta : R & prod (0 < delta)
               (forall th', dTh th th' < delta -> p th' x < p th x + eps)})
      (psi : Th -> nat -> X -> R)
      (hsup : forall th n, IsLocalSup dTh p th0 th (/ INR (S n)) (psi th n))
      `{hpsi : forall th n, IsMeasurableMap (psi th n)}
      (hid : forall th, ae mu (fun x => p th x = p th0 x) -> th = th0) (F : X -> R)
      (hF : forall x th, llr p th0 th x ≤ F x)
      `{IsIntegrable0 : !IsIntegrable mu (fun x => F x * p th0 x)} {Om : Type} `{H0 : Measurable Om}
      `{IsSigmaAlgebra1 : !IsSigmaAlgebra Om} (P : (Om -> HProp) -> R)
      `{IsProbabilityMeasure0 : !IsProbabilityMeasure P} (Y : nat -> Om -> X)
      `{hY : forall k, IsMeasurableMap (Y k)} (hind : PairwiseIndependentObs P Y)
      (hident : forall k, pushforward (Y k) P = pushforward (Y O) P)
      (hlaw : epushforward (Y O) (pmeasure P) = with_density mu (p th0)) `{HasTrChoice 0 nat}
    (cTh : @IsCompact Th (open_metric dTh) ⊤)
    (that : nat -> Om -> Th) (hmle : forall n, (IsMLE p Y) n (that n))
    : merely (ae (pmeasure P) (fun w => forall eps, 0 < eps
           -> merely {M : nat & forall n, (M <= n)%nat -> dTh th0 (that n w) < eps})).
  Proof.
    pose (B := fun r : nat => ae (pmeasure P) (fun w => merely {M : nat & forall n, (M <= n)%nat
                 -> forall th, / INR (S r) ≤ dTh th0 th -> (log_lik p Y) n th w < (log_lik p Y) n th0 w})).
    assert (hB : forall r, IsHSet (B r)) by (intro r; exact _).
    assert (each : forall r, merely (B r))
      by (intro r; exact (wald_separation mu dTh p th0 hpos htot husc psi hsup hid F hF P Y hind hident hlaw cTh _ (Rinv_pos _ (INR_S_pos r)))).
    refine (Trunc_rec (fun u : forall r, B r => _) (hasochoice B hB each)).
    apply tr. refine (ae_pmeasure_intro P _ (sup (fun r => ae_null (u r)))
                        (measurable_sup _ (fun r => ae_measurable (u r)))
                        (null_sup P _ (fun r => ae_measurable (u r))
                                  (fun r => ae_pmeasure_null P _ (u r))) _).
    intros w nw eps he.
    pose proof (Rinv_INR_lt eps he) as k. strip_truncations. destruct k as [r hr].
    pose proof (ae_holds (u r) w (fun z => nw (tr (r; z)))) as k. strip_truncations.
    destruct k as [M hM]. apply tr. exists M. intros n hn.
    destruct (Rle_lt_dec (/ INR (S r)) (dTh th0 (that n w))) as [far | near].
    - pose proof (hM n hn _ far). pose proof (hmle n w th0). linarith.
    - exact (Rlt_trans _ _ _ near (hr r (Nat.Core.leq_refl r))).
  Qed.

End Consistency.

(** * 4. Examples *)

(** The log-likelihood of one observation is its log-density. *)
Example log_lik_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {X Om Th : Type} (p : Th -> X -> R) (Y : nat -> Om -> X) (th : Th)
  (w : Om) : log_lik p Y O th w = 0 + ln (p th (Y O w)).
Proof. reflexivity. Qed.
