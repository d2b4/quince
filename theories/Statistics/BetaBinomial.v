(** The beta prior is conjugate for the binomial likelihood. With [k]
    successes and [m] failures in [n = k + m] trials, the binomial mass
    is [C(n, k) θᵏ (1 - θ)ᵐ] ([binp_closed], from Probability/
    BinomialMoments' recursion), and the beta kernel absorbs it:
    [θᵃ⁻¹ (1 - θ)ᵇ⁻¹ θᵏ (1 - θ)ᵐ] is the kernel of [beta(a + k, b + m)]
    ([beta_integrand_binomial]). So for the prior [beta(a, b)]

    - the joint density is [C(n, k) B(a + k, b + m) / B(a, b)] times
      the density of [beta(a + k, b + m)] ([joint_beta_binomial]),
    - the marginal mass of [k] is that constant, the beta-binomial mass
      ([marginal_beta_binomial]),
    - the posterior is [beta(a + k, b + m)] ([posterior_beta_binomial]),
      with mean [(a + k) / (a + b + n)] ([posterior_mean_beta_binomial]),

    and the beta family is conjugate for the binomial family
    ([beta_binomial_conjugate]).

    Original; Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), section 4.2, Example 4.2, eqs. (4.24)–(4.28),
    pp. 337–338, and Table 4.1's Bernoulli row (p. 338). Gentle writes
    the constants with Gamma functions, [B(x, y) = Γ(x) Γ(y) / Γ(x + y)]
    (Analysis/BetaGamma); the observation [x] of [binomial(n, π)] is
    here the pair [(k, m) = (x, n - x)].

    Contents:
    1. The binomial mass in closed form
    2. The beta kernel times the likelihood
    3. Joint, marginal and posterior
    4. Conjugacy

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import BinomialCoefficient Ramsey.
From Quince.Analysis Require Import Rpower BetaReal BetaRecurrence.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel LebesgueBorel Integral
  Integrable IntegralLinear IndicatorReal LebesgueRiemann.
From Quince.Probability Require Import BinomialMoments UnitIntervalCuts.
From Quince.Statistics Require Import BetaLaw Posterior.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The binomial mass in closed form *)

Lemma binp_closed_gen `{ua : Univalence} (p : R) (n : nat)
  : forall k m, (k + m = n)%nat
    -> binp p n k = INR (nat_choose n k) * pow p k * pow (1 - p) m.
Proof.
  induction n as [| n IH]; intros k m e.
  - destruct k as [| k]; [| elim (neq_nat_zero_succ _ e^)].
    destruct m as [| m]; [| elim (neq_nat_zero_succ _ e^)].
    cbn. rewrite nat_choose_zero_r. cbn [INR]. cring_paths.
  - destruct k as [| k].
    + destruct m as [| m]; [elim (neq_nat_zero_succ _ e) |].
      cbn [binp]. rewrite (IH 0%nat m (path_nat_succ _ _ e)), !nat_choose_zero_r.
      change (pow (1 - p) (S m)) with ((1 - p) * pow (1 - p) m). change (pow p 0) with 1.
      cring_paths.
    + cbn [binp]. rewrite (nat_choose_succ n k), INR_add, (IH k m (path_nat_succ _ _ e)).
      change (pow p (S k)) with (p * pow p k).
      destruct m as [| m].
      * (* [n = k]: the term with [k + 1] successes in [k] trials vanishes. *)
        assert (e' : (k + 0)%nat = n) by exact (path_nat_succ _ _ e).
        rewrite nat_add_zero_r in e'. destruct e'.
        rewrite (binp_support p k (S k) (leq_refl _)), (nat_choose_lt k (S k) (leq_refl _)).
        cbn [INR]. cring_paths.
      * assert (e' : (S k + m)%nat = n)
          by exact ((nat_add_succ_r k m)^ @ path_nat_succ _ _ e).
        rewrite (IH (S k) m e'). change (pow p (S k)) with (p * pow p k).
        change (pow (1 - p) (S m)) with ((1 - p) * pow (1 - p) m). cring_paths.
Qed.

(** [k] successes and [m] failures in [k + m] trials. *)
Theorem binp_closed `{ua : Univalence} (p : R) (k m : nat)
  : binp p (k + m) k = INR (nat_choose (k + m) k) * pow p k * pow (1 - p) m.
Proof. exact (binp_closed_gen p (k + m) k m idpath). Qed.

Lemma choose_pos `{ua : Univalence} (k m : nat) : 0 < INR (nat_choose (k + m) k).
Proof. exact (INR_pos _ (nat_choose_add_pos k m)). Qed.

(** * 2. The beta kernel times the likelihood *)

Lemma pos_plus_INR `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : R) (ha : 0 < a) (k : nat) : 0 < a + INR k.
Proof. pose proof (INR_nonneg k). linarith. Qed.

Lemma beta_integrand_binomial `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b th : R) (k m : nat) (h0 : 0 < th) (h1 : th < 1)
  : beta_integrand a b th * (pow th k * pow (1 - th) m)
    = beta_integrand (a + INR k) (b + INR m) th.
Proof.
  unfold beta_integrand. assert (h1' : 0 < 1 - th) by linarith.
  assert (e1 : a + INR k - 1 = (a - 1) + INR k) by cring_paths.
  assert (e2 : b + INR m - 1 = (b - 1) + INR m) by cring_paths.
  rewrite e1, e2, !Rpower_plus, (Rpower_pow k th h0), (Rpower_pow m (1 - th) h1'). cring_paths.
Qed.

Section BetaBinomial.

  Context `{HasTrChoice 0 nat}.

  (** * 3. Joint, marginal and posterior *)

  (** The beta-binomial mass [C(k + m, k) B(a + k, b + m) / B(a, b)]. *)
  Definition beta_binomial_mass `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b) (k m : nat) : R
    := INR (nat_choose (k + m) k)
       * beta (a + INR k) (b + INR m) (pos_plus_INR a ha k) (pos_plus_INR b hb m)
       / beta a b ha hb.

  Example beta_binomial_mass_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b) (k m : nat)
    : beta_binomial_mass a b ha hb k m
      = INR (nat_choose (k + m) k)
        * beta (a + INR k) (b + INR m) (pos_plus_INR a ha k) (pos_plus_INR b hb m)
        * / beta a b ha hb
    := idpath.

  Context (a b : R) (ha : 0 < a) (hb : 0 < b) (k m : nat).

  Local Notation ha' := (pos_plus_INR a ha k).
  Local Notation hb' := (pos_plus_INR b hb m).

  Lemma beta_binomial_mass_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      : 0 < beta_binomial_mass a b ha hb k m.
  Proof.
    unfold beta_binomial_mass.
    exact (Rdiv_pos _ _ (Rmult_lt_0_compat _ _ (choose_pos k m) (beta_pos _ _ ha' hb'))
             (beta_pos a b ha hb)).
  Qed.

  (** Gentle's (4.26): the joint density of [θ] and the observation. *)
  Theorem joint_beta_binomial `{lem : ExcludedMiddle} `{ua : Univalence} (th : R)
    : beta_dens a b ha hb th * binp th (k + m) k
      = beta_binomial_mass a b ha hb k m * beta_dens (a + INR k) (b + INR m) ha' hb' th.
  Proof.
    unfold beta_dens, beta_binomial_mass, unit_cut.
    pose proof (beta_pos _ _ ha' hb') as hB.
    assert (bn : beta _ _ ha' hb' <> 0) by (intro e; rewrite e in hB; exact (Rlt_irrefl _ hB)).
    destruct (LEM (unit_open th) _) as [[p q] | no].
    - rewrite !(rind_in unit_open th (p, q)), binp_closed,
        <- (beta_integrand_binomial a b th k m p q).
      transitivity (INR (nat_choose (k + m) k) * / beta a b ha hb
                    * (beta_integrand a b th * (pow th k * pow (1 - th) m))
                    * (beta _ _ ha' hb' * / beta _ _ ha' hb')).
      + rewrite (Rinv_l _ bn). cring_paths.
      + cring_paths.
    - rewrite !(rind_out unit_open th no). cring_paths.
  Qed.

  (** Gentle's (4.27): the marginal is the beta-binomial mass. *)
  Theorem marginal_beta_binomial `{lem : ExcludedMiddle} `{ua : Univalence}
    : marginal (beta_dens a b ha hb) (fun th => binp th (k + m) k)
      = beta_binomial_mass a b ha hb k m.
  Proof.
    pose proof (measurable_beta_dens (a + INR k) (b + INR m) ha' hb').
    exact (marginal_of_kernel _ _ _ _ (integral_beta_dens _ _ ha' hb') joint_beta_binomial).
  Qed.

  (** Gentle's (4.28): the posterior is [beta(a + k, b + m)]. *)
  Theorem posterior_beta_binomial `{lem : ExcludedMiddle} `{ua : Univalence}
    : posterior (beta_dens a b ha hb) (fun th => binp th (k + m) k)
      = beta_dens (a + INR k) (b + INR m) ha' hb'.
  Proof.
    pose proof (measurable_beta_dens (a + INR k) (b + INR m) ha' hb').
    pose proof beta_binomial_mass_pos as q.
    refine (posterior_of_kernel _ _ _ _ (integral_beta_dens _ _ ha' hb') _ joint_beta_binomial).
    intro e. rewrite e in q. exact (Rlt_irrefl _ q).
  Qed.

  Theorem posterior_mean_beta_binomial `{lem : ExcludedMiddle} `{ua : Univalence}
    : integral lebesgue
        (fun th => th * posterior (beta_dens a b ha hb) (fun th => binp th (k + m) k) th)
      = (a + INR k) / (a + b + INR (k + m)).
  Proof.
    rewrite posterior_beta_binomial, (beta_dens_mean _ _ ha' hb'), INR_add.
    apply (ap (fun z => (a + INR k) / z)). cring_paths.
  Qed.

End BetaBinomial.

(** * 4. Conjugacy *)

Section Conjugacy.

  Context `{HasTrChoice 0 nat}.

  (** The beta family, indexed by [(a, b)] with [a, b > 0]. *)
  Definition beta_params : Type := {ab : R * R & prod (0 < fst ab) (0 < snd ab)}.

  Definition beta_family `{lem : ExcludedMiddle} `{ua : Univalence} (p : beta_params) : R -> R
    := beta_dens (fst p.1) (snd p.1) (fst p.2) (snd p.2).

  Example beta_family_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b)
    : beta_family ((a, b); (ha, hb)) = beta_dens a b ha hb := idpath.

  (** The binomial likelihood of [k] successes and [m] failures. *)
  Definition binomial_lik (x : nat * nat) (th : R) : R := binp th (fst x + snd x) (fst x).

  Example binomial_lik_at (k m : nat) (th : R)
    : binomial_lik (k, m) th = binp th (k + m) k := idpath.

  Theorem beta_binomial_conjugate `{lem : ExcludedMiddle} `{ua : Univalence}
      : is_conjugate beta_family binomial_lik.
  Proof.
    intros [[a b] [ha hb]] [k m] _.
    exists ((a + INR k, b + INR m); (pos_plus_INR a ha k, pos_plus_INR b hb m)).
    exact (posterior_beta_binomial a b ha hb k m).
  Defined. (* data: the posterior's parameters *)

End Conjugacy.
