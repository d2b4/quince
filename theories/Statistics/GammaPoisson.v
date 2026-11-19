(** The gamma prior is conjugate for the Poisson likelihood. The
    Poisson mass at [j] with mean [θ] is [e^{-θ} θʲ / j!]
    ([poisson_mass]); a sample [x 0, …, x (n - 1)] has likelihood
    [h e^{-nθ} θᵗ], with [t = Σ x i] and [h = Π 1 / (x i)!]
    ([poisson_lik_closed]). Against the gamma density with shape [a]
    and rate [b] (Statistics/GammaLaw), [θᵃ⁻¹ e^{-bθ}] times [θᵗ e^{-nθ}]
    is the kernel of [Γ(a + t, b + n)], so

    - the joint density is [h bᵃ Γ(a + t) / (Γ(a) (b + n)ᵃ⁺ᵗ)] times the
      density of [Γ(a + t, b + n)] ([joint_gamma_poisson]),
    - the marginal is that constant ([marginal_gamma_poisson]),
    - the posterior is [Γ(a + t, b + n)] ([posterior_gamma_poisson]),
      with mean [(a + t) / (b + n)] ([posterior_mean_gamma_poisson]),

    and the gamma family is conjugate for the Poisson samples
    ([gamma_poisson_conjugate]).

    Original; Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), section 4.2, Table 4.1, the Poisson row (p. 338).
    Gentle's [gamma(α, β)] has scale [β], so his posterior
    [gamma(α + t, β / (nβ + 1))] is, in rate, [Γ(a + t, b + n)] with
    [b = 1 / β].

    Contents:
    1. The Poisson likelihood
    2. The gamma density times the likelihood
    3. Joint, marginal and posterior
    4. Conjugacy

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations RangeSum Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp Rpower TaylorPoly GammaReal GammaRecurrence GammaConvex.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel LebesgueBorel Integrable.
From Quince.Statistics Require Import GammaLaw Posterior.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. The Poisson likelihood *)

Definition poisson_mass `{lem : ExcludedMiddle} `{ua : Univalence}
    (th : R) (j : nat) : R := exp (- th) * pow th j / Rfact j.

Example poisson_mass_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    (th : R) : poisson_mass th 0 = exp (- th) * 1 / Rfact 0 := idpath.

(** The likelihood of the sample [x 0, …, x (n - 1)]. *)
Definition poisson_lik `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (x : nat -> nat) (th : R) : R
  := prod_range (fun i => poisson_mass th (x i)) n.

Example poisson_lik_one `{lem : ExcludedMiddle} `{ua : Univalence} (x : nat -> nat) (th : R)
  : poisson_lik 1 x th = 1 * poisson_mass th (x 0%nat) := idpath.

(** The sample total [t = Σ x i] and the constant [h = Π 1 / (x i)!]. *)
Definition sample_total (n : nat) (x : nat -> nat) : nat := fold_range nat_add 0%nat x n.

Example sample_total_two (x : nat -> nat)
  : sample_total 2 x = (0 + x 0%nat + x 1%nat)%nat := idpath.

Definition sample_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (x : nat -> nat) : R := prod_range (fun i => / Rfact (x i)) n.

Example sample_const_one `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : nat -> nat) : sample_const 1 x = 1 * / Rfact (x 0%nat) := idpath.

Lemma sample_const_pos `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (x : nat -> nat) : 0 < sample_const n x.
Proof.
  induction n as [| n IH]; [exact Rlt_0_1 |].
  exact (Rmult_lt_0_compat _ _ IH (Rinv_pos _ (Rfact_pos _))).
Qed.

Theorem poisson_lik_closed `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (x : nat -> nat) (th : R)
  : poisson_lik n x th = sample_const n x * (exp (- (INR n * th)) * pow th (sample_total n x)).
Proof.
  induction n as [| n IH].
  - cbn. assert (e : - (0 * th) = 0) by cring_paths. rewrite e, exp_0. cring_paths.
  - unfold poisson_lik, sample_const, sample_total in *.
    change (prod_range ?f (S n)) with (prod_range f n * f n).
    rewrite fold_range_succ, IH, pow_plus.
    assert (e : - (INR (S n) * th) = - (INR n * th) + - th) by (cbn [INR]; cring_paths).
    rewrite e, exp_plus. unfold poisson_mass. cring_paths.
Qed.

(** * 2. The gamma density times the likelihood *)

Lemma pos_plus_INR' `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : R) (ha : 0 < a) (k : nat) : 0 < a + INR k.
Proof. pose proof (INR_nonneg k). linarith. Qed.

Section GammaPoisson.


  (** The constant [h bᵃ Γ(a + t) / (Γ(a) (b + n)ᵃ⁺ᵗ)]. *)
  Definition gamma_poisson_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (n : nat) (x : nat -> nat) : R
    := sample_const n x * Rpower b a * gamma (a + INR (sample_total n x))
         (pos_plus_INR' a ha _) * / gamma a ha * / Rpower (b + INR n) (a + INR (sample_total n x)).

  Example gamma_poisson_const_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (n : nat) (x : nat -> nat)
    : gamma_poisson_const a b ha n x
      = sample_const n x * Rpower b a * gamma (a + INR (sample_total n x)) (pos_plus_INR' a ha _)
        * / gamma a ha * / Rpower (b + INR n) (a + INR (sample_total n x))
    := idpath.

  Context (a b : R) (ha : 0 < a) (hb : 0 < b) (n : nat) (x : nat -> nat).

  Local Notation t := (sample_total n x).
  Local Notation ha' := (pos_plus_INR' a ha t).
  Local Notation hb' := (pos_plus_INR' b hb n).

  Lemma gamma_poisson_const_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      : 0 < gamma_poisson_const a b ha n x.
  Proof.
    unfold gamma_poisson_const.
    repeat apply Rmult_lt_0_compat; try exact (Rinv_pos _ _); try exact (sample_const_pos n x);
      try exact (Rpower_pos _ _); try exact (gamma_pos _ _).
    - exact (Rinv_pos _ (gamma_pos a ha)).
    - exact (Rinv_pos _ (Rpower_pos _ _)).
  Qed.

  (** The joint density: the constant times the density of [Γ(a + t, b + n)]. *)
  Theorem joint_gamma_poisson `{lem : ExcludedMiddle} `{ua : Univalence} (th : R)
    : gamma_dens a b ha th * poisson_lik n x th
      = gamma_poisson_const a b ha n x * gamma_dens (a + INR t) (b + INR n) ha' th.
  Proof.
    destruct (Rle_lt_dec th 0) as [le | p].
    - rewrite (gamma_dens_nonpos a b ha hb th le), (gamma_dens_nonpos _ _ ha' hb' th le).
      cring_paths.
    - rewrite (gamma_dens_formula a b ha hb th p), (gamma_dens_formula _ _ ha' hb' th p),
        poisson_lik_closed.
      assert (e1 : a + INR t - 1 = (a - 1) + INR t) by cring_paths.
      assert (e2 : - ((b + INR n) * th) = - (b * th) + - (INR n * th)) by cring_paths.
      rewrite e1, e2, (Rpower_plus (a - 1) (INR t) th), (Rpower_pow t th p), exp_plus.
      unfold gamma_poisson_const.
      pose proof (gamma_pos _ ha') as g1. pose proof (Rpower_pos (b + INR n) (a + INR t)) as r1.
      assert (gn : gamma _ ha' <> 0) by (intro e; rewrite e in g1; exact (Rlt_irrefl _ g1)).
      assert (rn : Rpower (b + INR n) (a + INR t) <> 0)
        by (intro e; rewrite e in r1; exact (Rlt_irrefl _ r1)).
      transitivity (sample_const n x * Rpower b a * / gamma a ha
                    * (Rpower th (a - 1) * pow th t * exp (- (b * th)) * exp (- (INR n * th)))
                    * (gamma _ ha' * / gamma _ ha')
                    * (Rpower (b + INR n) (a + INR t) * / Rpower (b + INR n) (a + INR t))).
      + rewrite (Rinv_l _ gn), (Rinv_l _ rn). cring_paths.
      + cring_paths.
  Qed.

  Context `{HasTrChoice 0 nat}.

  Theorem marginal_gamma_poisson `{lem : ExcludedMiddle} `{ua : Univalence}
    : marginal (gamma_dens a b ha) (poisson_lik n x) = gamma_poisson_const a b ha n x.
  Proof.
    pose proof (measurable_gamma_dens (a + INR t) (b + INR n) ha').
    exact (marginal_of_kernel _ _ _ _ (integral_gamma_dens _ _ ha' hb') joint_gamma_poisson).
  Qed.

  (** The posterior is [Γ(a + t, b + n)]. *)
  Theorem posterior_gamma_poisson `{lem : ExcludedMiddle} `{ua : Univalence}
    : posterior (gamma_dens a b ha) (poisson_lik n x) = gamma_dens (a + INR t) (b + INR n) ha'.
  Proof.
    pose proof (measurable_gamma_dens (a + INR t) (b + INR n) ha').
    pose proof gamma_poisson_const_pos as q.
    refine (posterior_of_kernel _ _ _ _ (integral_gamma_dens _ _ ha' hb') _ joint_gamma_poisson).
    intro e. rewrite e in q. exact (Rlt_irrefl _ q).
  Qed.

  Theorem posterior_mean_gamma_poisson `{lem : ExcludedMiddle} `{ua : Univalence}
    : integral lebesgue (fun th => th * posterior (gamma_dens a b ha) (poisson_lik n x) th)
      = (a + INR t) / (b + INR n).
  Proof. rewrite posterior_gamma_poisson. exact (gamma_dens_mean _ _ ha' hb'). Qed.

End GammaPoisson.

(** * 4. Conjugacy *)

Section Conjugacy.

  Context `{HasTrChoice 0 nat}.

  (** The gamma family, indexed by shape and rate [(a, b)] with [a, b > 0]. *)
  Definition gamma_params : Type := {ab : R * R & prod (0 < fst ab) (0 < snd ab)}.

  Definition gamma_family `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : gamma_params) : R -> R := gamma_dens (fst p.1) (snd p.1) (fst p.2).

  Example gamma_family_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) (ha : 0 < a) (hb : 0 < b)
    : gamma_family ((a, b); (ha, hb)) = gamma_dens a b ha := idpath.

  (** A sample is its size [n] and its values [x]. *)
  Definition poisson_sample_lik `{lem : ExcludedMiddle} `{ua : Univalence}
      (s : nat * (nat -> nat)) : R -> R := poisson_lik (fst s) (snd s).

  Example poisson_sample_lik_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (x : nat -> nat)
    : poisson_sample_lik (n, x) = poisson_lik n x := idpath.

  Theorem gamma_poisson_conjugate `{lem : ExcludedMiddle} `{ua : Univalence}
      : is_conjugate gamma_family poisson_sample_lik.
  Proof.
    intros [[a b] [ha hb]] [n x] _.
    exists ((a + INR (sample_total n x), b + INR n);
            (pos_plus_INR' a ha _, pos_plus_INR' b hb n)).
    exact (posterior_gamma_poisson a b ha hb n x).
  Defined. (* data: the posterior's parameters *)

End Conjugacy.
