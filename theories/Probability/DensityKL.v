(** The Kullback-Leibler divergence between densities. With
    [0 ln 0 = 0], the divergence of a density [f] from a density [g]
    is the improper integral of [f ln (f / g)], when it exists. From a
    density to itself it is [0]. Gibbs' inequality: when [g] is
    positive, [ln y ≤ y - 1] at [y = g / f] gives
    [f ln (f / g) ≥ f - g] pointwise, and [f - g] has integral
    [1 - 1 = 0], so the divergence is non-negative. Under
    [ExcludedMiddle], the divergence of the exponential density of rate
    [λ] from that of rate [μ] is [ln (λ / μ) + μ / λ - 1], its
    integrand being [ln (λ / μ) f (x) + (μ - λ) x f (x)].

    Original; Cover and Thomas, *Elements of Information Theory*,
    chapter 8, for the statements only.

    Contents:
    1. The divergence
    2. Gibbs' inequality
    3. Exponential densities

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp Ln ImproperExp ImproperLine ImproperAlgebra.
From Quince.Probability Require Import Density ExponentialDensity.
Local Open Scope hierarchy_scope.

(** * 1. The divergence *)

Definition kl_integrand `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x : R) : R
  := if Rle_lt_dec (f x) 0 then 0 else f x * ln (f x / g x).

Example kl_integrand_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (f g : R -> R) (x : R)
  : kl_integrand f g x = if Rle_lt_dec (f x) 0 then 0 else f x * ln (f x / g x) := idpath.

Definition is_kl `{lem : ExcludedMiddle} `{ua : Univalence} (d e : Density) (k : R) : Type
  := is_improper (kl_integrand (dens d) (dens e)) k.

Example is_kl_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (d e : Density) (k : R)
  : is_kl d e k = is_improper (kl_integrand (dens d) (dens e)) k := idpath.

Lemma kl_unique `{lem : ExcludedMiddle} `{ua : Univalence}
    (d e : Density) (k k' : R) : is_kl d e k -> is_kl d e k' -> k = k'.
Proof. exact (improper_unique _ k k'). Qed.

Theorem kl_self `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) : is_kl d d 0.
Proof.
  refine (transport (is_kl d d) _ (improper_ext _ _ _ (fun x => _)
            (improper_scal 0 _ _ (dens_total d)))).
  - cring_paths.
  - unfold kl_integrand. destruct (Rle_lt_dec (dens d x) 0) as [_ | h]; [cring_paths |].
    assert (e : dens d x / dens d x = 1) by (cfield_paths; exact (Rlt_neq _ h)).
    rewrite e, ln_1. cring_paths.
Qed.

(** * 2. Gibbs' inequality *)

Lemma kl_integrand_ge `{lem : ExcludedMiddle} `{ua : Univalence}
    (f g : R -> R) (x : R) (hf : 0 ≤ f x) (hg : 0 < g x)
  : f x - g x ≤ kl_integrand f g x.
Proof.
  unfold kl_integrand. destruct (Rle_lt_dec (f x) 0) as [h | h].
  - exact (Rle_rewrite_r (Rplus_0_l 0) (Rplus_le_compat _ _ _ _ h
             (Ropp_le_0 _ (Rlt_le_incl _ _ hg)))).
  - pose proof (ln_le_sub1 _ (Rdiv_pos _ _ hg h)) as l.
    rewrite (ln_div _ _ hg h) in l. rewrite (ln_div _ _ h hg).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ h) l) as l'.
    assert (e1 : f x * (g x / f x - 1) = g x - f x) by (cfield_paths; exact (Rlt_neq _ h)).
    rewrite e1 in l'.
    refine (Rle_rewrite_l (x := - (g x - f x)) _ (Rle_rewrite_r _ (Ropp_le_contravar _ _ l')));
      cring_paths.
Qed.

Theorem kl_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
    (d e : Density) (he : forall x, 0 < dens e x) (k : R)
  : is_kl d e k -> 0 ≤ k.
Proof.
  intro h.
  refine (improper_le (fun x => dens d x - dens e x) _ 0 k
            (fun x => kl_integrand_ge _ _ x (dens_nonneg d x) (he x)) _ h).
  refine (transport (is_improper _) _ (improper_ext _ _ _ (fun x => _)
            (improper_plus _ _ _ _ (dens_total d) (improper_scal (neg 1) _ _ (dens_total e))))).
  - cring_paths.
  - cring_paths.
Qed.

(** * 3. Exponential densities *)

Section Exponential.

  Lemma exponential_kl_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
      (lam mu : R) (hl : 0 < lam) (hm : 0 < mu) (x : R)
    : kl_integrand (expo lam) (expo mu) x
      = ln (lam / mu) * expo lam x + (mu - lam) * (x * expo lam x).
  Proof.
    unfold kl_integrand. destruct (Rle_lt_dec 0 x) as [x0 | x0].
    - rewrite (expo_above lam x x0), (expo_above mu x x0). unfold exp_decay.
      pose proof (exp_pos (- (lam * x))) as e1. pose proof (exp_pos (- (mu * x))) as e2.
      pose proof (Rmult_lt_0_compat _ _ hl e1) as f0.
      destruct (Rle_lt_dec (lam * exp (- (lam * x))) 0) as [h | _].
      + exact (Empty_rec (Rlt_not_le _ _ f0 h)).
      + rewrite (ln_div _ _ f0 (Rmult_lt_0_compat _ _ hm e2)), (ln_mult _ _ hl e1),
          (ln_mult _ _ hm e2), !ln_exp, (ln_div _ _ hl hm).
        cring_paths.
    - rewrite (expo_below lam x x0).
      destruct (Rle_lt_dec 0 0) as [_ | h]; [cring_paths |].
      exact (Empty_rec (Rlt_irrefl _ h)).
  Qed.

  Theorem exponential_kl `{lem : ExcludedMiddle} `{ua : Univalence}
      (lam mu : R) (hl : 0 < lam) (hm : 0 < mu)
    : is_kl (exponential lam hl) (exponential mu hm) (ln (lam / mu) + mu / lam - 1).
  Proof.
    refine (transport (is_kl (exponential lam hl) (exponential mu hm)) _
              (improper_ext _ _ _ (fun x => (exponential_kl_integrand lam mu hl hm x)^)
                 (improper_plus _ _ _ _ (improper_scal (ln (lam / mu)) _ _ (expo_total lam hl))
                    (improper_scal (mu - lam) _ _ (exponential_mean lam hl))))).
    cfield_paths. exact (Rlt_neq _ hl).
  Qed.

End Exponential.
