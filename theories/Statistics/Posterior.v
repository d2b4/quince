(** Posterior densities and conjugate families. A prior density [π] on
    the parameter line and the likelihood [L θ = f(x | θ)] of one fixed
    observation [x] give the joint density [π θ L θ], the marginal
    density of the observation

      [m = ∫ π θ L θ dθ]                        ([marginal])

    and the posterior density [π θ L θ / m] ([posterior]), Bayes'
    formula for densities. When the joint density is [c] times a
    probability density [q], with [c ≠ 0], the marginal is [c] and the
    posterior is [q] ([posterior_of_kernel]): a posterior is found by
    recognising its kernel, without computing the integral separately.
    A family of priors indexed by [Par] is conjugate for a family of
    likelihoods indexed by the observations when every posterior with a
    positive marginal is again in the family ([is_conjugate]).

    Original; the definitions follow Gentle, *Theory of Statistics*
    (the author's PDF ©2000–2025), section 4.2, p. 337: "Conjugate
    Priors", there with conditional densities, and the remark above it
    that a posterior can be found without its normalising constant.

    Contents:
    1. The marginal and the posterior
    2. Conjugate families

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel LebesgueBorel Integral
  Integrable IntegralLinear LebesgueRiemann.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Posterior.

  Context `{HasTrChoice 0 nat}.

  (** * 1. The marginal and the posterior *)

  Definition marginal `{lem : ExcludedMiddle} `{ua : Univalence}
      (prior lik : R -> R) : R := integral lebesgue (fun t => prior t * lik t).

  Example marginal_at `{lem : ExcludedMiddle} `{ua : Univalence} (prior lik : R -> R)
    : marginal prior lik = integral lebesgue (fun t => prior t * lik t) := idpath.

  Definition posterior `{lem : ExcludedMiddle} `{ua : Univalence}
      (prior lik : R -> R) (t : R) : R := prior t * lik t / marginal prior lik.

  Example posterior_at `{lem : ExcludedMiddle} `{ua : Univalence} (prior lik : R -> R) (t : R)
    : posterior prior lik t = prior t * lik t / marginal prior lik := idpath.

  (** A joint density [c q] with [∫ q = 1] has marginal [c]. *)
  Theorem marginal_of_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      (prior lik q : R -> R) (c : R) `{!IsMeasurableMap q}
    (hq : integral lebesgue q = 1) (e : forall t, prior t * lik t = c * q t)
    : marginal prior lik = c.
  Proof.
    unfold marginal. rewrite (integral_ext _ _ e), (integral_scal lebesgue c q), hq.
    cring_paths.
  Qed.

  (** And then, for [c ≠ 0], the posterior is [q]. *)
  Theorem posterior_of_kernel `{lem : ExcludedMiddle} `{ua : Univalence}
      (prior lik q : R -> R) (c : R) `{!IsMeasurableMap q}
    (hq : integral lebesgue q = 1) (hc : c <> 0) (e : forall t, prior t * lik t = c * q t)
    : posterior prior lik = q.
  Proof.
    apply path_forall. intro t. unfold posterior.
    rewrite (marginal_of_kernel prior lik q c hq e), (e t).
    transitivity (q t * (c * / c)); [cring_paths |]. rewrite (Rinv_l _ hc). cring_paths.
  Qed.

  (** * 2. Conjugate families *)

  (** Priors [fam p] are conjugate for likelihoods [lik x] when each
      posterior with a positive marginal is some [fam p']. *)
  Definition is_conjugate `{lem : ExcludedMiddle} `{ua : Univalence}
      {Par Obs : Type} (fam : Par -> R -> R) (lik : Obs -> R -> R) : Type
    := forall (p : Par) (x : Obs), 0 < marginal (fam p) (lik x)
         -> {p' : Par & posterior (fam p) (lik x) = fam p'}.

  (** Every family is conjugate for a constant likelihood, which leaves
      a prior of total mass [1] unchanged. *)
  Example is_conjugate_const `{lem : ExcludedMiddle} `{ua : Univalence}
      {Par : Type} (fam : Par -> R -> R)
    `{forall p, IsMeasurableMap (fam p)} (hfam : forall p, integral lebesgue (fam p) = 1)
    : is_conjugate fam (fun (_ : Unit) _ => 1).
  Proof.
    intros p x _. exists p.
    refine (posterior_of_kernel (fam p) _ (fam p) 1 (hfam p) _ (fun t => _)).
    - intro e. pose proof Rlt_0_1 as q. rewrite e in q. exact (Rlt_irrefl _ q).
    - cring_paths.
  Defined. (* data: the posterior's parameter *)

End Posterior.
