(** Differential entropy. With [0 ln 0 = 0], the differential entropy
    of a density [f] is the improper integral of [- f ln f], when it
    exists. The uniform density on [[a, b]] has entropy [ln (b - a)]:
    its integrand is the constant [ln (b - a) / (b - a)] on [(a, b)]
    and vanishes outside [[a, b]]. Under [ExcludedMiddle], the
    exponential density of rate [λ] has entropy [1 - ln λ]: since
    [ln f (x) = ln λ - λ x] for [x ≥ 0], the integrand is
    [λ x f (x) - ln λ f (x)] everywhere, whose integral is [λ] times the
    mean [1 / λ] less [ln λ] times the total mass [1].

    Original; Cover and Thomas, *Elements of Information Theory*,
    chapter 8, for the statements only.

    Contents:
    1. The integrand and the entropy
    2. The uniform density
    3. The exponential density

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Exp Ln ImproperExp Integral IntegralPiecewise ImproperLine ImproperAlgebra
  ImproperPiecewise.
From Quince.Probability Require Import Density UniformDensity ExponentialDensity.
Local Open Scope hierarchy_scope.

(** * 1. The integrand and the entropy *)

Definition xlogx `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) : R := if Rle_lt_dec y 0 then 0 else y * ln y.

Example xlogx_1 `{lem : ExcludedMiddle} `{ua : Univalence} : xlogx 1 = 0.
Proof.
  unfold xlogx. destruct (Rle_lt_dec 1 0) as [_ | _]; [reflexivity |].
  rewrite ln_1. cring_paths.
Qed.

Lemma xlogx_nonpos `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : y ≤ 0 -> xlogx y = 0.
Proof.
  intro h. unfold xlogx. destruct (Rle_lt_dec y 0) as [_ | h'].
  - reflexivity.
  - exact (Empty_rec (Rlt_not_le _ _ h' h)).
Qed.

Lemma xlogx_pos `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : 0 < y -> xlogx y = y * ln y.
Proof.
  intro h. unfold xlogx. destruct (Rle_lt_dec y 0) as [h' | _].
  - exact (Empty_rec (Rlt_not_le _ _ h h')).
  - reflexivity.
Qed.

Definition is_diff_entropy `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) (h : R) : Type
  := is_improper (fun x => - xlogx (dens d x)) h.

Example is_diff_entropy_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) (h : R)
  : is_diff_entropy d h = is_improper (fun x => - xlogx (dens d x)) h := idpath.

Lemma diff_entropy_unique `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) (h h' : R)
  : is_diff_entropy d h -> is_diff_entropy d h' -> h = h'.
Proof. exact (improper_unique _ h h'). Qed.

(** * 2. The uniform density *)

Theorem uniform_entropy `{lem : ExcludedMiddle} `{ua : Univalence} (a b : R) (ab : a < b)
  : is_diff_entropy (uniform a b ab) (ln (b - a)).
Proof.
  pose proof (Rlt_minus_pos _ _ ab) as w0. pose proof (Rlt_le_incl _ _ ab) as ab'.
  set (f := fun x => - xlogx (unif a b x)).
  assert (zero : forall x, unif a b x = 0 -> f x = 0).
  { intros x e. unfold f. rewrite e, (xlogx_nonpos 0 (Rle_refl 0)). cring_paths. }
  assert (inside : forall x, a < x -> x < b -> f x = ln (b - a) / (b - a)).
  { intros x h1 h2. unfold f.
    rewrite (unif_open a b a b (Rle_refl a) (Rle_refl b) x h1 h2), (xlogx_pos _ (Rinv_pos _ w0)),
      (ln_Rinv _ w0).
    cring_paths. }
  pose proof (Riemann_integrable_const (ln (b - a) / (b - a)) a b ab') as pc.
  pose proof (Riemann_integrable_agree_open f _ a b ab' inside pc) as pr.
  refine (transport (is_improper f) _
            (improper_compact f a b (fun x h => zero x (unif_below a b x h))
               (fun x h => zero x (unif_above a b x h)) pr)).
  rewrite (RiemannInt_agree_open f _ a b ab' inside pr pc), RiemannInt_const.
  cfield_paths. exact (Rlt_neq _ w0).
Qed.

(** * 3. The exponential density *)

Section Exponential.

  Lemma expo_entropy_integrand `{lem : ExcludedMiddle} `{ua : Univalence}
      (lam : R) (hl : 0 < lam) (x : R)
    : lam * (x * expo lam x) + - ln lam * expo lam x = - xlogx (expo lam x).
  Proof.
    destruct (Rle_lt_dec 0 x) as [x0 | x0].
    - rewrite (expo_above lam x x0). unfold exp_decay.
      pose proof (exp_pos (- (lam * x))) as e0.
      rewrite (xlogx_pos _ (Rmult_lt_0_compat _ _ hl e0)), (ln_mult _ _ hl e0), ln_exp.
      cring_paths.
    - rewrite (expo_below lam x x0), (xlogx_nonpos 0 (Rle_refl 0)). cring_paths.
  Qed.

  Theorem exponential_entropy `{lem : ExcludedMiddle} `{ua : Univalence}
      (lam : R) (hl : 0 < lam) : is_diff_entropy (exponential lam hl) (1 - ln lam).
  Proof.
    refine (transport (is_diff_entropy (exponential lam hl)) _ (improper_ext _ _ _ (expo_entropy_integrand lam hl)
              (improper_plus _ _ _ _ (improper_scal lam _ _ (exponential_mean lam hl))
                 (improper_scal (- ln lam) _ _ (expo_total lam hl))))).
    cfield_paths. exact (Rlt_neq _ hl).
  Qed.

End Exponential.
