(** Densities on the line. A density is a non-negative function whose
    improper integral over the line is [1]. A distribution function of
    a density gives at [x] the improper integral of the density over
    [(-∞, x]]; it is unique, its increment from [x] to [y] is the
    integral of the density over [[x, y]], and so it is increasing. The
    expectation of [g] under a density is the improper integral of [g]
    times the density, when it exists; the mean is the expectation of
    the identity and the variance that of the squared deviation from
    the mean.

    Original; textbook statements (continuous random variables through
    their densities, with Riemann improper integrals).

    Contents:
    1. Densities
    2. Distribution functions
    3. Expectations, means and variances

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import DarbouxSums Integral ImproperLine ImproperPiecewise.
Local Open Scope hierarchy_scope.

(** * 1. Densities *)

Record Density `{lem : ExcludedMiddle} `{ua : Univalence} := {
  dens : R -> R;
  dens_nonneg : forall x, 0 ≤ dens x;
  dens_total : is_improper dens 1
}.
Arguments Build_Density {lem ua} dens dens_nonneg dens_total.

Example dens_total_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (d : Density) : is_improper (dens d) 1 := dens_total d.

(** * 2. Distribution functions *)

Definition is_cdf `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) (F : R -> R) : Type
  := forall x, is_improper_to (dens d) x (F x).

Example is_cdf_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) (F : R -> R)
  : is_cdf d F = forall x, is_improper_to (dens d) x (F x) := idpath.

Lemma cdf_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (d : Density) (F G : R -> R) (hF : is_cdf d F) (hG : is_cdf d G) (x : R)
  : F x = G x.
Proof. exact (improper_to_unique (dens d) x _ _ (hF x) (hG x)). Qed.

Theorem cdf_increment `{lem : ExcludedMiddle} `{ua : Univalence}
  (d : Density) (F : R -> R) (hF : is_cdf d F) (x y : R)
  (pr : Riemann_integrable (dens d) x y)
  : F y - F x = RiemannInt (dens d) x y pr.
Proof.
  rewrite (improper_to_unique (dens d) y _ _ (hF y) (improper_to_shift (dens d) x y _ (hF x) pr)).
  cring_paths.
Qed.

Lemma RiemannInt_dens_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (d : Density) (x y : R) (pr : Riemann_integrable (dens d) x y)
  : 0 ≤ RiemannInt (dens d) x y pr.
Proof.
  pose proof (integrable_le _ x y pr) as xy.
  refine (Rle_rewrite_l (x := 0 * (y - x)) _
            (fst (RiemannInt_is_integral _ x y pr) _
               (lower_sum_one _ x y 0 xy (fun z _ _ => dens_nonneg d z)))).
  cring_paths.
Qed.

Corollary cdf_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (d : Density) (F : R -> R) (hF : is_cdf d F) (x y : R) (xy : x ≤ y)
  : F x ≤ F y.
Proof.
  pose proof (fst (hF y) x xy) as pr.
  pose proof (cdf_increment d F hF x y pr) as e.
  refine (Rle_rewrite_l (Rplus_0_r _) (Rle_rewrite_r (y := F x + (F y - F x)) _
            (Rplus_le_compat_l _ _ _ (Rle_rewrite_r e^ (RiemannInt_dens_nonneg d x y pr))))).
  cring_paths.
Qed.

(** * 3. Expectations, means and variances *)

Definition is_expectation `{lem : ExcludedMiddle} `{ua : Univalence}
  (d : Density) (g : R -> R) (m : R) : Type
  := is_improper (fun x => g x * dens d x) m.

Example is_expectation_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
  (d : Density) (g : R -> R) (m : R)
  : is_expectation d g m = is_improper (fun x => g x * dens d x) m := idpath.

Lemma expectation_unique `{lem : ExcludedMiddle} `{ua : Univalence}
  (d : Density) (g : R -> R) (m m' : R)
  : is_expectation d g m -> is_expectation d g m' -> m = m'.
Proof. exact (improper_unique _ m m'). Qed.

Definition is_mean `{lem : ExcludedMiddle} `{ua : Univalence}
  (d : Density) (mu : R) : Type := is_expectation d (fun x => x) mu.

Example is_mean_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) (mu : R)
  : is_mean d mu = is_improper (fun x => x * dens d x) mu := idpath.

Definition is_variance `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) (mu v : R) : Type
  := prod (is_mean d mu) (is_expectation d (fun x => (x - mu) * (x - mu)) v).

Example is_variance_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) (mu v : R)
  : is_variance d mu v
    = prod (is_mean d mu) (is_expectation d (fun x => (x - mu) * (x - mu)) v) := idpath.

Lemma variance_unique `{lem : ExcludedMiddle} `{ua : Univalence} (d : Density) (mu mu' v v' : R)
  : is_variance d mu v -> is_variance d mu' v' -> v = v'.
Proof.
  intros [m h] [m' h']. destruct (expectation_unique d _ _ _ m m').
  exact (expectation_unique d _ _ _ h h').
Qed.
