(** The uniform density on [[a, b]], for [a < b]: [1 / (b - a)] on the
    interval and [0] outside. It agrees with a constant on [(a, b)] and
    vanishes outside [[a, b]], so it has total mass [1]; its
    distribution function is [0] up to [a], [(x - a) / (b - a)] on
    [[a, b]] and [1] after [b]. Under [ExcludedMiddle], by the
    primitives [x² / (2 (b - a))] and [(x - m)³ / (3 (b - a))], its
    mean is [m = (a + b) / 2] and its variance [(b - a)² / 12],
    written [(b - a)² / (3 · 4)].

    Original; textbook statements.

    Contents:
    1. The density
    2. The distribution function
    3. Mean and variance

    Layer: Probability.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Ring CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Analysis Require Import Continuity Derivatives Integral IntegralAdditive
  IntegralPiecewise ImproperLine ImproperPiecewise.
From Quince.Probability Require Import Density.
Local Open Scope hierarchy_scope.

Section Uniform.

  Context (a b : R) (ab : a < b).

  (** * 1. The density *)

  Definition unif `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R
    := if Rle_lt_dec a x then (if Rle_lt_dec x b then / (b - a) else 0) else 0.

  Example unif_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : unif x = if Rle_lt_dec a x then (if Rle_lt_dec x b then / (b - a) else 0) else 0
    := idpath.

  Let ab' : a ≤ b := Rlt_le_incl _ _ ab.
  Let w0 `{ua : Univalence} : 0 < b - a := Rlt_minus_pos _ _ ab.

  Lemma unif_below `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : x < a -> unif x = 0.
  Proof.
    intro h. unfold unif. destruct (Rle_lt_dec a x) as [h' | _].
    - exact (Empty_rec (Rlt_not_le _ _ h h')).
    - reflexivity.
  Qed.

  Lemma unif_above `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : b < x -> unif x = 0.
  Proof.
    intro h. unfold unif. destruct (Rle_lt_dec a x) as [_ | _]; [| reflexivity].
    destruct (Rle_lt_dec x b) as [h' | _].
    - exact (Empty_rec (Rlt_not_le _ _ h h')).
    - reflexivity.
  Qed.

  Lemma unif_inside `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : a ≤ x -> x ≤ b -> unif x = / (b - a).
  Proof.
    intros h1 h2. unfold unif. destruct (Rle_lt_dec a x) as [_ | h].
    - destruct (Rle_lt_dec x b) as [_ | h]; [reflexivity |].
      exact (Empty_rec (Rlt_not_le _ _ h h2)).
    - exact (Empty_rec (Rlt_not_le _ _ h h1)).
  Qed.

  Lemma unif_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : 0 ≤ unif x.
  Proof.
    pose proof (Rlt_le_incl _ _ (Rinv_pos _ w0)) as p. unfold unif.
    destruct (Rle_lt_dec a x); [destruct (Rle_lt_dec x b) |]; first [exact p | exact (Rle_refl 0)].
  Qed.

  Lemma unif_open `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : R) (au : a ≤ u) (vb : v ≤ b) (x : R) (h1 : u < x) (h2 : x < v)
    : unif x = / (b - a).
  Proof.
    exact (unif_inside x (Rle_trans _ _ _ au (Rlt_le_incl _ _ h1))
             (Rle_trans _ _ _ (Rlt_le_incl _ _ h2) vb)).
  Qed.

  Lemma unif_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : R) (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ b)
    : Riemann_integrable unif u v.
  Proof.
    exact (Riemann_integrable_agree_open unif _ u v uv (unif_open u v au vb)
             (Riemann_integrable_const (/ (b - a)) u v uv)).
  Qed.

  Lemma RiemannInt_unif `{lem : ExcludedMiddle} `{ua : Univalence}
      (u v : R) (au : a ≤ u) (vb : v ≤ b) (pr : Riemann_integrable unif u v)
    : RiemannInt unif u v pr = (v - u) / (b - a).
  Proof.
    pose proof (integrable_le _ u v pr) as uv.
    rewrite (RiemannInt_agree_open unif _ u v uv (unif_open u v au vb) pr
               (Riemann_integrable_const (/ (b - a)) u v uv)), RiemannInt_const.
    cring_paths.
  Qed.

  Lemma unif_total `{lem : ExcludedMiddle} `{ua : Univalence} : is_improper unif 1.
  Proof.
    pose proof (unif_integrable a b (Rle_refl a) ab' (Rle_refl b)) as pr.
    refine (transport (is_improper unif) _ (improper_compact unif a b unif_below unif_above pr)).
    rewrite (RiemannInt_unif a b (Rle_refl a) (Rle_refl b) pr).
    cfield_paths. exact (Rlt_neq _ w0).
  Qed.

  Definition uniform `{lem : ExcludedMiddle} `{ua : Univalence}
      : Density := Build_Density unif unif_nonneg unif_total.

  Example uniform_dens `{lem : ExcludedMiddle} `{ua : Univalence} : dens uniform = unif := idpath.

  (** * 2. The distribution function *)

  Definition unif_cdf `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : R
    := if Rle_lt_dec x a then 0 else if Rle_lt_dec x b then (x - a) / (b - a) else 1.

  Example unif_cdf_unfold `{lem : ExcludedMiddle} `{ua : Univalence} (x : R)
    : unif_cdf x = if Rle_lt_dec x a then 0 else if Rle_lt_dec x b then (x - a) / (b - a) else 1
    := idpath.

  Lemma unif_cdf_mid `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) (ax : a ≤ x) (xb : x ≤ b)
    : is_improper_to unif x ((x - a) / (b - a)).
  Proof.
    pose proof (unif_integrable a x (Rle_refl a) ax xb) as pr.
    refine (transport (is_improper_to unif x) _
              (improper_to_shift unif a x 0 (improper_to_zero unif a unif_below) pr)).
    rewrite (RiemannInt_unif a x (Rle_refl a) xb pr). cring_paths.
  Qed.

  Theorem uniform_cdf `{lem : ExcludedMiddle} `{ua : Univalence} : is_cdf uniform unif_cdf.
  Proof.
    intro x. unfold unif_cdf. destruct (Rle_lt_dec x a) as [xa | ax].
    - exact (improper_to_zero unif x (fun y hy => unif_below y (Rlt_le_trans _ _ _ hy xa))).
    - destruct (Rle_lt_dec x b) as [xb | bx].
      + exact (unif_cdf_mid x (Rlt_le_incl _ _ ax) xb).
      + pose proof (Rlt_le_incl _ _ bx) as bx'.
        pose proof (zero_integrable unif b x bx' (fun y h1 _ => unif_above y h1)) as pr.
        refine (transport (is_improper_to unif x) _
                  (improper_to_shift unif b x _ (unif_cdf_mid b ab' (Rle_refl b)) pr)).
        rewrite (RiemannInt_zero_open unif b x bx' (fun y h1 _ => unif_above y h1) pr).
        cfield_paths. exact (Rlt_neq _ w0).
  Qed.

  (** * 3. Mean and variance *)


  Definition unif_mean `{lem : ExcludedMiddle} `{ua : Univalence} : R := (a + b) / 2.

  Example unif_mean_unfold `{lem : ExcludedMiddle} `{ua : Univalence}
      : unif_mean = (a + b) / 2 := idpath.

  Lemma derivable_lin `{lem : ExcludedMiddle} `{ua : Univalence}
      (c x : R) : derivable_pt_lim (fun y => y - c) x (1 - 0).
  Proof. exact (derivable_pt_lim_minus _ _ x _ _ (derivable_pt_lim_id x) (derivable_pt_lim_const c x)). Qed.

  Theorem uniform_mean `{lem : ExcludedMiddle} `{ua : Univalence} : is_mean uniform unif_mean.
  Proof.
    pose proof w0 as w0'.
    set (c := / (b - a)). pose proof Rlt_0_2 as p2.
    pose proof (fun x => derivable_pt_lim_mult _ _ x _ _ (derivable_lin 0 x) (derivable_pt_lim_const c x))
      as dh.
    assert (e0 : forall x, x * / (b - a) = (x - 0) * c) by (intro x; unfold c; cring_paths).
    refine (transport (is_improper _) _
              (improper_compact_primitive _ (fun y => (y - 0) * c)
                 (fun y => c / 2 * ((y - 0) * (y - 0))) a b ab'
                 (fun x h => ap (fun z => x * z) (unif_below x h) @ ring_mult_0_r x)
                 (fun x h => ap (fun z => x * z) (unif_above x h) @ ring_mult_0_r x)
                 (fun x h1 h2 => ap (fun z => x * z) (unif_open a b (Rle_refl a) (Rle_refl b) x h1 h2)
                                 @ e0 x)
                 (fun x => derivable_continuous_pt _ x _ (dh x)) (fun x => _))).
    - unfold unif_mean, c. cfield_paths; repeat split; apply Rlt_neq; assumption.
    - refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_scal (c / 2) _ x _
                (derivable_pt_lim_mult _ _ x _ _ (derivable_lin 0 x) (derivable_lin 0 x)))).
      cfield_paths. exact (Rlt_neq _ p2).
  Qed.

  Theorem uniform_variance `{lem : ExcludedMiddle} `{ua : Univalence}
      : is_variance uniform unif_mean ((b - a) * (b - a) / (3 * 4)).
  Proof.
    refine (uniform_mean, _).
    pose proof w0 as w0'.
    set (c := / (b - a)). set (m := unif_mean). pose proof Rlt_0_2 as p2.
    pose proof (Rplus_lt_0_compat _ _ Rlt_0_1 p2 : 0 < 3) as p3.
    pose proof (fun x => derivable_pt_lim_mult _ _ x _ _
                  (derivable_pt_lim_mult _ _ x _ _ (derivable_lin m x) (derivable_lin m x))
                  (derivable_pt_lim_const c x)) as dh.
    refine (transport (is_improper _) _
              (improper_compact_primitive _ (fun y => (y - m) * (y - m) * c)
                 (fun y => c / 3 * ((y - m) * (y - m) * (y - m))) a b ab'
                 (fun x h => ap (fun z => (x - m) * (x - m) * z) (unif_below x h) @ ring_mult_0_r _)
                 (fun x h => ap (fun z => (x - m) * (x - m) * z) (unif_above x h) @ ring_mult_0_r _)
                 (fun x h1 h2 => ap (fun z => (x - m) * (x - m) * z)
                                   (unif_open a b (Rle_refl a) (Rle_refl b) x h1 h2))
                 (fun x => derivable_continuous_pt _ x _ (dh x)) (fun x => _))).
    - pose proof (Rplus_lt_0_compat _ _ Rlt_0_1 p3 : 0 < 4) as p4.
      unfold m, unif_mean, c. cfield_paths; repeat split; apply Rlt_neq; assumption.
    - refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_scal (c / 3) _ x _
                (derivable_pt_lim_mult _ _ x _ _
                   (derivable_pt_lim_mult _ _ x _ _ (derivable_lin m x) (derivable_lin m x))
                   (derivable_lin m x)))).
      cfield_paths. exact (Rlt_neq _ p3).
  Qed.

End Uniform.
