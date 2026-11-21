(** The arctangent. On [(- π / 2, π / 2)], where [cos > 0], [tan] has
    derivative [1 + tan² > 0] and so is strictly increasing. It takes
    every value [y]: [sin t - y cos t] is [-1] at [- π / 2] and [1] at
    [π / 2], so it has a zero [t] strictly between, where
    [tan t = y]. [arctan y] is that [t]. Substituting [x = tan t]
    ([Analysis/Tan]) gives [arctan y = ∫₀^y dx / (1 + x²)], so [arctan]
    is a primitive of [1 / (1 + x²)], and [arctan 1 = π / 4] recovers
    [Pi]'s definition of [π].

    Original; textbook statements. Under [ExcludedMiddle], as
    [Analysis/Tan] is.

    Contents:
    1. [tan] on [(- π / 2, π / 2)]
    2. The arctangent
    3. The arctangent as an integral

    Layer: Analysis.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Continuity Derivatives MeanValue Integral Primitive Pi
  IntermediateValue TrigSeries TrigDerivative TrigIdentities CosZero Tan.
Local Open Scope hierarchy_scope.

Section Arctan.

  (** * 1. [tan] on [(- π / 2, π / 2)] *)

  Lemma tan_opp `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : tan (- x) = - tan x.
  Proof. unfold tan. rewrite (fst (sin_cos_neg x)), (snd (sin_cos_neg x)). cring_paths. Qed.

  Lemma tan_strict_incr `{lem : ExcludedMiddle} `{ua : Univalence}
    (x y : R) : - (pi / 2) < x -> x < y -> y < pi / 2 -> tan x < tan y.
  Proof.
    intros a b c.
    assert (hcos : forall t, x ≤ t -> t ≤ y -> cos t <> 0)
      by (intros t p q; apply Rlt_neq, cos_pos_pi_half; linarith).
    refine (strict_incr_of_deriv tan (fun t => 1 + tan t * tan t) x y
              (fun t p q => derivable_continuous_pt _ t _ (derivable_pt_lim_tan t (hcos t p q)))
              (fun t p q => derivable_pt_lim_tan t (hcos t (Rlt_le_incl _ _ p) (Rlt_le_incl _ _ q)))
              (fun t _ _ => one_plus_sqr_pos (tan t)) x y (Rle_refl x) b (Rle_refl y)).
  Qed.

  Lemma tan_inj `{lem : ExcludedMiddle} `{ua : Univalence}
    (x x' : R) : - (pi / 2) < x -> x < pi / 2 -> - (pi / 2) < x' -> x' < pi / 2
    -> tan x = tan x' -> x = x'.
  Proof.
    intros a b c d e. apply Rle_antisym.
    - destruct (Rle_lt_dec x x') as [k | k]; [exact k |].
      pose proof (tan_strict_incr x' x c k b) as l. rewrite e in l.
      exact (Empty_rec (Rlt_irrefl _ l)).
    - destruct (Rle_lt_dec x' x) as [k | k]; [exact k |].
      pose proof (tan_strict_incr x x' a k d) as l. rewrite e in l.
      exact (Empty_rec (Rlt_irrefl _ l)).
  Qed.

  (** [sin t - y cos t] is [-1] at [- π / 2] and [1] at [π / 2]. *)
  Lemma tan_onto_ends `{lem : ExcludedMiddle} `{ua : Univalence} (y : R)
    : (sin (- (pi / 2)) - y * cos (- (pi / 2)) < 0) * (0 < sin (pi / 2) - y * cos (pi / 2)).
  Proof.
    rewrite (fst (sin_cos_neg _)), (snd (sin_cos_neg _)), sin_pi_half, cos_pi_half.
    pose proof Rlt_0_1. split; linarith.
  Qed.

  (** [tan] takes every value on [(- π / 2, π / 2)]. *)
  Definition tan_onto `{lem : ExcludedMiddle} `{ua : Univalence} (y : R)
    : {x : R & ((- (pi / 2) < x) * (x < pi / 2) * (tan x = y))%type}.
  Proof.
    destruct pi_half_bounds as [p _]. destruct (tan_onto_ends y) as [fa fb].
    assert (hab : - (pi / 2) ≤ pi / 2) by linarith.
    destruct (ivt_zero (fun t => sin t - y * cos t) _ _ hab
                (fun t _ _ => continuity_pt_minus _ _ t (continuity_pt_sin t)
                                (continuity_pt_mult _ _ t (continuity_pt_const y t)
                                   (continuity_pt_cos t)))
                (Rlt_le_incl _ _ fa) (Rlt_le_incl _ _ fb)) as [x [[q r] e]].
    cbn beta in e. exists x.
    assert (q' : - (pi / 2) < x).
    { destruct q as [q | q]; [exact q |]. rewrite q, e in fa. exact (Empty_rec (Rlt_irrefl _ fa)). }
    assert (r' : x < pi / 2).
    { destruct r as [r | r]; [exact r |]. rewrite <- r, e in fb. exact (Empty_rec (Rlt_irrefl _ fb)). }
    refine (q', r', _). pose proof (cos_pos_pi_half x q' r') as c.
    assert (e' : sin x = y * cos x)
      by (refine (_ @ ap (fun w => w + y * cos x) e @ _); cring_paths).
    unfold tan. rewrite e'. cfield_paths. exact (Rlt_neq _ c).
  Defined. (* data: the point, which [arctan] reads *)

  (** * 2. The arctangent *)

  Definition arctan `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : R := (tan_onto y).1.

  Lemma arctan_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) : (- (pi / 2) < arctan y) * (arctan y < pi / 2).
  Proof. exact (fst (tan_onto y).2). Qed.

  Theorem tan_arctan `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : tan (arctan y) = y.
  Proof. exact (snd (tan_onto y).2). Qed.

  Theorem arctan_tan `{lem : ExcludedMiddle} `{ua : Univalence}
    (x : R) : - (pi / 2) < x -> x < pi / 2 -> arctan (tan x) = x.
  Proof.
    intros a b. destruct (arctan_bounds (tan x)) as [c d].
    exact (tan_inj _ _ c d a b (tan_arctan (tan x))).
  Qed.

  Example arctan_0 `{lem : ExcludedMiddle} `{ua : Univalence} : arctan 0 = 0.
  Proof.
    destruct pi_half_bounds as [p _].
    refine (ap arctan tan_0^ @ arctan_tan 0 _ _); linarith.
  Qed.

  Theorem arctan_1 `{lem : ExcludedMiddle} `{ua : Univalence} : arctan 1 = pi / 4.
  Proof.
    destruct pi_quarter_bounds as [[p q] _].
    refine (ap arctan tan_pi_quarter^ @ arctan_tan _ _ _); linarith.
  Qed.

  Theorem arctan_opp `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : arctan (- y) = - arctan y.
  Proof.
    destruct (arctan_bounds y) as [a b].
    refine (ap (fun w => arctan (- w)) (tan_arctan y)^ @ ap arctan (tan_opp _)^
            @ arctan_tan _ _ _); linarith.
  Qed.

  (** * 3. The arctangent as an integral *)

  (** By [Tan.primitive_atan_density_tan] over [[0, arctan y]] or
      [[arctan y, 0]]. *)
  Theorem arctan_primitive `{lem : ExcludedMiddle} `{ua : Univalence} (y : R)
    : arctan y = primitive atan_density continuity_atan_density 0 y.
  Proof.
    destruct (arctan_bounds y) as [a b]. destruct pi_half_bounds as [p _].
    assert (hcos : forall t, - (pi / 2) < t -> t < pi / 2 -> cos t <> 0)
      by (intros t u v; exact (Rlt_neq _ (cos_pos_pi_half t u v))).
    destruct (Rle_lt_dec 0 (arctan y)) as [k | k].
    - pose proof (primitive_atan_density_tan 0 _ k
                    (fun t u v => hcos t ltac:(linarith) ltac:(linarith))) as e.
      rewrite tan_0, tan_arctan in e. rewrite e. cring_paths.
    - pose proof (primitive_atan_density_tan _ 0 (Rlt_le_incl _ _ k)
                    (fun t u v => hcos t ltac:(linarith) ltac:(linarith))) as e.
      pose proof (tan_strict_incr _ _ a k p) as hy.
      rewrite tan_0, tan_arctan in e, hy.
      pose proof (cont_integrable atan_density continuity_atan_density y 0 (Rlt_le_incl _ _ hy))
        as pr.
      rewrite (primitive_lt _ _ 0 y hy pr).
      rewrite (primitive_le _ _ y 0 (Rlt_le_incl _ _ hy) pr) in e.
      rewrite e. cring_paths.
  Qed.

  (** For [y ≥ 0], [arctan y] is the integral of [1 / (1 + x²)] over
      [[0, y]]. *)
  Corollary arctan_integral `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) (pr : Riemann_integrable atan_density 0 y)
    : arctan y = RiemannInt atan_density 0 y pr.
  Proof. exact (arctan_primitive y @ primitive_le _ _ 0 y (integrable_le _ _ _ pr) pr). Qed.

  Theorem derivable_pt_lim_arctan `{lem : ExcludedMiddle} `{ua : Univalence}
    (y : R) : derivable_pt_lim arctan y (/ (1 + y * y)).
  Proof.
    exact (derivable_pt_lim_ext _ _ y _ (fun z => (arctan_primitive z)^)
             (derivable_pt_lim_primitive atan_density continuity_atan_density 0 y)).
  Qed.

End Arctan.
