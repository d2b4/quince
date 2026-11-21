(** Hölder's inequality. For conjugate exponents [1/p + 1/q = 1], the
    product of an [Lᵖ] function and an [L^q] function is integrable and
    [∫ |f g| ≤ ‖f‖ₚ ‖g‖_q]. Young's inequality at [|f x|/s] and
    [|g x|/t] bounds [∫ |f g|] for every positive [s] and [t]; at
    [s = ‖f‖ₚ] and [t = ‖g‖_q] the bound is [‖f‖ₚ ‖g‖_q], and when one
    norm is zero, letting [s] or [t] shrink makes the integral zero.
    So no almost-everywhere argument is needed.

    Original; Folland, *Real Analysis*, Theorem 6.2, for the statement.
    FormalML states Young's inequality for this purpose but not
    Hölder's.

    Contents:
    1. Integrability of the product
    2. The bound for each scaling
    3. Hölder's inequality

    Layer: Measure.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import RealPower Young.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear LpIntegrable.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

(** A non-negative multiple of every positive [ε] bounds only what is
    at most zero. *)
Lemma le_zero_of_le_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (I K : R) (hK : 0 ≤ K) (h : forall eps, 0 < eps -> I ≤ eps * K)
  : I ≤ 0.
Proof.
  destruct (Rle_lt_dec I 0) as [l | l]; [exact l |].
  assert (hK1 : 0 < K + 1) by (pose proof Rlt_0_1; linarith).
  pose proof (h _ (Rdiv_pos I (K + 1) l hK1)) as H.
  pose proof (Rmult_le_compat_r (K + 1) _ _ (Rlt_le_incl _ _ hK1) H) as H'.
  assert (q1 : I / (K + 1) * K * (K + 1) = I * K) by cfield_lra.
  assert (q2 : I * (K + 1) = I * K + I) by cring_paths.
  rewrite q1, q2 in H'. linarith.
Qed.

(** Young's inequality at [a / s] and [b / t], multiplied by [s t]. *)
Lemma holder_pointwise `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q s t a b : R) (hp : 0 < p) (hq : 0 < q) (hpq : / p + / q = 1)
  (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
  : a * b ≤ s * t / (power s p * p) * power a p + s * t / (power t q * q) * power b q.
Proof.
  pose proof (Rinv_pos s hs) as hs'. pose proof (Rinv_pos t ht) as ht'.
  pose proof (power_pos s p hs). pose proof (power_pos t q ht).
  pose proof (young p q (a / s) (b / t) hp hq hpq (Rmult_le_pos _ _ ha (Rlt_le_incl _ _ hs'))
                (Rmult_le_pos _ _ hb (Rlt_le_incl _ _ ht'))) as Y.
  rewrite (power_mult_distr a (/ s) p ha (Rlt_le_incl _ _ hs')),
    (power_mult_distr b (/ t) q hb (Rlt_le_incl _ _ ht')),
    (power_inv_base s p hs), (power_inv_base t q ht) in Y.
  pose proof (Rmult_le_compat_l (s * t) _ _ (Rlt_le_incl _ _ (Rmult_lt_0_compat s t hs ht)) Y)
    as Y'.
  refine (Rle_rewrite_l _ (Rle_rewrite_r _ Y')); cfield_lra.
Qed.

Example holder_pointwise_one `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q : R) (hp : 0 < p) (hq : 0 < q) (hpq : / p + / q = 1)
  : 0 * 0 ≤ 1 * 1 / (power 1 p * p) * power 0 p + 1 * 1 / (power 1 q * q) * power 0 q.
Proof.
  pose proof Rlt_0_1.
  exact (holder_pointwise p q 1 1 0 0 hp hq hpq Rlt_0_1 Rlt_0_1 (Rle_refl 0) (Rle_refl 0)).
Qed.

Section Holder.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) (p q : R) (hp : 0 < p) (hq : 0 < q).

  (** * 1. Integrability of the product *)

  Theorem integrable_mult_holder `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (hpq : / p + / q = 1)
    (f g : X -> R) `{IsLp0 : !IsLp mu p f} `{IsLp1 : !IsLp mu q g}
    : IsIntegrable mu (fun x => f x * g x).
  Proof.
    refine (integrable_dominated mu _
              (fun x => / p * power (Rabs (f x)) p + / q * power (Rabs (g x)) q) _).
    intros x. pose proof (Rinv_pos p hp) as hp'. pose proof (Rinv_pos q hq) as hq'.
    pose proof (Rmult_le_pos (/ p) _ (Rlt_le_incl _ _ hp') (power_nonneg (Rabs (f x)) p)).
    pose proof (Rmult_le_pos (/ q) _ (Rlt_le_incl _ _ hq') (power_nonneg (Rabs (g x)) q)).
    rewrite (Rabs_pos_eq (/ p * _ + _)) by linarith. rewrite Rabs_mult.
    refine (Rle_rewrite_r _ (young p q _ _ hp hq hpq (Rabs_pos _) (Rabs_pos _))). cring_paths.
  Qed.

  (** * 2. The bound for each scaling *)

  Lemma holder_bound `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (hpq : / p + / q = 1)
    (f g : X -> R) `{IsLp0 : !IsLp mu p f} `{IsLp1 : !IsLp mu q g}
    (s t : R) (hs : 0 < s) (ht : 0 < t)
    : integral mu (fun x => Rabs (f x * g x))
      ≤ s * t / (power s p * p) * lp_integral mu p f + s * t / (power t q * q) * lp_integral mu q g.
  Proof.
    pose proof (integrable_mult_holder hpq f g).
    assert (e : integral mu (fun x => s * t / (power s p * p) * power (Rabs (f x)) p
                                      + s * t / (power t q * q) * power (Rabs (g x)) q)
                = s * t / (power s p * p) * lp_integral mu p f
                  + s * t / (power t q * q) * lp_integral mu q g).
    { rewrite (integral_plus mu _ _), (integral_scal mu _ _), (integral_scal mu _ _). reflexivity. }
    refine (Rle_rewrite_r e (integral_mono mu _ _ _)). intros x. rewrite Rabs_mult.
    exact (holder_pointwise p q s t _ _ hp hq hpq hs ht (Rabs_pos _) (Rabs_pos _)).
  Qed.

  (** * 3. Hölder's inequality *)

  Theorem holder `{lem : ExcludedMiddle} `{ua : Univalence}
    `{IsMeasure0 : !IsMeasure mu} (hpq : / p + / q = 1)
    (f g : X -> R) `{IsLp0 : !IsLp mu p f} `{IsLp1 : !IsLp mu q g}
    : integral mu (fun x => Rabs (f x * g x)) ≤ lp_norm mu p f * lp_norm mu q g.
  Proof.
    pose proof (lp_norm_nonneg mu p f) as ha. pose proof (lp_norm_nonneg mu q g) as hb.
    pose proof (lp_norm_power mu p hp f) as Ea. pose proof (lp_norm_power mu q hq g) as Eb.
    pose proof (lp_integral_nonneg mu p f) as hA. pose proof (lp_integral_nonneg mu q g) as hB.
    pose proof (Rinv_pos p hp) as hp'. pose proof (Rinv_pos q hq) as hq'.
    destruct (Rle_lt_dec (lp_norm mu p f) 0) as [la | la].
    - assert (a0 : lp_norm mu p f = 0) by exact (Rle_antisym _ _ la ha).
      rewrite a0, (power_nonpos_base 0 p (Rle_refl 0)) in Ea. rewrite a0.
      assert (z : 0 * lp_norm mu q g = 0) by cring_paths. rewrite z.
      refine (le_zero_of_le_mult _ (lp_integral mu q g / q)
                (Rmult_le_pos _ _ hB (Rlt_le_incl _ _ hq')) _).
      intros eps heps. refine (Rle_trans _ _ _ (holder_bound hpq f g eps 1 heps Rlt_0_1) _).
      rewrite <- Ea, power_base_one. pose proof (power_pos eps p heps).
      refine (Rle_rewrite_l (x := eps * (lp_integral mu q g / q)) _ (Rle_refl _)). cfield_lra.
    - destruct (Rle_lt_dec (lp_norm mu q g) 0) as [lb | lb].
      + assert (b0 : lp_norm mu q g = 0) by exact (Rle_antisym _ _ lb hb).
        rewrite b0, (power_nonpos_base 0 q (Rle_refl 0)) in Eb. rewrite b0.
        assert (z : lp_norm mu p f * 0 = 0) by cring_paths. rewrite z.
        refine (le_zero_of_le_mult _ (lp_integral mu p f / p)
                  (Rmult_le_pos _ _ hA (Rlt_le_incl _ _ hp')) _).
        intros eps heps. refine (Rle_trans _ _ _ (holder_bound hpq f g 1 eps Rlt_0_1 heps) _).
        rewrite <- Eb, power_base_one. pose proof (power_pos eps q heps).
        refine (Rle_rewrite_l (x := eps * (lp_integral mu p f / p)) _ (Rle_refl _)). cfield_lra.
      + refine (Rle_trans _ _ _ (holder_bound hpq f g _ _ la lb) _).
        rewrite <- Ea, <- Eb.
        pose proof (power_pos _ p la). pose proof (power_pos _ q lb).
        refine (Rle_rewrite_l (x := lp_norm mu p f * lp_norm mu q g) _ (Rle_refl _)).
        assert (e : lp_norm mu p f * lp_norm mu q g
                    = lp_norm mu p f * lp_norm mu q g * (/ p + / q)) by (rewrite hpq; cring_paths).
        refine (e @ _). cfield_lra.
  Qed.

End Holder.

