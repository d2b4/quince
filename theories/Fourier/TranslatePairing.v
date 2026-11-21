(** The translate pairing [C(v) = ∫ h(x) h(x − v) dx] of an [h] in [L²]. It satisfies
    [‖h − τ_v h‖² = 2 ‖h‖² − 2 C(v)] ([corr_identity]), so it tends to [‖h‖²] as [v → 0] by
    continuity of translation in [L²] ([translate_corr_cv]), and [|C(v)| ≤ ‖h‖²]
    ([translate_corr_bound]).

    Original, following the role of Axler, *Measure, Integration & Real Analysis* (Springer GTM 282,
    2020; author's PDF dated 12 June 2026), 11.74 at [p = 2] in his 11.82 (p. 375).

    Contents:
    1. The pairing and its limit
    2. Examples

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs Dist MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitOrder.
From Quince.Measure Require Import Borel ExtendedReal Measure MeasurableReal Integrable
  IntegralLinear LpIntegrable L2Inner LebesgueBorel IntegralTranslate TranslateContinuous
  LpTranslate.
From Quince.Fourier Require Import GaussApprox.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section TranslatePairing.

  Local Notation en n := (/ INR (S n)).

  (** * 1. The pairing and its limit *)

  Definition translate_corr `{lem : ExcludedMiddle} `{ua : Univalence} (h : R -> R) (v : R) : R
    := integral lebesgue (fun x => h x * h (x - v)).

  Lemma corr_identity `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) `{!IsLp lebesgue 2 h} (v : R)
    : l2_inner lebesgue (fun x => h x - h (x - v)) (fun x => h x - h (x - v))
      = integral lebesgue (fun x => h x * h x) + integral lebesgue (fun x => h x * h x)
        - (translate_corr h v + translate_corr h v).
  Proof.
    pose proof (islp_translate 2 v h) as it.
    pose proof (integrable_square_l2 lebesgue h) as i1.
    pose proof (integrable_square_l2 lebesgue (fun x => h (x - v))) as i2.
    pose proof (integrable_mult_l2 lebesgue h (fun x => h (x - v))) as i3.
    pose proof (integral_translate v (fun x => h x * h x)) as tr.
    pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := i3) (IsIntegrable1 := i3)) as i4.
    pose proof (integrable_opp lebesgue _ (IsIntegrable0 := i4)) as i5.
    pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := i2) (IsIntegrable1 := i5)) as i6.
    unfold l2_inner.
    assert (e : (fun x => (h x - h (x - v)) * (h x - h (x - v)))
                = fun x => h x * h x
                           + (h (x - v) * h (x - v) + - (h x * h (x - v) + h x * h (x - v)))).
    { apply path_forall. intros x. cring_paths. }
    rewrite e.
    rewrite (integral_plus lebesgue (fun x => h x * h x) _ (IsIntegrable1 := i6)).
    rewrite (integral_plus lebesgue (fun x => h (x - v) * h (x - v)) _
               (IsIntegrable0 := i2) (IsIntegrable1 := i5)).
    rewrite (integral_opp lebesgue _).
    rewrite (integral_plus lebesgue (fun x => h x * h (x - v)) _
               (IsIntegrable0 := i3) (IsIntegrable1 := i3)).
    cbv beta in tr. rewrite tr. unfold translate_corr. cring_paths.
  Qed.

  Lemma translate_corr_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) `{!IsLp lebesgue 2 h} (u : R)
    : Un_cv (fun n => translate_corr h (en n * u)) (integral lebesgue (fun x => h x * h x)).
  Proof.
    intros eps pe.
    pose proof Rlt_0_1 as o1.
    pose (s := Rmin 1 eps).
    assert (ps : 0 < s) by (unfold s; apply Rmin_case; assumption).
    assert (h12 : (1 : R) ≤ 2) by linarith.
    pose proof (lp_translate_small 2 h12 h s ps) as k. strip_truncations.
    destruct k as [d [pd kd]].
    pose proof (Un_cv_inv_INR_mult u d pd) as t. strip_truncations. destruct t as [N t].
    refine (tr (N; fun n p => _)).
    pose proof (t n p) as tn. unfold Rdist in *.
    assert (q : forall a : R, a - 0 = a) by (intros a; cring_paths).
    rewrite q in tn.
    pose proof (kd _ tn) as ln.
    pose proof (corr_identity h (en n * u)) as ci.
    rewrite <- (lp_norm_square lebesgue) in ci.
    pose proof (lp_norm_nonneg lebesgue 2 (fun x => h x - h (x - en n * u))) as nn.
    generalize dependent (lp_norm lebesgue 2 (fun x : R => h x - h (x - en n * u))).
    intros r ln ci nn.
    assert (r1 : r ≤ 1) by exact (Rle_trans _ _ _ (Rlt_le_incl _ _ ln) (Rmin_l _ _)).
    assert (r2 : r < eps) by exact (Rlt_le_trans _ _ _ ln (Rmin_r _ _)).
    pose proof (Rmult_le_compat_r _ _ _ nn r1) as sq.
    assert (eq1 : 1 * r = r) by cring_paths. rewrite eq1 in sq.
    pose proof (Rmult_le_pos _ _ nn nn) as sq0.
    generalize dependent (translate_corr h (en n * u)). intros c ci.
    generalize dependent (integral lebesgue (fun x : R => h x * h x)). intros v ci.
    generalize dependent (r * r). intros w sq ci sq0.
    apply Rabs_def1; linarith.
  Qed.

  Lemma translate_corr_bound `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (h : R -> R) `{!IsLp lebesgue 2 h} (v : R)
    : Rabs (translate_corr h v) ≤ integral lebesgue (fun x => h x * h x).
  Proof.
    pose proof (islp_translate 2 v h) as it.
    pose proof (integrable_square_l2 lebesgue h) as i1.
    pose proof (integrable_square_l2 lebesgue (fun x => h (x - v))) as i2.
    pose proof (integrable_mult_l2 lebesgue h (fun x => h (x - v))) as i3.
    pose proof (integral_translate v (fun x => h x * h x)) as tr.
    pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := i3) (IsIntegrable1 := i3)) as i4.
    pose proof (integrable_plus lebesgue _ _ (IsIntegrable0 := i2) (IsIntegrable1 := i4)) as i6.
    assert (e : (fun x => (h x + h (x - v)) * (h x + h (x - v)))
                = fun x => h x * h x
                           + (h (x - v) * h (x - v) + (h x * h (x - v) + h x * h (x - v)))).
    { apply path_forall. intros x. cring_paths. }
    pose proof (integral_nonneg lebesgue (fun x => (h x + h (x - v)) * (h x + h (x - v)))
                  (fun x => Rle_0_sqr _)) as n1.
    rewrite e in n1.
    rewrite (integral_plus lebesgue (fun x => h x * h x) _ (IsIntegrable1 := i6)) in n1.
    rewrite (integral_plus lebesgue (fun x => h (x - v) * h (x - v)) _
               (IsIntegrable0 := i2) (IsIntegrable1 := i4)) in n1.
    rewrite (integral_plus lebesgue (fun x => h x * h (x - v)) _
               (IsIntegrable0 := i3) (IsIntegrable1 := i3)) in n1.
    cbv beta in tr. rewrite tr in n1.
    pose proof (l2_inner_self_nonneg lebesgue (fun x => h x - h (x - v))) as n2.
    rewrite (corr_identity h v) in n2.
    change (integral lebesgue (fun x => h x * h (x - v))) with (translate_corr h v) in n1.
    generalize dependent (translate_corr h v). intros c n1 n2.
    generalize dependent (integral lebesgue (fun x : R => h x * h x)). intros w tr n1 n2.
    apply Rabs_le; linarith.
  Qed.

  (** * 2. Examples *)

  Example translate_corr_at `{lem : ExcludedMiddle} `{ua : Univalence} (h : R -> R) (v : R)
    : translate_corr h v = integral lebesgue (fun x => h x * h (x - v))
    := idpath.

End TranslatePairing.
