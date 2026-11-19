(** The Neyman–Pearson lemma, part (iii): a most powerful test agrees
    with the Neyman–Pearson test off the tie set. Over densities [p₀],
    [p₁] with respect to [μ], let [δ] be the test [np_test c γ] with
    [c ≥ 0], and [φ] a test of level at most [δ]'s and power at least
    [δ]'s. The pointwise product [(δ - φ)(p₁ - c p₀)] is non-negative
    (Statistics/NeymanPearson's [np_pointwise]) and its integral is

      [(∫ δ p₁ - ∫ φ p₁) - c (∫ δ p₀ - ∫ φ p₀) ≤ 0]

    ([np_gap_integral]), so the integral is [0] and the product vanishes
    [μ]-almost everywhere. Where [p₁ ≠ c p₀] that forces [φ = δ]
    ([np_unique]). Nothing is said on the tie set [{p₁ = c p₀}], where
    [δ] randomises with any [γ] and so does a most powerful [φ]. When
    [c > 0] the same bound forces [φ] to have [δ]'s level
    ([np_unique_level]), and by part (ii) both have the same power
    ([np_unique_power]).

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), Theorem 7.1 (p. 518), part (iii), read for the
    statement, whose proof the PDF leaves blank. The printed (iii) says
    [φ = δ] [μ]-a.e. without excluding the tie set; that holds only off
    it, as stated here.

    Contents:
    1. The integral of the pointwise product
    2. Uniqueness off the tie set

    Layer: Statistics.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  MeasurableReal Integrable IntegralLinear AlmostEverywhere IntegralAE.
From Quince.Statistics Require Import NeymanPearson.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section NeymanPearsonUnique.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal) (p0 p1 : X -> R).

  Local Notation np_test := (np_test p0 p1).
  Local Notation np_gap := (np_gap p0 p1).

  (** * 1. The integral of the pointwise product *)

  (** The pointwise product of [np_pointwise], as a sum of the four
      integrands of level and power. *)
  Lemma np_product_split `{lem : ExcludedMiddle} `{ua : Univalence} (c gam : R) (phi : X -> R)
    : (fun x => (np_test c gam x - phi x) * np_gap c x)
      = fun x => np_test c gam x * p1 x + (- (phi x * p1 x)
          + (- c) * (np_test c gam x * p0 x + - (phi x * p0 x))).
  Proof. apply path_forall. intro x. unfold NeymanPearson.np_gap. cring_paths. Qed.

  Lemma integrable_np_product `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsIntegrable0 : !IsIntegrable mu p0}
      `{IsIntegrable1 : !IsIntegrable mu p1} (c gam : R) (hg : 0 ≤ gam) (hg1 : gam ≤ 1)
    (phi : X -> R) (tphi : IsTest phi)
    : IsIntegrable mu (fun x => (np_test c gam x - phi x) * np_gap c x).
  Proof.
    pose proof (np_test_is_test mu p0 p1 c gam hg hg1) as td.
    pose proof (integrable_test_mult mu _ td p1). pose proof (integrable_test_mult mu _ tphi p1).
    pose proof (integrable_test_mult mu _ td p0). pose proof (integrable_test_mult mu _ tphi p0).
    rewrite np_product_split. exact _.
  Qed.

  Lemma np_gap_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsIntegrable0 : !IsIntegrable mu p0}
      `{IsIntegrable1 : !IsIntegrable mu p1} (c gam : R) (hg : 0 ≤ gam) (hg1 : gam ≤ 1)
    (phi : X -> R) (tphi : IsTest phi)
    : integral mu (fun x => (np_test c gam x - phi x) * np_gap c x)
      = (integral mu (fun x => np_test c gam x * p1 x) - integral mu (fun x => phi x * p1 x))
        - c * (integral mu (fun x => np_test c gam x * p0 x)
               - integral mu (fun x => phi x * p0 x)).
  Proof.
    pose proof (np_test_is_test mu p0 p1 c gam hg hg1) as td.
    pose proof (integrable_test_mult mu _ td p1). pose proof (integrable_test_mult mu _ tphi p1).
    pose proof (integrable_test_mult mu _ td p0). pose proof (integrable_test_mult mu _ tphi p0).
    rewrite np_product_split.
    rewrite integral_plus, integral_plus, integral_opp, integral_scal, integral_plus,
      integral_opp; try exact _.
    cring_paths.
  Qed.

  (** * 2. Uniqueness off the tie set *)

  Section MostPowerful.

    Context (c gam : R) (hc : 0 ≤ c) (hg : 0 ≤ gam) (hg1 : gam ≤ 1) (phi : X -> R).

    Lemma np_product_integral_zero `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{IsIntegrable0 : !IsIntegrable mu p0}
        `{IsIntegrable1 : !IsIntegrable mu p1} (tphi : IsTest phi)
        (hlev : integral mu (fun x => phi x * p0 x)
              ≤ integral mu (fun x => np_test c gam x * p0 x))
        (hpow : integral mu (fun x => np_test c gam x * p1 x)
              ≤ integral mu (fun x => phi x * p1 x))
      : integral mu (fun x => (np_test c gam x - phi x) * np_gap c x) = 0.
    Proof.
      pose proof (integrable_np_product c gam hg hg1 phi tphi).
      pose proof (integral_nonneg mu _ (np_pointwise p0 p1 c gam phi tphi)) as k.
      apply Rle_antisym; [| exact k].
      rewrite (np_gap_integral c gam hg hg1 phi tphi).
      assert (q : 0 ≤ c * (integral mu (fun x => np_test c gam x * p0 x)
                           - integral mu (fun x => phi x * p0 x))).
      { apply Rmult_le_pos; linarith. }
      linarith.
    Qed.

    Theorem np_unique `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{IsIntegrable0 : !IsIntegrable mu p0}
        `{IsIntegrable1 : !IsIntegrable mu p1} (tphi : IsTest phi)
        (hlev : integral mu (fun x => phi x * p0 x)
              ≤ integral mu (fun x => np_test c gam x * p0 x))
        (hpow : integral mu (fun x => np_test c gam x * p1 x)
              ≤ integral mu (fun x => phi x * p1 x))
      : ae mu (fun x => np_gap c x <> 0 -> phi x = np_test c gam x).
    Proof.
      pose proof (integrable_np_product c gam hg hg1 phi tphi).
      refine (ae_mono mu _ _ _ (ae_zero_of_integral mu _
                (np_pointwise p0 p1 c gam phi tphi) (np_product_integral_zero tphi hlev hpow))).
      intros x e ne. cbn in e.
      assert (d : np_test c gam x - phi x = 0).
      { transitivity (((np_test c gam x - phi x) * np_gap c x) * / np_gap c x).
        - transitivity ((np_test c gam x - phi x) * (np_gap c x * / np_gap c x));
            [| cring_paths].
          rewrite (Rinv_l (np_gap c x) ne). cring_paths.
        - rewrite e. cring_paths. }
      linarith.
    Qed.

    Corollary np_unique_power `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{IsIntegrable0 : !IsIntegrable mu p0}
        `{IsIntegrable1 : !IsIntegrable mu p1} (tphi : IsTest phi)
        (hlev : integral mu (fun x => phi x * p0 x)
              ≤ integral mu (fun x => np_test c gam x * p0 x))
        (hpow : integral mu (fun x => np_test c gam x * p1 x)
              ≤ integral mu (fun x => phi x * p1 x))
      : integral mu (fun x => phi x * p1 x) = integral mu (fun x => np_test c gam x * p1 x).
    Proof.
      apply Rle_antisym; [exact (neyman_pearson mu p0 p1 c gam hc hg hg1 phi tphi hlev) |].
      exact hpow.
    Qed.

    Corollary np_unique_level `{lem : ExcludedMiddle} `{ua : Univalence}
        `{IsMeasure0 : !IsMeasure mu} `{IsIntegrable0 : !IsIntegrable mu p0}
        `{IsIntegrable1 : !IsIntegrable mu p1} (tphi : IsTest phi)
        (hlev : integral mu (fun x => phi x * p0 x)
              ≤ integral mu (fun x => np_test c gam x * p0 x))
        (hpow : integral mu (fun x => np_test c gam x * p1 x)
              ≤ integral mu (fun x => phi x * p1 x))
        (hc' : 0 < c)
      : integral mu (fun x => phi x * p0 x) = integral mu (fun x => np_test c gam x * p0 x).
    Proof.
      pose proof (np_product_integral_zero tphi hlev hpow) as z.
      rewrite (np_gap_integral c gam hg hg1 phi tphi) in z.
      apply Rle_antisym; [exact hlev |].
      destruct (Rle_lt_dec (integral mu (fun x => np_test c gam x * p0 x)
                            - integral mu (fun x => phi x * p0 x)) 0) as [l | l].
      - linarith.
      - pose proof (Rmult_lt_0_compat _ _ hc' l). linarith.
    Qed.

  End MostPowerful.

End NeymanPearsonUnique.
