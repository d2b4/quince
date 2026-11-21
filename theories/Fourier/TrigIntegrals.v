(** The trigonometric facts on [R] behind the orthonormality of the
    trigonometric system: [sin] and [cos] change sign under [x + π] and have
    period [2π]; [sin (k π) = 0]; the three formulas turning a product into a
    sum; and for a whole number frequency, [∫_{-π}^{π} cos ((k + 1) x) dx = 0] and
    [∫_{-π}^{π} sin (k x) dx = 0], by [FTC_Riemann] with their primitives.

    Original over [Analysis/TrigIdentities], [Tan] and [FTC]. S. Axler, Measure,
    Integration & Real Analysis (GTM 282, 2020), author's PDF dated 12 June 2026,
    11.1, p. 340, names the system these serve and leaves the computation to the
    product formulas.

    Contents:
    1. Period and multiples of pi
    2. Products as sums
    3. The integrals over a period

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Order Inequalities
  Archimedean.
From Quince.Analysis Require Import Derivatives ChainRule TrigSeries TrigDerivative TrigIdentities
  Pi Tan Integral FTC.

Local Open Scope hierarchy_scope.

Section TrigIntegrals.

  (** * 1. Period and multiples of pi *)

  Lemma sin_cos_add_pi `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : (sin (x + pi) = - sin x) * (cos (x + pi) = - cos x).
  Proof.
    pose proof (sin_cos_plus x pi) as [hs hc].
    rewrite sin_pi, cos_pi in hs, hc.
    split.
    - rewrite hs. cring_paths.
    - rewrite hc. cring_paths.
  Qed.

  Lemma sin_cos_two_pi `{lem : ExcludedMiddle} `{ua : Univalence}
      (x : R) : (sin (x + 2 * pi) = sin x) * (cos (x + 2 * pi) = cos x).
  Proof.
    assert (p : x + 2 * pi = (x + pi) + pi) by cring_paths.
    rewrite p.
    split.
    - rewrite (fst (sin_cos_add_pi _)), (fst (sin_cos_add_pi _)). cring_paths.
    - rewrite (snd (sin_cos_add_pi _)), (snd (sin_cos_add_pi _)). cring_paths.
  Qed.

  Lemma sin_INR_pi `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : sin (INR k * pi) = 0.
  Proof.
    induction k as [| k IH].
    - assert (p : INR 0%nat * pi = 0) by (cbn; cring_paths).
      rewrite p. exact sin_0.
    - assert (p : INR k.+1 * pi = INR k * pi + pi) by (cbn; cring_paths).
      rewrite p, (fst (sin_cos_add_pi _)), IH. cring_paths.
  Qed.

  (** * 2. Products as sums *)

  Lemma cos_cos_product `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) : cos a * cos b = (cos (a - b) + cos (a + b)) / 2.
  Proof.
    rewrite (snd (sin_cos_plus a (- b))), (snd (sin_cos_plus a b)),
      (fst (sin_cos_neg b)), (snd (sin_cos_neg b)).
    cfield_paths. repeat split; positivity.
  Qed.

  Lemma sin_sin_product `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) : sin a * sin b = (cos (a - b) - cos (a + b)) / 2.
  Proof.
    rewrite (snd (sin_cos_plus a (- b))), (snd (sin_cos_plus a b)),
      (fst (sin_cos_neg b)), (snd (sin_cos_neg b)).
    cfield_paths. repeat split; positivity.
  Qed.

  Lemma sin_cos_product `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : R) : sin a * cos b = (sin (a + b) + sin (a - b)) / 2.
  Proof.
    rewrite (fst (sin_cos_plus a b)), (fst (sin_cos_plus a (- b))),
      (fst (sin_cos_neg b)), (snd (sin_cos_neg b)).
    cfield_paths. repeat split; positivity.
  Qed.

  (** * 3. The integrals over a period *)

  Local Lemma derivable_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (K x : R) : derivable_pt_lim (fun y => K * y) x K.
  Proof.
    refine (transport (derivable_pt_lim _ x) _ (derivable_pt_lim_scal K idmap x 1 (derivable_pt_lim_id x))).
    cring_paths.
  Qed.

  Local Lemma K_pos `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) : 0 < INR k.+1.
  Proof. exact (INR_lt 0 k.+1 (leq_succ (leq_zero_l k))). Qed.

  Local Lemma K_inv `{lem : ExcludedMiddle} `{ua : Univalence}
      (k : nat) (a : R) : / INR k.+1 * (a * INR k.+1) = a.
  Proof. cfield_paths. repeat split; positivity. Qed.

  Lemma RiemannInt_cos_freq `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
    (pr : Riemann_integrable (fun x => cos (INR k.+1 * x)) (- pi) pi)
    : RiemannInt _ (- pi) pi pr = 0.
  Proof.
    refine (FTC_Riemann (fun x => / INR k.+1 * sin (INR k.+1 * x)) _ _ _ pr _ @ _).
    - intros x _ _.
      refine (transport (derivable_pt_lim _ x) (K_inv k _)
        (derivable_pt_lim_scal _ _ x _
           (derivable_pt_lim_comp _ sin x _ _ (derivable_scale _ x) (derivable_pt_lim_sin _)))).
    - assert (p : INR k.+1 * - pi = - (INR k.+1 * pi)) by cring_paths.
      rewrite p, (fst (sin_cos_neg _)), sin_INR_pi. cring_paths.
  Qed.

  Lemma RiemannInt_sin_freq `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat)
    (pr : Riemann_integrable (fun x => sin (INR k * x)) (- pi) pi)
    : RiemannInt _ (- pi) pi pr = 0.
  Proof.
    destruct k as [| k].
    - refine (FTC_Riemann (fun _ => 0) _ _ _ pr _ @ _).
      + intros x _ _.
        assert (p : INR 0%nat * x = 0) by (cbn; cring_paths).
        rewrite p, sin_0. exact (derivable_pt_lim_const 0 x).
      + cring_paths.
    - refine (FTC_Riemann (fun x => - (/ INR k.+1 * cos (INR k.+1 * x))) _ _ _ pr _ @ _).
      + intros x _ _.
        refine (transport (derivable_pt_lim _ x) _
          (derivable_pt_lim_opp _ x _ (derivable_pt_lim_scal _ _ x _
             (derivable_pt_lim_comp _ cos x _ _ (derivable_scale _ x) (derivable_pt_lim_cos _))))).
        refine (ap neg (K_inv k _) @ _).
        cring_paths.
      + assert (p : INR k.+1 * - pi = - (INR k.+1 * pi)) by cring_paths.
        rewrite p, (snd (sin_cos_neg _)). cring_paths.
  Qed.

End TrigIntegrals.
