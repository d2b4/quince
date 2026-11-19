(** Von Neumann's density. For finite measures [mu] and [nu] on [X],
    with [rho = mu + nu], the map [f ↦ ∫ f dnu] on [L²(rho)] is well
    defined, since a [rho]-null set is [nu]-null, linear, and bounded:
    [|∫ f dnu| ≤ ∫ |f| dnu ≤ ∫ |f| drho = ⟨|f|, 1⟩ ≤ ‖f‖ ‖1‖], with
    [1 ∈ L²(rho)] as [rho] is finite. The Riesz representation theorem
    gives [g ∈ L²(rho)] with [∫ f dnu = ∫ f g drho] for every
    [f ∈ L²(rho)], and splitting [rho] gives
    [∫ f (1 - g) dnu = ∫ f g dmu]. Axler bounds the functional by
    Hölder's inequality; the Cauchy–Schwarz inequality of the inner
    product is the same bound. Examples: the functional on the class of
    [0], and the functional on a class computed.

    Original; Axler, *Measure, Integration & Real Analysis* (GTM 282,
    2020, author's PDF dated 2026-06-12), the proof of 9.36,
    displays 9.37–9.39, p. 272, for the statements.

    Contents:
    1. [L²(rho)] inside [L¹(nu)]
    2. The functional
    3. The density

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets
  Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.LinearAlgebra Require Import InnerProductNorm.
From Quince.Algebra Require Import Module ModuleHom.
From Quince.Topology Require Import InnerNorm Hilbert LinearFunctional Riesz.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  AlmostEverywhere IndicatorReal Integrable IntegralLinear IntegralAE LpIntegrable LpSpace
  L2Inner L2Hilbert MeasurePlus.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section VonNeumann.

  Context {X : Type} `{Measurable X} `{!IsSigmaAlgebra X} (mu nu : (X -> HProp) -> ennreal)
    (hmu : mu ⊤ <> infty) (hnu : nu ⊤ <> infty).

  Local Notation rho := (measure_plus mu nu).

  (** * 1. [L²(rho)] inside [L¹(nu)] *)

  Lemma islp_rind_top `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} : IsLp rho 2 (rind ⊤).
  Proof. exact (islp_rind rho ⊤ measurable_top (measure_plus_finite mu nu hmu hnu)). Qed.

  Lemma integrable_of_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      (f : X -> R) `{!IsLp rho 2 f} : IsIntegrable rho f.
  Proof.
    pose proof islp_rind_top.
    refine (integrable_ext rho (fun x => f x * rind ⊤ x) f (fun x => _)).
    rewrite (rind_in ⊤ x tt). cring_paths.
  Qed.

  Lemma integrable_nu_of_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      (f : X -> R) `{!IsLp rho 2 f} : IsIntegrable nu f.
  Proof. pose proof (integrable_of_l2 f). exact (integrable_plus_r mu nu f). Qed.

  Lemma integral_abs_le_l2 `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} (f : X -> R) `{!IsLp rho 2 f}
    : integral nu (fun x => Rabs (f x)) ≤ l2_inner rho (fun x => Rabs (f x)) (rind ⊤).
  Proof.
    pose proof (integrable_of_l2 f).
    assert (e : l2_inner rho (fun x => Rabs (f x)) (rind ⊤) = integral rho (fun x => Rabs (f x))).
    { unfold l2_inner. apply ap. apply path_forall. intros x.
      rewrite (rind_in ⊤ x tt). cring_paths. }
    rewrite e, (integral_measure_plus mu nu (fun x => Rabs (f x))).
    pose proof (integral_nonneg mu (fun x => Rabs (f x)) (fun x => Rabs_pos (f x))).
    linarith.
  Qed.

  (** * 2. The functional *)

  Definition vn_functional `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure1 : !IsMeasure nu} : Lp rho 2 -> R
    := Quotient_rec (lp_rel rho 2) R (fun f => integral nu f)
         (fun f g e => integral_ae_eq nu f g (ae_plus_r mu nu _ e)).

  Example vn_functional_class `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure1 : !IsMeasure nu} (f : LpFun rho 2)
    : vn_functional (lp_class rho 2 f) = integral nu f := idpath.

  Example vn_functional_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      : vn_functional (lp_class rho 2 (lpf_zero rho 2)) = 0
    := integral_zero nu.

  Global Instance ismodulehom_vn_functional `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      : IsModuleHom (R := R) vn_functional.
  Proof.
    split.
    - srapply Quotient_ind2_hprop. intros f g.
      pose proof (integrable_nu_of_l2 f). pose proof (integrable_nu_of_l2 g).
      exact (integral_plus nu f g).
    - intros r. srapply Quotient_ind_hprop. intros f.
      exact (integral_scal nu r f).
  Qed.

  Lemma isbounded_vn_functional `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu}
      : IsBounded (l2_qinner rho) vn_functional.
  Proof.
    pose (one := lp_class rho 2 ({| lp_fun := rind ⊤; lp_fun_islp := islp_rind_top |} : LpFun rho 2)).
    apply tr. exists (inner_norm (l2_qinner rho) one). split.
    - exact (inner_norm_nonneg (l2_qinner rho) one).
    - srapply Quotient_ind_hprop. intros f.
      pose proof (integrable_nu_of_l2 f).
      pose (af := lp_class rho 2 ({| lp_fun := fun x => Rabs (f x) |} : LpFun rho 2)).
      assert (n : inner_norm (l2_qinner rho) af = inner_norm (l2_qinner rho) (lp_class rho 2 f)).
      { unfold inner_norm, InnerProductNorm.ip_norm. apply ap. change (l2_inner rho (fun x => Rabs (f x)) (fun x => Rabs (f x)) = l2_inner rho f f).
        unfold l2_inner. apply ap. apply path_forall. intros x. exact (Rabs_square (f x)). }
      refine (Rle_trans _ _ _ (integral_abs_le nu f) _).
      refine (Rle_trans _ _ _ (integral_abs_le_l2 f) _).
      refine (Rle_trans _ _ _ (Rle_abs _) _).
      change (Rabs (l2_qinner rho af one) ≤ inner_norm (l2_qinner rho) one * inner_norm (l2_qinner rho) (lp_class rho 2 f)).
      rewrite <- n, Rmult_comm. exact (inner_abs_le_norm (l2_qinner rho) af one).
  Qed.

  (** * 3. The density *)

  Theorem vn_density `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} `{HasTrChoice 0 nat}
    : merely {g : X -> R & (IsLp rho 2 g
        * forall f : X -> R, IsLp rho 2 f -> integral nu f = integral rho (fun x => (f x * g x)%hierarchy))%type}.
  Proof.
    destruct (riesz (l2_qinner rho) (IsHilbert0 := ishilbert_l2 rho) vn_functional
                isbounded_vn_functional) as [z hz].
    revert z hz. srapply Quotient_ind_hprop. intros g hz. apply tr.
    exists g. split; [exact _ |]. intros f hf.
    refine (hz (lp_class rho 2 ({| lp_fun := f; lp_fun_islp := hf |} : LpFun rho 2)) @ _).
    change (integral rho (fun x => g x * f x) = integral rho (fun x => f x * g x)).
    apply ap. apply path_forall. intros x. exact (Rmult_comm _ _).
  Qed.

  (** Splitting [rho] in the density's identity. *)
  Lemma vn_identity `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsMeasure0 : !IsMeasure mu} `{IsMeasure1 : !IsMeasure nu} (g : X -> R) `{!IsLp rho 2 g}
    (hg : forall f : X -> R, IsLp rho 2 f -> integral nu f = integral rho (fun x => f x * g x))
    (f : X -> R) `{!IsLp rho 2 f}
    : integral nu (fun x => f x * (1 - g x)) = integral mu (fun x => f x * g x).
  Proof.
    pose proof (integrable_nu_of_l2 f).
    pose proof (integrable_mult_l2 rho f g).
    pose proof (integrable_plus_r mu nu (fun x => f x * g x)).
    pose proof (hg f _) as e. rewrite (integral_measure_plus mu nu _) in e.
    assert (q : (fun x => f x * (1 - g x)) = (fun x => f x + - (f x * g x)))
      by (apply path_forall; intros x; cring_paths).
    rewrite q.
    rewrite (integral_plus nu f (fun x => - (f x * g x))), (integral_opp nu), e. cring_paths.
  Qed.

End VonNeumann.
