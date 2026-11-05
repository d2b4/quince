(** Stokes's theorem on the unit cube. For [g] on [R^(k+1)] whose
    partial [h] along place [i] is continuous,
    [∫_{[0,1]^(k+1)} h = ∫_{[0,1]^k} (g ∘ face(i, 1) - g ∘ face(i, 0))]
    ([integral_unit_cube_partial]), the face [face(i, ρ)] inserting [ρ]
    at place [i] (Differential/VecInsert). Place [i] is brought last by
    Measure/LebesgueVecInvariant's permutation invariance, the last
    coordinate is integrated first by Measure/BoxContinuous's
    [integral_box_continuous_S], and there Analysis/FTC's [FTC_Riemann]
    gives [g ∘ face(i, 1) - g ∘ face(i, 0)]: no change of variables.

    For a [k]-form [w] on [R^(k+1)] whose partials [P (j :: nil)] are
    continuous, Differential/ExtDerivExpand's [ext_deriv_basis] writes
    [d w (e₀, …, e_k)] as [Σᵢ (-1)^i ∂ᵢ w (e without i)], so
    [∫_{[0,1]^(k+1)} d w = Σᵢ (-1)^i ∫_{[0,1]^k} (w ∘ face(i, 1) - w ∘ face(i, 0))]
    on [e without i] ([stokes_unit_cube]), places counted from [0]. The
    divergence theorem on the unit cube ([divergence_unit_cube]) and
    Green's theorem on the unit square ([green_unit_square]) are cases
    of the first formula. Topology/SupContinuous turns the continuity of
    the partials, in the sense of Analysis/FrechetDerivative, into
    continuity for the sup metric.

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), Theorem 5.11, p. 70 (its proof integrates
    [∂gᵢ/∂tᵢ] in [tᵢ] first), and Exercise 5.6 (ii) and (iii), p. 72
    (read on the rendered page), Green's and Gauss's formulas as cases; Hulak, Ramos and de Queiroz,
    "Stokes' Theorem for Smooth Singular Cubes in Lean 4", arXiv
    2605.01028v1, section 2, for the shape: maps on all of [R]ⁿ, faces
    indexed from [0].

    Contents:
    1. The partial along one place
    2. Stokes's theorem on the unit cube
    3. The divergence theorem and Green's theorem
    4. Examples

    Layer: Differential.
    Dependencies: VecInsert, ExtDerivExpand, ExtDeriv, FormPartials,
    Forms; Tensor IteratedPartialsOpen, WedgeOne; Measure BoxContinuous,
    LebesgueVecInvariant, LebesgueVec, VecGrid, VecSigma, IndicatorReal,
    IntegralLinear, Integrable, Measure, MeasurableReal, Borel,
    MeasurableMap, SigmaAlgebra; Topology SupContinuous, CompactBox, Space;
    Analysis FTC, PartialIncrement, ContinuityVec, FrechetDerivative,
    OpenVec, Derivatives, Continuity, FunctionLimits; LinearAlgebra
    DotProduct; Algebra FreeModule, Module; Combinatorics ListSum,
    FiniteSumRing; Reals Axioms, Derived, Ring, Order, Inequalities, Abs,
    Dist, Pow; Hierarchy List, FinSets, FinNat, Operations, Notations,
    Projective; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets FinNat Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist Pow.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives OpenVec FrechetDerivative
  ContinuityVec PartialIncrement FTC.
From Quince.Topology Require Import Space RealMetric CompactBox SupContinuous.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Measure Integrable IntegralLinear
  IndicatorReal VecSigma VecGrid LebesgueVec LebesgueVecInvariant BoxContinuous.
From Quince.Tensor Require Import IteratedPartialsOpen WedgeOne.
From Quince.Differential Require Import Forms FormPartials ExtDeriv ExtDerivExpand VecInsert.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance BoxContinuous.open_vec.

(** * 1. The partial along one place *)

Definition unit_cube `{Funext} (n : nat) : (Fin n -> R) -> HProp := vec_box (fun _ => 0) (fun _ => 1).

(** The converse of Analysis/ChainRule's [derivable_pt_lim_shift] at
    [0]. *)
Lemma derivable_pt_lim_unshift `{Funext} (G : R -> R) (s l : R)
  (h : derivable_pt_lim (fun u => G (s + u)) 0 l) : derivable_pt_lim G s l.
Proof.
  refine (transport (fun F => limit_pt F 0 l) (path_forall _ _ (fun u => _)) h).
  cbn beta. assert (p1 : s + (0 + u) = s + u) by ring_paths.
  assert (p2 : s + 0 = s) by ring_paths.
  rewrite p1, p2. reflexivity.
Qed.

Section Box.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  Lemma rind_unit_cube_permute (n : nat) (e : Fin n <~> Fin n) (x : Fin n -> R)
    : rind (unit_cube n) (fun i => x (e i)) = rind (unit_cube n) x.
  Proof.
    destruct (LEM (unit_cube n x) _) as [p | p].
    - rewrite (rind_in _ _ p). apply rind_in. intro i. exact (p (e i)).
    - rewrite (rind_out _ _ p). apply rind_out. intro q. apply p. intro j.
      exact (transport (fun l => (0 ≤ x l) * (x l ≤ 1)) (eisretr e j) (q (e^-1 j))).
  Qed.

  Theorem integral_unit_cube_partial (k : nat) (i : Fin k.+1) (g h : (Fin k.+1 -> R) -> R)
    `{!IsContinuous h} (hg : forall y, rpartial g y i (h y))
    : integral (lebesgue_vec k.+1) (fun x => rind (unit_cube k.+1) x * h x)
      = integral (lebesgue_vec k)
          (fun t => rind (unit_cube k) t * (g (vec_insert k i 1 t) - g (vec_insert k i 0 t))).
  Proof.
    pose (e := fpick_equiv k i).
    pose proof (continuous_vec_permute e).
    pose proof (continuous_compose (fun x : Fin k.+1 -> R => fun j => x (e j)) h) as ch.
    pose proof (measurable_vec_continuous k.+1 h).
    pose proof (measurable_rind (unit_cube k.+1) (measurable_vec_box k.+1 _ _)).
    refine ((integral_lebesgue_vec_permute k.+1 e _)^ @ _).
    refine (ap (integral (lebesgue_vec k.+1))
              (path_forall _ _ (fun x => ap (fun r => r * _) (rind_unit_cube_permute k.+1 e x)))
            @ _).
    refine (integral_box_continuous_S k (fun x => h (fun j => x (e j))) (IsContinuous0 := ch)
              (fun _ => 0) (fun _ => 1%hierarchy) (fun _ => Rlt_le_incl _ _ Rlt_0_1) @ _).
    apply (ap (integral (lebesgue_vec k))). apply path_forall. intro t. apply ap.
    refine (FTC_Riemann (fun s => g (vec_insert k i s t)) _ _ _ _ _).
    intros s _ _. apply derivable_pt_lim_unshift.
    exact (transport (fun F => derivable_pt_lim F 0 (h (vec_insert k i s t)))
             (path_forall _ _ (fun u => ap g (vec_insert_shift k i s u t)))
             (hg (vec_insert k i s t))).
  Qed.

End Box.

(** * 2. Stokes's theorem on the unit cube *)

Section Stokes.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** A continuous map is integrable on the unit cube, with a factor. *)
  Lemma integrable_unit_cube_scal (n : nat) (c : R) (f : (Fin n -> R) -> R) `{!IsContinuous f}
    : IsIntegrable (lebesgue_vec n) (fun x => c * (rind (unit_cube n) x * f x)).
  Proof.
    pose proof (ismeasure_lebesgue_vec n).
    apply integrable_scal; [exact _ |].
    exact (integrable_box_continuous n f _ _ (fun _ => Rlt_le_incl _ _ Rlt_0_1)).
  Qed.

  (** Sjamaar's Theorem 5.11 for the identity cube, with [w] on all of
      [R^(k+1)]: [∫ d w = Σᵢ (-1)^i (∫ w ∘ face(i, 1) - ∫ w ∘ face(i, 0))]
      on [e without i]. *)
  Theorem stokes_unit_cube {k : nat} (w : form k.+1 k) (P : list (Fin k.+1) -> form k.+1 k)
    (hw : IsFormOn (fun _ => Build_HProp Unit) w)
    (hP : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w P)
    : integral (lebesgue_vec k.+1)
        (fun x => rind (unit_cube k.+1) x
                  * ext_deriv (fun j => P (j :: nil)) x (fun i => fbasis k.+1 i))
      = sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
          * integral (lebesgue_vec k)
              (fun t => rind (unit_cube k) t
                 * (w (vec_insert k i 1 t) (fun l => fbasis k.+1 (fskip k i l))
                    - w (vec_insert k i 0 t) (fun l => fbasis k.+1 (fskip k i l))))).
  Proof.
    pose proof (ismeasure_lebesgue_vec k.+1).
    pose (v := fun (i : Fin k.+1) (l : Fin k) => fbasis k.+1 (fskip k i l)).
    assert (hD : forall j, IsFormOn (fun _ => Build_HProp Unit) (P (j :: nil))).
    { intro j. exact (isformon_partials _ isopenvec_full 1 w P hw hP (j :: nil) (leq_refl 1)). }
    assert (cD : forall i, IsContinuous (fun y => P (i :: nil) y (v i))).
    { intro i. apply iscontinuous_of_continuous_at_vec. intro y.
      exact (continuous_at_vec_coord _ y i (snd (hP (v i)) nil (leq_refl 1) y tt)). }
    transitivity (integral (lebesgue_vec k.+1)
                    (fun x => sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
                       * (rind (unit_cube k.+1) x * P (i :: nil) x (v i))))).
    { apply ap, path_forall. intro x. rewrite (ext_deriv_basis _ _ hD x tt).
      rewrite sum_fin_mult_l. apply sum_fin_ext. intro i. unfold v. ring_paths. }
    rewrite (integral_sum_fin _ k.+1 _ (fun i => integrable_unit_cube_scal k.+1 _ _)).
    apply sum_fin_ext. intro i.
    pose proof (measurable_vec_continuous k.+1 (fun y => P (i :: nil) y (v i))).
    pose proof (measurable_rind (unit_cube k.+1) (measurable_vec_box k.+1 _ _)).
    rewrite integral_scal; [| exact _ | exact _]. apply ap.
    refine (integral_unit_cube_partial k i (fun y => w y (v i)) _ _).
    intro y.
    refine (transport (fun G => rpartial G y i _) (path_forall _ _ (fun z => _))
              (snd (fst (hP (v i))) nil (leq_refl 1) y tt i)).
    exact (fst (fst (hP (v i))) z tt).
  Qed.

End Stokes.

(** * 3. The divergence theorem and Green's theorem *)

Section Cases.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** For a field [F] on [R^(n+1)] with continuous [∂ᵢ Fᵢ], the integral
      of its divergence over the unit cube is the flux through the
      faces. *)
  Corollary divergence_unit_cube {n : nat} (F DF : Fin n.+1 -> (Fin n.+1 -> R) -> R)
    (cF : forall i, IsContinuous (DF i)) (hF : forall i y, rpartial (F i) y i (DF i y))
    : integral (lebesgue_vec n.+1)
        (fun x => rind (unit_cube n.+1) x * sum_fin n.+1 (fun i => DF i x))
      = sum_fin n.+1 (fun i => integral (lebesgue_vec n)
          (fun t => rind (unit_cube n) t * (F i (vec_insert n i 1 t) - F i (vec_insert n i 0 t)))).
  Proof.
    pose proof (ismeasure_lebesgue_vec n.+1).
    transitivity (integral (lebesgue_vec n.+1)
                    (fun x => sum_fin n.+1 (fun i => 1 * (rind (unit_cube n.+1) x * DF i x)))).
    { apply ap, path_forall. intro x. rewrite sum_fin_mult_l. apply sum_fin_ext. intro i.
      ring_paths. }
    rewrite (integral_sum_fin _ n.+1 _ (fun i => integrable_unit_cube_scal n.+1 1 (DF i))).
    apply sum_fin_ext. intro i.
    refine (_ @ integral_unit_cube_partial n i (F i) (DF i) (hF i)).
    apply ap, path_forall. intro x. ring_paths.
  Qed.

  (** Green's theorem on the unit square, for [ω = f dx + g dy]:
      [∬ (∂ₓ g - ∂_y f) = ∫ (g(1, y) - g(0, y)) dy - ∫ (f(x, 1) - f(x, 0)) dx].
      Place [0] of [Fin 2] is [inl (inr tt)] ([x]), place [1] is
      [inr tt] ([y]). *)
  Corollary green_unit_square (f g fy gx : (Fin 2 -> R) -> R)
    `{!IsContinuous fy} `{!IsContinuous gx}
    (hf : forall z, rpartial f z (inr tt) (fy z)) (hg : forall z, rpartial g z (inl (inr tt)) (gx z))
    : integral (lebesgue_vec 2) (fun z => rind (unit_cube 2) z * (gx z - fy z))
      = integral (lebesgue_vec 1)
          (fun t => rind (unit_cube 1) t
             * (g (vec_insert 1 (inl (inr tt)) 1 t) - g (vec_insert 1 (inl (inr tt)) 0 t)))
        - integral (lebesgue_vec 1)
            (fun t => rind (unit_cube 1) t
               * (f (vec_insert 1 (inr tt) 1 t) - f (vec_insert 1 (inr tt) 0 t))).
  Proof.
    pose proof (ismeasure_lebesgue_vec 2).
    pose proof (integrable_unit_cube_scal 2 1 gx) as Ig.
    pose proof (integrable_unit_cube_scal 2 (- 1) fy) as If.
    transitivity (integral (lebesgue_vec 2)
                    (fun z => 1 * (rind (unit_cube 2) z * gx z)
                              + (- 1) * (rind (unit_cube 2) z * fy z))).
    { apply ap, path_forall. intro z. ring_paths. }
    rewrite (integral_plus (lebesgue_vec 2) _ _).
    rewrite <- (integral_unit_cube_partial 1 (inl (inr tt)) g gx hg),
      <- (integral_unit_cube_partial 1 (inr tt) f fy hf).
    pose proof (measurable_vec_continuous 2 gx). pose proof (measurable_vec_continuous 2 fy).
    pose proof (measurable_rind (unit_cube 2) (measurable_vec_box 2 _ _)).
    rewrite !integral_scal; [ring_paths | exact _ | exact _ | exact _ | exact _].
  Qed.

End Cases.

(** * 4. Examples *)

(** The origin is a corner of the unit cube. *)
Example unit_cube_zero `{Funext} : unit_cube 2 (fun _ => 0).
Proof. intro i. exact (Rle_refl _, Rlt_le_incl _ _ Rlt_0_1). Qed.
