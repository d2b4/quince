(** Stokes's theorem on the unit cube for a form of class [C¹] on an
    open set [W] containing the cube. The clamp [cube_clamp] sends each
    coordinate into [[0, 1]]; it is continuous, lands in the cube, and
    is the identity there. So a map [f] continuous at each point of the
    cube agrees on the cube with [f ∘ cube_clamp], which is continuous
    everywhere ([iscontinuous_clamp]), and under the indicator of the
    cube the two integrate alike. With it StokesBox's
    [integral_unit_cube_partial] needs [g]'s partial only on the cube
    ([integral_unit_cube_partial_on]), and [stokes_unit_cube] holds for
    a form on [W] ([stokes_unit_cube_on]).

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), Theorem 5.11, p. 70, for forms on an open set.

    Contents:
    1. The clamp onto the unit cube
    2. Partials on the cube
    3. Stokes's theorem on the unit cube for a form on [W]
    4. Examples

    Layer: Differential.
    Dependencies: StokesBox, VecInsert, ExtDerivExpand, ExtDeriv,
    FormPartials, FormSums, PullbackPartials, Forms; Tensor
    IteratedPartialsOpen, WedgeOne; Measure BoxContinuous, LebesgueVec,
    LebesgueVecInvariant, VecGrid, VecSigma, IndicatorReal,
    IntegralLinear, Integrable, Measure, MeasurableReal, MeasurableMap,
    SigmaAlgebra, Borel; Topology SupContinuous, CompactBox, RealMetric,
    Space; Analysis FTC, FunctionLimits, Continuity, Derivatives,
    OpenVec, PartialIncrement, FrechetDerivative, ContinuityVec,
    ContinuousPartials; Algebra FreeModule; LinearAlgebra DotProduct;
    Combinatorics ListSum, FiniteSumRing; Reals Axioms, Derived, Ring,
    Order, Inequalities, Abs, MinMax, Dist, Pow; Hierarchy List,
    FinSets, FinNat, Operations, Notations, Projective; HoTT Basics,
    Types, Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets FinNat Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax Dist Pow.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FunctionLimits Continuity Derivatives FTC OpenVec
  PartialIncrement FrechetDerivative ContinuityVec ContinuousPartials.
From Quince.Topology Require Import Space RealMetric CompactBox SupContinuous.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Measure
  Integrable IntegralLinear IndicatorReal VecSigma VecGrid LebesgueVec LebesgueVecInvariant BoxContinuous.
From Quince.Tensor Require Import IteratedPartialsOpen WedgeOne.
From Quince.Differential Require Import Forms FormPartials FormSums ExtDeriv ExtDerivExpand
  VecInsert StokesBox PullbackPartials.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance BoxContinuous.open_vec.

(** * 1. The clamp onto the unit cube *)

Definition cube_clamp (n : nat) (x : fvec (R := R) n) : fvec (R := R) n
  := fun i => clamp 0 1 (x i).

Section Clamp.

  Context `{Funext}.

  Lemma cube_clamp_in (n : nat) (x : fvec (R := R) n) : unit_cube n (cube_clamp n x).
  Proof. intro i. exact (clamp_lo _ _ _, clamp_hi _ _ _ (Rlt_le_incl _ _ Rlt_0_1)). Qed.

  Lemma cube_clamp_id (n : nat) (x : fvec (R := R) n) (p : unit_cube n x)
    : cube_clamp n x = x.
  Proof. apply path_forall. intro i. exact (clamp_id _ _ _ (fst (p i)) (snd (p i))). Qed.

  (** The clamp moves points no farther apart. *)
  Lemma continuous_at_vec_cube_clamp (n : nat) (x : fvec (R := R) n)
    : continuous_at_vec (cube_clamp n) x.
  Proof.
    intros eps pe. apply tr. exists eps. split; [exact pe |]. intros h hh.
    refine (Rle_lt_trans _ _ _ _ hh).
    apply sum_fin_le. intro i.
    apply sq_le_of_abs_le_abs.
    refine (transport (fun r => _ ≤ Rabs r) _ (clamp_dist 0 1 (x i + h i) (x i))).
    change (x i + h i - x i = h i). ring_paths.
  Qed.

  (** A map continuous at each point of the cube, composed with the
      clamp, is continuous. *)
  Lemma iscontinuous_clamp {n : nat} (f : (Fin n -> R) -> R)
    (hf : forall y, unit_cube n y -> continuous_at_vec (fun z (_ : Fin 1) => f z) y)
    : IsContinuous (fun x => f (cube_clamp n x)).
  Proof.
    apply iscontinuous_of_continuous_at_vec. intro x.
    exact (continuous_at_vec_compose (cube_clamp n) (fun z (_ : Fin 1) => f z) x
             (continuous_at_vec_cube_clamp n x) (hf _ (cube_clamp_in n x))).
  Qed.

  (** A point of the cube with a coordinate in [[0, 1]] inserted is a
      point of the cube. *)
  Lemma unit_cube_vec_insert (k : nat) (i : Fin k.+1) (s : R) (t : fvec (R := R) k)
    (ct : unit_cube k t) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    : unit_cube k.+1 (vec_insert k i s t).
  Proof.
    intro j. refine (fskip_cases k i (fun j => (0 ≤ vec_insert k i s t j)
                                              * (vec_insert k i s t j ≤ 1)) _ _ j).
    - rewrite vec_insert_at. exact (s0, s1).
    - intro q. rewrite vec_insert_skip. exact (ct q).
  Qed.

  Context `{ExcludedMiddle}.

  (** Under the indicator of the cube, [f] and [f ∘ cube_clamp] agree. *)
  Lemma rind_unit_cube_clamp {n : nat} (f : (Fin n -> R) -> R) (x : fvec (R := R) n)
    : rind (unit_cube n) x * f (cube_clamp n x) = rind (unit_cube n) x * f x.
  Proof.
    destruct (LEM (unit_cube n x) _) as [p | p].
    - rewrite (cube_clamp_id n x p). reflexivity.
    - rewrite (rind_out _ _ p). ring_paths.
  Qed.

End Clamp.

(** * 2. Partials on the cube *)

Section Box.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** StokesBox's [integral_unit_cube_partial] with [∂ᵢ g = h] only on
      the cube. *)
  Theorem integral_unit_cube_partial_on (k : nat) (i : Fin k.+1) (g h : (Fin k.+1 -> R) -> R)
    `{!IsContinuous h} (hg : forall y, unit_cube k.+1 y -> rpartial g y i (h y))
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
    apply (ap (integral (lebesgue_vec k))). apply path_forall. intro t.
    destruct (LEM (unit_cube k t) _) as [ct | ct]; [| rewrite !(rind_out _ _ ct); ring_paths].
    apply ap.
    refine (FTC_Riemann (fun s => g (vec_insert k i s t)) _ _ _ _ _).
    intros s s0 s1. apply derivable_pt_lim_unshift.
    exact (transport (fun F => derivable_pt_lim F 0 (h (vec_insert k i s t)))
             (path_forall _ _ (fun u => ap g (vec_insert_shift k i s u t)))
             (hg (vec_insert k i s t) (unit_cube_vec_insert k i s t ct s0 s1))).
  Qed.

End Box.

(** * 3. Stokes's theorem on the unit cube for a form on [W] *)

Section Stokes.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** StokesBox's [stokes_unit_cube] for [w] of class [C¹] on an open
      [W] containing the cube. *)
  Theorem stokes_unit_cube_on {k : nat} (W : fvec (R := R) k.+1 -> HProp) (oW : IsOpenVec W)
    (hW : forall y, unit_cube k.+1 y -> W y)
    (w : form k.+1 k) (P : list (Fin k.+1) -> form k.+1 k)
    (hw : IsFormOn W w) (hP : IsFormPartialsOn W 1 w P)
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
    pose (F := fun i y => P (i :: nil) (cube_clamp k.+1 y) (v i)).
    assert (hD : forall j, IsFormOn W (P (j :: nil))).
    { intro j. exact (isformon_partials _ oW 1 w P hw hP (j :: nil) (leq_refl 1)). }
    assert (cF : forall i, IsContinuous (F i)).
    { intro i. apply (iscontinuous_clamp (fun y => P (i :: nil) y (v i))). intros y cy.
      exact (continuous_at_vec_coord _ y i (snd (hP (v i)) nil (leq_refl 1) y (hW y cy))). }
    transitivity (integral (lebesgue_vec k.+1)
                    (fun x => sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
                       * (rind (unit_cube k.+1) x * F i x)))).
    { apply ap, path_forall. intro x.
      destruct (LEM (unit_cube k.+1 x) _) as [cx | cx].
      - rewrite (ext_deriv_basis _ _ hD x (hW x cx)).
        rewrite sum_fin_mult_l. apply sum_fin_ext. intro i. unfold F, v.
        rewrite (cube_clamp_id _ x cx). ring_paths.
      - rewrite (rind_out _ _ cx).
        transitivity (0 * sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i) * F i x));
          [ring_paths |].
        rewrite sum_fin_mult_l. apply sum_fin_ext. intro i. ring_paths. }
    rewrite (integral_sum_fin _ k.+1 _ (fun i => integrable_unit_cube_scal k.+1 _ (F i))).
    apply sum_fin_ext. intro i.
    pose proof (measurable_vec_continuous k.+1 (F i)).
    pose proof (measurable_rind (unit_cube k.+1) (measurable_vec_box k.+1 _ _)).
    rewrite integral_scal; [| exact _ | exact _]. apply ap.
    refine (integral_unit_cube_partial_on k i (fun y => w y (v i)) (F i) _).
    intros y cy. unfold F. rewrite (cube_clamp_id _ y cy).
    refine (rpartial_eq_on W oW (fun z => P nil z (v i)) _ y (hW y cy) i _
              (fst (fst (hP (v i)))) _).
    exact (snd (fst (hP (v i))) nil (leq_refl 1) y (hW y cy) i).
  Qed.

End Stokes.

(** * 4. Examples *)

(** The clamp sends [2] to [1] and [-1] to [0]. *)
Example cube_clamp_one `{Funext}
  : cube_clamp 2 (fun i => match i with inr _ => 1 + 1 | inl _ => - 1 end)
    = fun i => match i with inr _ => 1 | inl _ => 0 end.
Proof.
  apply path_forall. intros [i | []]; unfold cube_clamp.
  - apply clamp_below. apply Rlt_le_incl.
    refine (transport (fun r => - 1 < r) Ropp_0 _). apply Ropp_lt_contravar, Rlt_0_1.
  - apply clamp_above; [exact (Rlt_le_incl _ _ Rlt_0_1) |].
    apply Rlt_le_incl. refine (transport (fun r => r < 1 + 1) (Rplus_0_l 1) _).
    apply Rplus_lt_compat_r, Rlt_0_1.
Qed.
