(** Images under a C¹ diffeomorphism ([Differential/C1Diffeo]'s
    [IsC1DiffeoOn U V g h Dg Dh]) are measurable. The image [g(E)] of a
    set is never formed; it is [V ⊓ preimage h E], measurable for every
    measurable [E] ([measurable_diffeo_image]): [h] extended by [0] off
    [V] ([diffeo_ext], under [ExcludedMiddle]) is measurable, because the
    part of a coordinate's preimage of an open set inside [V] is open
    (Analysis/OpenSubsets's [isopenvec_preimage], with
    Topology/EuclideanCompact's [isopenvec_cylinder]) and open sets are
    measurable (Measure/VecGrid's [measurable_vec_isopen]). Example:
    [diffeo_ext] is [h] on [V].

    Original, for the change of variables of Lebl, *Basic Analysis II*,
    version 6.3, section 10.7, Theorem 10.7.2 (p. 134).

    Contents:
    1. Measurability of images
    2. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets HPropLattice.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.Analysis Require Import FrechetDerivative OpenVec OpenSubsets.
From Quince.Topology Require Import Space RealMetric EuclideanCompact.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel VecSigma VecGrid.
From Quince.Differential Require Import C1Diffeo.

Local Open Scope hierarchy_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Measurability of images *)

Section DiffeoMeasurable.

  Lemma isopenvec_diffeo_preimage `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
      (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    : IsOpenVec (V ⊓ preimage h W).
  Proof.
    exact (isopenvec_preimage V W h diffeo_open_cod oW
             (fun y v => deriv_continuous _ _ _ (diffeo_deriv_h y v))).
  Qed.

  Definition diffeo_ext `{lem : ExcludedMiddle}
      {n : nat} (V : fvec (R := R) n -> HProp) (h : fvec (R := R) n -> fvec n)
      (y : fvec (R := R) n) : fvec (R := R) n
    := match LEM (V y) _ with inl _ => h y | inr _ => 0 end.

  Lemma measurable_diffeo_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
      (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh} : IsMeasurableMap (diffeo_ext V h).
  Proof.
    apply measurable_into_vec. intros i.
    refine (measurable_into_generated _ _ _). intros O oO.
    pose proof (measurable_vec_isopen _ (isopenvec_diffeo_preimage U V g h Dg Dh _ (isopenvec_cylinder i O oO)))
      as mW.
    destruct (LEM (O 0) _) as [o0 | no0].
    - refine (measurable_ext _ _ _ _
                (measurable_join _ _ mW
                   (measurable_compl _ (measurable_vec_isopen V diffeo_open_cod)))).
      + intros y w. strip_truncations. unfold preimage, diffeo_ext.
        destruct w as [[v hw] | nv].
        * destruct (LEM (V y) _) as [v' | nv]; [exact hw | exact (Empty_rec (nv v))].
        * destruct (LEM (V y) _) as [v' | nv']; [exact (Empty_rec (nv v')) | exact o0].
      + intros y w. unfold preimage, diffeo_ext in w. destruct (LEM (V y) _) as [v | nv].
        * exact (tr (inl (v, w))).
        * exact (tr (inr nv)).
    - refine (measurable_ext _ _ _ _ mW).
      + intros y [v hw]. unfold preimage, diffeo_ext.
        destruct (LEM (V y) _) as [v' | nv]; [exact hw | exact (Empty_rec (nv v))].
      + intros y w. unfold preimage, diffeo_ext in w. destruct (LEM (V y) _) as [v | nv].
        * exact (v, w).
        * exact (Empty_rec (no0 w)).
  Qed.

  Theorem measurable_diffeo_image `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
      (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
      `{IsC1DiffeoOn0 : !IsC1DiffeoOn U V g h Dg Dh}
      (E : fvec (R := R) n -> HProp) (mE : is_measurable E)
    : is_measurable (V ⊓ preimage h E).
  Proof.
    refine (measurable_ext (V ⊓ preimage (diffeo_ext V h) E) _ _ _
              (measurable_meet _ _ (measurable_vec_isopen V diffeo_open_cod)
                 (measurable_diffeo_ext U V g h Dg Dh E mE))).
    - intros y [v e]. refine (v, _). unfold preimage, diffeo_ext in e.
      destruct (LEM (V y) _) as [v' | nv]; [exact e | exact (Empty_rec (nv v))].
    - intros y [v e]. refine (v, _). unfold preimage, diffeo_ext.
      destruct (LEM (V y) _) as [v' | nv]; [exact e | exact (Empty_rec (nv v))].
  Qed.

End DiffeoMeasurable.

(** * 2. Examples *)

Example diffeo_ext_in `{lem : ExcludedMiddle} {n : nat} (V : fvec (R := R) n -> HProp)
  (h : fvec n -> fvec n) (y : fvec n) (v : V y)
  : diffeo_ext V h y = h y.
Proof.
  unfold diffeo_ext. destruct (LEM (V y) _) as [v' | nv]; [reflexivity | exact (Empty_rec (nv v))].
Qed.
