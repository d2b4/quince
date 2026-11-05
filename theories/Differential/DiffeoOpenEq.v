(** Equality on open sets for a C¹ diffeomorphism
    ([Differential/C1Diffeo]'s [IsC1DiffeoOn U V g h Dg Dh]):
    [λ(V ⊓ preimage h W) = ∫ 1_W |det Dg|] for open [W ⊆ U]
    ([lebesgue_vec_diffeo_open]). Differential/DiffeoOpen gives [≤]. For
    [≥], the inverse [h : V → U] is a C¹ diffeomorphism too
    ([isc1diffeoon_inverse]), and [F = 1_{g(W)} |det Dg ∘ h|]
    ([image_density]) is nonnegative with open superlevel sets in [V]
    ([isopenvec_image_density]); Differential/DiffeoLsc's
    [lintegral_lsc_le] for the inverse bounds [∫_U F ∘ g = ∫_W |det Dg|]
    by [∫_V F |det Dh|], which is [λ(g(W))] since
    [det (Dg (h y)) * det (Dh y) = 1] ([det_jacobian_inverse]).
    Examples: [image_density] unfolded; the inverse's domain is [V].

    Original, following the change of variables of Sjamaar, *Manifolds
    and Differential Forms*, revised 2017 edition, Theorem B.9 (p. 151),
    and Lebl, *Basic Analysis II*, version 6.3, Theorem 10.7.2 (p. 134),
    which state it with the inverse map as hypothesis or conclusion.

    Contents:
    1. The inverse diffeomorphism
    2. The density of the image
    3. Equality on open sets
    4. Examples

    Layer: Differential.
    Dependencies: C1Diffeo, DiffeoMeasurable, DiffeoOpen, DetMeasurable,
    DiffeoLsc; Measure SigmaAlgebra, ExtendedReal, ExtendedSeries,
    ExtendedArith, MeasurableReal, IndicatorReal, SimpleIntegral,
    Integral, IteratedIntegral, VecSigma, VecGrid, LebesgueVec; Analysis
    OpenVec, OpenSubsets; LinearAlgebra Determinant; Algebra FreeModule,
    Matrix; Numbers Linarith; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations,
    Orders, Subsets, HPropLattice, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets HPropLattice Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import Determinant.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSeries ExtendedArith
  MeasurableReal IndicatorReal SimpleIntegral Integral IteratedIntegral VecSigma VecGrid
  LebesgueVec.
From Quince.Differential Require Import C1Diffeo DiffeoMeasurable DiffeoOpen DetMeasurable
  DiffeoLsc.

Local Open Scope hierarchy_scope.

(** * 1. The inverse diffeomorphism *)

Definition isc1diffeoon_inverse `{Funext} {n : nat} (U V : fvec (R := R) n -> HProp)
  (g h : fvec (R := R) n -> fvec n) (Dg Dh : fvec (R := R) n -> matrix (R := R) n n)
  `{!IsC1DiffeoOn U V g h Dg Dh}
  : IsC1DiffeoOn V U h g Dh Dg
  := {| diffeo_open_dom := diffeo_open_cod ;
        diffeo_open_cod := diffeo_open_dom ;
        diffeo_maps_to := diffeo_maps_from ;
        diffeo_maps_from := diffeo_maps_to ;
        diffeo_hg := diffeo_gh ;
        diffeo_gh := diffeo_hg ;
        diffeo_deriv_g := diffeo_deriv_h ;
        diffeo_deriv_h := diffeo_deriv_g ;
        diffeo_cont_g := diffeo_cont_h ;
        diffeo_cont_h := diffeo_cont_g |}.

Section OpenEq.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat}
    (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
    (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) `{!IsC1DiffeoOn U V g h Dg Dh}.

  (** * 2. The density of the image *)

  (** [1_{g(W)} |det Dg ∘ h|] on [V]. *)
  Definition image_density (W : fvec (R := R) n -> HProp) (y : fvec (R := R) n) : R
    := rind (V ⊓ preimage h W) y * Rabs (det (Dg (h y))).

  Lemma image_density_nonneg (W : fvec (R := R) n -> HProp) (y : fvec (R := R) n)
    : 0 ≤ image_density W y.
  Proof. exact (Rmult_le_pos _ _ (rind_nonneg _ y) (Rabs_pos _)). Qed.

  Lemma isopenvec_image_density (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    (hW : subset W U) (t : R) : IsOpenVec (step_set V (image_density W) t).
  Proof.
    destruct (Rle_lt_dec 0 t) as [l | l].
    - refine (transport IsOpenVec (path_subset _ _ _ _)
                (isopenvec_diffeo_preimage U V g h Dg Dh _ (isopenvec_det_gt U V g h Dg Dh W oW hW t))).
      + intros y [v [w q]]. refine (v, _). change (t < image_density W y). unfold image_density.
        rewrite (rind_in _ y (v, w)). change (t < Rabs (det (Dg (h y)))) in q.
        assert (e : 1 * Rabs (det (Dg (h y))) = Rabs (det (Dg (h y)))) by ring_paths.
        rewrite e. exact q.
      + intros y [v q]. change (t < image_density W y) in q. unfold image_density in q.
        destruct (LEM (W (h y)) _) as [w | nw].
        * refine (v, (w, _)). change (t < Rabs (det (Dg (h y)))). rewrite (rind_in _ y (v, w)) in q.
          assert (e : 1 * Rabs (det (Dg (h y))) = Rabs (det (Dg (h y)))) by ring_paths.
          rewrite e in q. exact q.
        * rewrite (rind_out _ y (fun s => nw (snd s))) in q.
          assert (e : 0 * Rabs (det (Dg (h y))) = 0) by ring_paths. rewrite e in q.
          apply Empty_rec. linarith.
    - refine (transport IsOpenVec (path_subset V _ _ _) diffeo_open_cod).
      + intros y v. refine (v, _). change (t < image_density W y).
        pose proof (image_density_nonneg W y). linarith.
      + intros y [v _]. exact v.
  Qed.

  (** * 3. Equality on open sets *)

  Theorem lebesgue_vec_diffeo_open (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    (hW : subset W U)
    : lebesgue_vec n (V ⊓ preimage h W)
      = lintegral (lebesgue_vec n) (fun x => indicator W x * of_real (Rabs (det (Dg x)))).
  Proof.
    apply (antisymmetry (≤)); [exact (lebesgue_vec_open_le U V g h Dg Dh W oW hW) |].
    pose proof (isc1diffeoon_inverse U V g h Dg Dh) as inv.
    pose proof (lintegral_lsc_le V U h g Dh Dg (image_density W) (image_density_nonneg W)
                  (isopenvec_image_density W oW hW)) as lsc.
    refine (transitivity (lintegral_mono (lebesgue_vec n) _ _ _) (transitivity lsc _)).
    - intros x. destruct (LEM (W x) _) as [w | nw].
      + pose proof (hW x w) as u.
        rewrite (indicator_in W x w), (indicator_in U x u), !ennreal_mult_one_l.
        apply of_real_le. unfold image_density. rewrite (diffeo_hg x u).
        rewrite (rind_in _ (g x) (diffeo_maps_to x u, transport W (diffeo_hg x u)^ w)).
        assert (e : 1 * Rabs (det (Dg x)) = Rabs (det (Dg x))) by ring_paths.
        rewrite e. exact (Rle_refl _).
      + rewrite (indicator_out W x nw), ennreal_mult_zero_l. exact (zero_le _).
    - rewrite <- (lintegral_indicator_one (lebesgue_vec n) _
                   (measurable_diffeo_image U V g h Dg Dh W (measurable_vec_isopen W oW))).
      apply lintegral_mono. intros y. destruct (LEM (V y) _) as [v | nv].
      2:{ rewrite (indicator_out V y nv), ennreal_mult_zero_l. exact (zero_le _). }
      rewrite (indicator_in V y v), ennreal_mult_one_l. unfold image_density.
      destruct (LEM (W (h y)) _) as [w | nw].
      + rewrite (indicator_in _ y (v, w)), (rind_in _ y (v, w)), <- of_real_one.
        apply of_real_le.
        pose proof (det_jacobian_inverse U V g h Dg Dh (h y) (diffeo_maps_from y v)) as d.
        rewrite (diffeo_gh y v) in d.
        assert (e : 1 * Rabs (det (Dg (h y))) * Rabs (det (Dh y))
                    = Rabs (det (Dg (h y)) * det (Dh y))) by (rewrite Rabs_mult; ring_paths).
        rewrite e, d, (Rabs_pos_eq 1 (Rlt_le_incl _ _ Rlt_0_1)). exact (Rle_refl 1).
      + rewrite (rind_out _ y (fun s => nw (snd s))).
        assert (e : 0 * Rabs (det (Dg (h y))) * Rabs (det (Dh y)) = 0) by ring_paths.
        rewrite e, of_real_zero. exact (zero_le _).
  Qed.

  (** * 4. Examples *)

  Example image_density_at (W : fvec (R := R) n -> HProp) (y : fvec (R := R) n)
    : image_density W y = rind (V ⊓ preimage h W) y * Rabs (det (Dg (h y))) := idpath.

  Example inverse_open_dom
    : @diffeo_open_dom _ n V U h g Dh Dg (isc1diffeoon_inverse U V g h Dg Dh)
      = diffeo_open_cod := idpath.

End OpenEq.
