(** The Jacobian determinant of a C¹ diffeomorphism
    ([Differential/C1Diffeo]'s [IsC1DiffeoOn U V g h Dg Dh]) is
    measurable on each open [W ⊆ U]: [x ↦ 1_W(x) |det Dg x|] is a
    measurable map into [R] ([measurable_det_real_on]) and into
    [ennreal] ([measurable_det_on]). Its superlevel sets
    [{x ∈ W | t < |det Dg x|}] are open ([isopenvec_det_gt]), and so are
    its sublevel sets [{x ∈ W | |det Dg x| < t}] ([isopenvec_det_lt]), since
    [det ∘ Dg] is continuous at each point of [U]
    (Analysis/ContinuityDet's [continuous_at_vec_det]), and
    Measure/VecGrid makes open sets measurable. Differential/DiffeoLsc
    integrates it term by term. Example: the square bound
    [abs_lt_of_sq_lt] at [0 < 1].

    Original.

    Contents:
    1. Open superlevel and sublevel sets
    2. Measurability
    3. Examples

    Layer: Differential.
    Dependencies: C1Diffeo; Measure SigmaAlgebra, MeasurableMap, Borel,
    ExtendedReal, ExtendedSeries, ExtendedArith, MeasurableExtended,
    MeasurableReal, IndicatorReal, SimpleIntegral, VecSigma, VecGrid;
    Analysis FrechetDerivative, ContinuityVec, ContinuityDet, OpenVec;
    LinearAlgebra DotProduct, Determinant; Algebra FreeModule, Matrix;
    Numbers Linarith; Reals Axioms, Derived, Ring, Order, Inequalities,
    Abs, AbsTriangle, MinMax; Hierarchy Fin, Operations, Notations,
    Orders, Subsets, HPropLattice; HoTT Basics, Types, Truncations,
    ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations Orders Subsets HPropLattice.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix.
From Quince.LinearAlgebra Require Import DotProduct Determinant.
From Quince.Analysis Require Import FrechetDerivative ContinuityVec ContinuityDet OpenVec.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal ExtendedSeries
  ExtendedArith MeasurableExtended MeasurableReal IndicatorReal SimpleIntegral VecSigma VecGrid.
From Quince.Differential Require Import C1Diffeo.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Open superlevel and sublevel sets *)

Lemma abs_lt_of_sq_lt (a b : R) (pb : 0 ≤ b) (q : a * a < b * b) : Rabs a < b.
Proof.
  destruct (Rle_lt_dec b (Rabs a)) as [l | l]; [| exact l].
  apply Empty_rec.
  assert (e : Rabs a * Rabs a = a * a).
  { rewrite <- Rabs_mult. exact (Rabs_pos_eq _ (Rle_0_sqr a)). }
  pose proof (Rmult_le_compat_l _ _ _ pb l) as k1.
  pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos a) l) as k2.
  rewrite e in k2. linarith.
Qed.

Section DetMeasurable.

  Context `{Univalence} `{ExcludedMiddle} {n : nat}
    (U V : fvec (R := R) n -> HProp) (g h : fvec (R := R) n -> fvec n)
    (Dg Dh : fvec (R := R) n -> matrix (R := R) n n) `{!IsC1DiffeoOn U V g h Dg Dh}.

  (** [{x ∈ W | t < |det Dg x|}] is open: [det ∘ Dg] is continuous at
      each point of [U]. *)
  Lemma isopenvec_det_gt (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W) (hW : subset W U)
    (t : R) : IsOpenVec (W ⊓ level_gt (fun x => Rabs (det (Dg x))) t).
  Proof.
    intros x [w l]. change (t < Rabs (det (Dg x))) in l.
    pose (s := Rabs (det (Dg x)) - t).
    assert (ps : 0 < s) by (unfold s; linarith).
    pose proof (oW x w) as b.
    pose proof (continuous_at_vec_det Dg x (diffeo_cont_g x (hW x w)) (s * s)
                  (Rmult_lt_0_compat _ _ ps ps)) as c.
    strip_truncations. destruct b as [r [pr hr]], c as [d [pd hd]].
    apply tr; exists (Rmin r d); split; [exact (Rmin_pos _ _ pr pd) |].
    intros k hk. split.
    - exact (hr k (Rlt_le_trans _ _ _ hk (Rmin_l r d))).
    - pose proof (hd k (Rlt_le_trans _ _ _ hk (Rmin_r r d))) as q.
      change (dot (fun _ : Fin 1 => det (Dg (x + k)) - det (Dg x))
                (fun _ => det (Dg (x + k)) - det (Dg x)) < s * s) in q.
      rewrite dot_fin1 in q.
      pose proof (abs_lt_of_sq_lt _ _ (Rlt_le_incl _ _ ps) q) as a.
      change (t < Rabs (det (Dg (x + k)))).
      pose proof (Rabs_triang (det (Dg x) - det (Dg (x + k))) (det (Dg (x + k)))) as tr'.
      assert (e : det (Dg x) - det (Dg (x + k)) + det (Dg (x + k)) = det (Dg x)) by ring_paths.
      rewrite e, Rabs_minus_sym in tr'. unfold s in a. linarith.
  Qed.

  (** [{x ∈ W | |det Dg x| < t}] is open, by the same continuity. *)
  Lemma isopenvec_det_lt (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W) (hW : subset W U)
    (t : R) : IsOpenVec (W ⊓ level_lt (fun x => Rabs (det (Dg x))) t).
  Proof.
    intros x [w l]. change (Rabs (det (Dg x)) < t) in l.
    pose (s := t - Rabs (det (Dg x))).
    assert (ps : 0 < s) by (unfold s; linarith).
    pose proof (oW x w) as b.
    pose proof (continuous_at_vec_det Dg x (diffeo_cont_g x (hW x w)) (s * s)
                  (Rmult_lt_0_compat _ _ ps ps)) as c.
    strip_truncations. destruct b as [r [pr hr]], c as [d [pd hd]].
    apply tr; exists (Rmin r d); split; [exact (Rmin_pos _ _ pr pd) |].
    intros k hk. split.
    - exact (hr k (Rlt_le_trans _ _ _ hk (Rmin_l r d))).
    - pose proof (hd k (Rlt_le_trans _ _ _ hk (Rmin_r r d))) as q.
      change (dot (fun _ : Fin 1 => det (Dg (x + k)) - det (Dg x))
                (fun _ => det (Dg (x + k)) - det (Dg x)) < s * s) in q.
      rewrite dot_fin1 in q.
      pose proof (abs_lt_of_sq_lt _ _ (Rlt_le_incl _ _ ps) q) as a.
      change (Rabs (det (Dg (x + k))) < t).
      pose proof (Rabs_triang (det (Dg (x + k)) - det (Dg x)) (det (Dg x))) as tr'.
      assert (e : det (Dg (x + k)) - det (Dg x) + det (Dg x) = det (Dg (x + k)))
        by ring_paths.
      rewrite e in tr'. unfold s in a. linarith.
  Qed.

  (** * 2. Measurability *)

  (** The real-valued form, the density of Measure/WithDensity's
      [with_density]. *)
  Lemma measurable_det_real_on (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W)
    (hW : subset W U)
    : IsMeasurableMap (fun x => rind W x * Rabs (det (Dg x))).
  Proof.
    apply measurable_real_of_gt. intros t.
    destruct (Rle_lt_dec 0 t) as [l | l].
    - refine (measurable_ext _ _ _ _ (measurable_vec_isopen _ (isopenvec_det_gt W oW hW t))).
      + intros x [w q]. change (t < Rabs (det (Dg x))) in q.
        change (t < rind W x * Rabs (det (Dg x))). rewrite (rind_in W x w).
        assert (e : 1 * Rabs (det (Dg x)) = Rabs (det (Dg x))) by ring_paths. rewrite e. exact q.
      + intros x q. change (t < rind W x * Rabs (det (Dg x))) in q.
        destruct (LEM (W x) _) as [w | nw].
        * split; [exact w |]. change (t < Rabs (det (Dg x))). rewrite (rind_in W x w) in q.
          assert (e : 1 * Rabs (det (Dg x)) = Rabs (det (Dg x))) by ring_paths.
          rewrite e in q. exact q.
        * rewrite (rind_out W x nw) in q.
          assert (e : 0 * Rabs (det (Dg x)) = 0) by ring_paths. rewrite e in q.
          apply Empty_rec. linarith.
    - refine (measurable_ext ⊤ _ _ _ measurable_top).
      + intros x _. change (t < rind W x * Rabs (det (Dg x))).
        pose proof (Rmult_le_pos _ _ (rind_nonneg W x) (Rabs_pos (det (Dg x)))). linarith.
      + intros x _. exact tt.
  Qed.

  Lemma measurable_det_on (W : fvec (R := R) n -> HProp) (oW : IsOpenVec W) (hW : subset W U)
    : IsMeasurableMap (fun x => indicator W x * of_real (Rabs (det (Dg x)))).
  Proof.
    assert (p : (fun x => indicator W x * of_real (Rabs (det (Dg x))))
                = (fun x => of_real (rind W x * Rabs (det (Dg x))))).
    { apply path_forall; intros x. rewrite <- of_real_rind.
      exact (of_real_mult_nonneg _ _ (rind_nonneg W x)). }
    rewrite p. apply measurable_of_real. exact (measurable_det_real_on W oW hW).
  Qed.

End DetMeasurable.

(** * 3. Examples *)

Example abs_lt_of_sq_lt_one : Rabs 0 < 1.
Proof.
  refine (abs_lt_of_sq_lt 0 1 (Rlt_le_incl _ _ Rlt_0_1) _).
  assert (e : (0 : R) * 0 = 0) by ring_paths. assert (e' : (1 : R) * 1 = 1) by ring_paths.
  rewrite e, e'. exact Rlt_0_1.
Qed.
