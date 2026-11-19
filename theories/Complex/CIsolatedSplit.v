(** A map holomorphic on a punctured disc about [p] is a principal part at [p]
    plus a map holomorphic at [p] ([isolated_split]), so it has a residue there
    ([isolated_has_residue]). The principal part may be infinite: [exp (1 / (z - p))]
    has residue [1] ([isresidue_exp_inv]), at an essential singularity.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), Definition 9.2.1 and the proof of
    Theorem 9.2.2 (p. 144), read in the authors' PDF on the rendered page. Beck
    moves the path to circles around the singularities by Cauchy's theorem. Here
    the Laurent series of Complex/CLaurent is split into its two parts, so that
    the proof of Complex/CResidueTheorem takes away one singularity at a time.

    Contents:
    1. The Laurent coefficients
    2. The split
    3. The residue
    4. The example of [exp (1 / (z - p))]

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Notations Field CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Archimedean Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Radius Pi Complex ComplexModulus ComplexSeries
  ComplexPowerSeries ComplexExp.
From Quince.Complex Require Import CLimit CDerivative CIntegral CPathIntegral CCircle CWinding
  CPowerRemainder CPowerDerivative CPsIdentity CAnalyticDeriv CAnnulus CLaurent CPrincipalPart
  CPrincipalSeries CResidue CPoleRemoved CCoefficient.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Isolated.

  (** * 1. The Laurent coefficients *)

  (** A map continuous on a circle has an integral there, written as [2πi b]. *)
  Lemma Ccircle_integral_coef `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : C -> C) (c : C) (r : R)
    (hF : forall t, 0 ≤ t -> t ≤ 2 * pi -> C_continuous_at F (Ccircle c r t))
    : {b : C & has_path_integral F (Ccircle c r) (Ccircle' r) 0 (2 * pi) (C_of_R (2 * pi) * Ci * b)}.
  Proof.
    destruct (path_integral_exists F _ _ 0 (2 * pi) nil (Ccircle_piecewise c r) hF) as [I hI].
    exists (/ (C_of_R (2 * pi) * Ci) * I).
    assert (e : C_of_R (2 * pi) * Ci * (/ (C_of_R (2 * pi) * Ci) * I) = I).
    { transitivity ((C_of_R (2 * pi) * Ci * / (C_of_R (2 * pi) * Ci)) * I); [cring_paths |].
      rewrite (decfield_mult_inv _ two_pi_i_neq_0). cring_paths. }
    rewrite e. exact hI.
  Qed.

  (** A derivative at every point off [p] gives a map of derivatives. *)
  Lemma punctured_deriv `{lem : ExcludedMiddle} `{ua : Univalence} (f : C -> C) (p : C) (rho : R)
    (hf : forall z, Cdisc p rho z -> z <> p -> {l : C & C_derivable_pt_lim f z l})
    : {f' : C -> C & holomorphic_on (Cannulus p 0 rho) f f'}.
  Proof.
    assert (hv : forall z, Cmod (z - p) < rho
              -> {l : C & z <> p -> C_derivable_pt_lim f z l}).
    { intros z hz. destruct (C_decpaths z p) as [e | n].
      - exists 0. intro n. destruct (n e).
      - exact ((hf z hz n).1; fun _ => (hf z hz n).2). }
    destruct (C_disc_values p rho _ hv) as [f' hf'].
    exists f'. intros z [z1 z2].
    refine (hf' z z2 _).
    intro e. rewrite e in z1.
    assert (e0 : p - p = (0 : C)) by cring_paths.
    rewrite e0, Cmod_0 in z1. exact (Rlt_irrefl _ z1).
  Qed.

  (** * 2. The split *)

  Theorem isolated_split `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (p : C) (rho : R) (prho : 0 < rho)
    (hf : forall z, Cdisc p rho z -> z <> p -> {l : C & C_derivable_pt_lim f z l})
    : {P : C -> C & {a : C & {h : C -> C & {s : R & ((0 < s)
        * IsPrincipalPart p P a
        * (forall z, Cdisc p s z -> {l : C & C_derivable_pt_lim h z l})
        * (forall z, Cdisc p s z -> z <> p -> (f z = P z + h z)%hierarchy))%type}}}}.
  Proof.
    destruct (punctured_deriv f p rho hf) as [f' hA].
    set (r0 := rho / 2).
    assert (p0 : 0 < r0) by exact (Rhalf_pos _ prho).
    assert (l0 : r0 < rho) by exact (Rhalf_lt_self _ prho).
    pose proof (Rlt_le_incl _ _ p0) as q0.
    pose proof (Rle_refl 0) as h0.
    assert (cont : forall (F F' : C -> C), holomorphic_on (Cannulus p 0 rho) F F'
              -> forall t, 0 ≤ t -> t ≤ 2 * pi -> C_continuous_at F (Ccircle p r0 t)).
    { intros F F' hF t _ _.
      exact (C_derivable_continuous _ _ _ (hF _ (Cannulus_circle p 0 rho r0 t q0 p0 l0))). }
    pose (ca := fun k => Ccircle_integral_coef _ p r0
                           (cont _ _ (Cannulus_div_npow f f' p 0 rho h0 (S k) hA))).
    pose (cb := fun k => Ccircle_integral_coef _ p r0
                           (cont _ _ (Cannulus_mult_npow f f' p 0 rho k hA))).
    pose proof (laurent f f' p 0 rho r0 h0 p0 l0 hA (fun k => (ca k).1) (fun k => (cb k).1)
                  (fun k => (ca k).2) (fun k => (cb k).2)) as L.
    set (a := fun k => (ca k).1) in *.
    set (b := fun k => (cb k).1) in *.
    (** A point at each radius below [rho]. *)
    assert (rad : forall t, 0 < t -> t < rho -> Cannulus p 0 rho (p + C_of_R t)).
    { intros t t0 t1. unfold Cannulus. rewrite (Cmod_radial p t t0). exact (t0, t1). }
    assert (hba : ps_bounded (fun k => Cmod (a k)) r0).
    { destruct (L _ (rad r0 p0 l0)) as [s1 [s2 [[h1 _] _]]].
      pose proof (C_ps_cv_bounded a _ s1 h1) as B.
      rewrite (Cmod_radial p r0 p0) in B. exact B. }
    assert (hbb : ps_entire b).
    { intros r hr.
      pose proof (Rinv_pos r0 p0) as ip.
      assert (pX : 0 < r + / r0) by linarith.
      assert (lX : / r0 < r + / r0) by linarith.
      pose proof (Rinv_pos _ pX) as pt.
      assert (lt : / (r + / r0) < r0).
      { pose proof (Rinv_lt_contravar _ _ ip lX) as K.
        rewrite (Rinv_involutive_pos r0 p0) in K. exact K. }
      set (t := / (r + / r0)) in *.
      destruct (L _ (rad t pt (Rlt_trans _ _ _ lt l0))) as [s1 [s2 [[_ h2] _]]].
      pose proof (C_ps_cv_bounded b _ s2 h2) as B.
      assert (nz : p + C_of_R t - p <> 0).
      { intro e. pose proof (Cmod_radial p t pt) as M. rewrite e, Cmod_0 in M.
        rewrite <- M in pt. exact (Rlt_irrefl _ pt). }
      rewrite (Cmod_inv _ nz), (Cmod_radial p t pt) in B.
      assert (e : / t = r + / r0) by exact (Rinv_involutive_pos _ pX).
      rewrite e in B.
      exact (ps_bounded_le _ _ _ (Rlt_le_incl _ _ hr) (Rlt_le_incl _ _ (ltac:(linarith) : r < r + / r0)) B). }
    destruct (principal_series b hbb p) as [P [hP hPe]].
    destruct (C_ps_sum a r0 hba p) as [h hh].
    destruct (C_ps_deriv_sum a r0 hba p) as [h' hh'].
    pose proof (C_ps_derivable a r0 hba p h h' hh hh') as Dh.
    refine (P; ((cb 0%nat).1; (h; (r0; (p0, hP, fun z hz => (h' z; Dh z hz), fun z hz n => _))))).
    assert (ann : Cannulus p 0 rho z) by exact (Cdist_pos z p n, Rlt_trans _ _ _ hz l0).
    destruct (L z ann) as [s1 [s2 [[h1 h2] e]]].
    rewrite (hPe z s2 n h2), (C_infinite_sum_unique _ _ _ (hh z hz) h1).
    exact e^.
  Qed.

  (** * 3. The residue *)

  Lemma split_residue `{lem : ExcludedMiddle} `{ua : Univalence}
    (f P h : C -> C) (p a : C) (s : R) (ps : 0 < s)
    (hP : IsPrincipalPart p P a)
    (hh : forall z, Cdisc p s z -> {l : C & C_derivable_pt_lim h z l})
    (he : forall z, Cdisc p s z -> z <> p -> f z = P z + h z)
    : IsResidue f p a.
  Proof.
    apply tr. refine (s / 2; (Rhalf_pos _ ps, fun t t0 tl => _)).
    assert (ts : t < s) by exact (Rle_lt_trans _ _ _ tl (Rhalf_lt_self _ ps)).
    pose proof (Rlt_le_incl _ _ t0) as q.
    pose proof (path_integral_linear _ _ 1 _ _ _ _ _ _
                  (snd (fst hP) p t (Ccircle_center_dist p t t0))
                  (Ccircle_integral_disc h p s t q ts hh)) as L.
    assert (e : C_of_R (2 * pi) * Ci * a + 1 * 0 = C_of_R (2 * pi) * Ci * a) by cring_paths.
    rewrite e in L.
    refine (C_has_integral_ext _ _ 0 (2 * pi) _ (fun u => _) L).
    rewrite (he _ (Cdisc_circle p s t u q ts) (Ccircle_center_neq p t u t0)). cring_paths.
  Qed.

  Theorem isolated_has_residue `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (p : C) (rho : R) (prho : 0 < rho)
    (hf : forall z, Cdisc p rho z -> z <> p -> {l : C & C_derivable_pt_lim f z l})
    : {res : C & IsResidue f p res}.
  Proof.
    destruct (isolated_split f p rho prho hf) as [P [a [h [s [[[ps hP] hh] he]]]]].
    exact (a; split_residue f P h p a s ps hP hh he).
  Qed.

  (** * 4. The example of [exp (1 / (z - p))] *)

  Lemma ps_entire_exp `{lem : ExcludedMiddle} `{ua : Univalence} : ps_entire Cexp_coef.
  Proof.
    intros r hr.
    pose proof (C_ps_cv_bounded Cexp_coef _ _ (Cexp_sum (C_of_R r))) as B.
    rewrite Cmod_C_of_R, (Rabs_pos_eq _ (Rlt_le_incl _ _ hr)) in B. exact B.
  Qed.

  Lemma Cexp_coef_0 `{lem : ExcludedMiddle} `{ua : Univalence} : Cexp_coef 0 = 1.
  Proof.
    exact ((C_ps_center _ _ (Cexp_sum 0))^ @ Cexp_0).
  Qed.

  Lemma Cexp_coef_1 `{lem : ExcludedMiddle} `{ua : Univalence} : Cexp_coef 1 = 1.
  Proof.
    pose proof (Cexp_deriv_coef 0) as e.
    rewrite C_ps_deriv_coef_0, Cexp_coef_0, C_of_R_INR_1 in e.
    refine (_ @ e). cring_paths.
  Qed.

  Example isresidue_exp_inv `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : C) : IsResidue (fun z => Cexp (/ (z - p))) p 1.
  Proof.
    pose proof (ps_entire_shift _ ps_entire_exp) as hb.
    destruct (principal_series _ hb p) as [P [hP he]].
    rewrite Cexp_coef_1 in hP.
    destruct (C_ps_entire_sum _ hb) as [T hT].
    refine (split_residue _ P (fun _ => 1) p 1 1 Rlt_0_1 hP
              (fun z _ => (0; C_derivable_pt_lim_const 1 z)) (fun z _ n => _)).
    rewrite (he z _ n (hT _)).
    rewrite (C_ps_first_term Cexp_coef _ _ _ (Cexp_sum _) (hT _)), Cexp_coef_0. cring_paths.
  Qed.

End Isolated.
