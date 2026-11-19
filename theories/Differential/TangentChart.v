(** A derivation at [p] read in a chart. For a chart [i] at [p] with
    [c = φᵢ(p)], an open ball [B(c, r) ⊆ Vcᵢ] and [0 < ρ < r], let [β]
    be Differential/ChartBump's [chart_bump i c ρ], and [Yⱼ] the
    coordinate [yⱼ - cⱼ] cut off by the same bump ([chart_coord], by
    Differential/ChartExtend's [chart_extend]). Then a
    derivation [X] at [p] satisfies

      [β(p) X f = Σⱼ ∂ⱼ(f ∘ ψᵢ)(c) X(Yⱼ)]

    ([derivation_chart_expand]), so [X] is fixed by the [n] numbers
    [X(Yⱼ)]. The proof is Michor's: Hadamard's lemma
    (Differential/Hadamard) on the ball gives [f ∘ ψᵢ = f(p) + Σⱼ (yⱼ - cⱼ)
    gⱼ] there, so on all of [M]

      [β² f = β² f(p) + Σⱼ Yⱼ Gⱼ],  [Gⱼ] the bump times [gⱼ]

    ([chart_expand_identity]); both sides vanish off the ball's image.
    Leibniz's rule, [Yⱼ(p) = 0] and [gⱼ(c) = ∂ⱼ(f ∘ ψᵢ)(c)] give
    [β(p)² X f = β(p) Σⱼ gⱼ(c) X(Yⱼ)], and [β(p) > 0]. Multiplying by [β²]
    takes the place of a bump equal to [1] near [p].

    Original, following Michor, *Topics in Differential Geometry*
    (2008), author's PDF, 1.7–1.8, p. 6.

    Contents:
    1. The extended coordinates
    2. The identity on [M]
    3. The expansion

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSumRing.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Differential Require Import Chart Atlas SmoothOn SmoothBump ClosedBall ChartBump
  ChartExtend Tangent ChartDerivation Hadamard.

Local Open Scope hierarchy_scope.

Section TangentChart.

  (** * 1. The extended coordinates *)

  (** [Yⱼ z = b(φᵢ z) (φᵢ(z)ⱼ - cⱼ)] on [Ucᵢ], [0] off it. *)
  Definition chart_coord `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (c : fvec (R := R) n) (r : R)
    (sB : subset (vec_closed_ball c r) (Vc i)) (j : Fin n) : smooth_function psi Vc
    := (chart_extend Uc phi i c r (fun y => y j - c j);
        chart_extend_smooth Uc phi psi Vc i c r (Vc i) (atlas_open_cod Uc phi psi Vc i)
          (fun _ k => k) sB _
          (issmoothon_plus _ (atlas_open_cod Uc phi psi Vc i) _ _
             (issmoothon_coord _ (atlas_open_cod Uc phi psi Vc i) j)
             (issmoothon_const _ (atlas_open_cod Uc phi psi Vc i) (- c j)))).

  Example chart_coord_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (c : fvec (R := R) n) (r : R)
    (sB : subset (vec_closed_ball c r) (Vc i)) (j : Fin n) (z : M)
    : (chart_coord Uc phi psi Vc i c r sB j).1 z = chart_extend Uc phi i c r (fun y => y j - c j) z
    := idpath.

  Lemma chart_coord_center `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (r : R)
    (sB : subset (vec_closed_ball (phi i p) r) (Vc i)) (j : Fin n)
    : (chart_coord Uc phi psi Vc i (phi i p) r sB j).1 p = 0.
  Proof.
    change (chart_extend Uc phi i (phi i p) r (fun y => y j - phi i p j) p = 0).
    rewrite (chart_extend_on Uc phi i _ r _ p u). cring_paths.
  Qed.

  (** * 2. The identity on [M] *)

  (** From [f ∘ ψᵢ = f(p) + Σⱼ (yⱼ - cⱼ) gⱼ] on [B(c, r)]:
      [β² f = β² f(p) + Σⱼ Yⱼ Gⱼ] at every point of [M]. *)
  Lemma chart_expand_identity `{lem : ExcludedMiddle} `{ua : Univalence}
      {M : Type} {H0 : Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (r rho : R)
    (hrho : rho * rho < r * r) (sV : subset (vec_open_ball (phi i p) r) (Vc i))
    (f : M -> R) (g : Fin n -> fvec (R := R) n -> R)
    (hdec : forall y, vec_open_ball (phi i p) r y
            -> f (psi i y) = f p + sum_fin n (fun j => (y j - phi i p j) * g j y))
    (z : M)
    : chart_bump Uc phi i (phi i p) rho z * (chart_bump Uc phi i (phi i p) rho z * f z)
      = chart_bump Uc phi i (phi i p) rho z * (chart_bump Uc phi i (phi i p) rho z * f p)
        + sum_fin n (fun j => chart_extend Uc phi i (phi i p) rho (fun y => y j - phi i p j) z
                              * chart_extend Uc phi i (phi i p) rho (g j) z).
  Proof.
    set (c := phi i p).
    pose proof (fun y k => closed_ball_sub_open_ball c rho r hrho y k) as sBW.
    pose proof (fun y k => sV y (sBW y k)) as sB.
    destruct (LEM (chart_ball psi i c rho z) _) as [b | nb].
    - pose proof (chart_ball_sub Uc phi psi Vc i c rho sB z b) as uz.
      assert (wz : vec_open_ball c r (phi i z)).
      { strip_truncations. destruct b as [y [k e]]. rewrite <- e.
        rewrite (chart_right (IsChart := atlas_chart i) y (sB y k)). exact (sBW y k). }
      pose proof (hdec _ wz) as d. rewrite (chart_left (IsChart := atlas_chart i) z uz) in d.
      change (phi i p) with c in d.
      assert (es : sum_fin n (fun j => chart_extend Uc phi i c rho (fun y => y j - c j) z
                                       * chart_extend Uc phi i c rho (g j) z)
                   = ball_bump c rho (phi i z) * ball_bump c rho (phi i z)
                     * sum_fin n (fun j => (phi i z j - c j) * g j (phi i z))).
      { rewrite sum_fin_mult_l. apply sum_fin_ext; intro j.
        rewrite !(chart_extend_on Uc phi i c rho _ z uz). cring_paths. }
      rewrite es, d, (chart_bump_on Uc phi i c rho z uz). cring_paths.
    - rewrite (chart_bump_zero Uc phi psi Vc i c rho z nb).
      rewrite (sum_fin_ext n _ (fun j => 0 * chart_extend Uc phi i c rho (g j) z)).
      + rewrite <- sum_fin_mult_l. cring_paths.
      + intro j. rewrite (chart_extend_zero Uc phi psi Vc i c rho _ z nb). reflexivity.
  Qed.

  (** * 3. The expansion *)

  (** [β(p) X f = Σⱼ ∂ⱼ(f ∘ ψᵢ)(φᵢ p) X(Yⱼ)]. *)
  Theorem derivation_chart_expand `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {M : Type} {H0 : Open M} `{H1 : !IsTopology M}
      `{IsHausdorff0 : !IsHausdorff M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
      (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
      (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}
      (i : I) (p : M) (u : Uc i p) (r rho : R) (pr : 0 < r)
    (prho : 0 < rho) (hrho : rho * rho < r * r) (sV : subset (vec_open_ball (phi i p) r) (Vc i))
    (X : tangent_space psi Vc p) (f : smooth_function psi Vc)
    : ball_bump (phi i p) rho (phi i p) * X.1 f
      = sum_fin n (fun j => chart_partial Uc phi psi Vc f i (phi i p)
                              (chart_maps_to (IsChart := atlas_chart i) p u) j
                            * X.1 (chart_coord Uc phi psi Vc i (phi i p) rho
                                     (fun y k => sV y (closed_ball_sub_open_ball _ rho r hrho y k))
                                     j)).
  Proof.
    pose proof (chart_left (IsChart := atlas_chart i) p u) as lp.
    set (vp := chart_maps_to (IsChart := atlas_chart i) p u).
    set (c := phi i p).
    set (sB := fun y k => sV y (closed_ball_sub_open_ball c rho r hrho y k)).
    pose proof (issmoothon_subset (Vc i) (vec_open_ball c r) sV _ (f.2 i)) as hfW.
    pose proof (hadamard (vec_open_ball c r) (isopenvec_open_ball c r) c
                  (isstarshaped_open_ball c r pr) _ hfW) as hd.
    strip_truncations. destruct hd as [g [hg [hdec hc]]].
    (** The smooth functions of the identity. *)
    set (bb := (chart_bump Uc phi i c rho; chart_bump_smooth Uc phi psi Vc i c rho sB)
               : smooth_function psi Vc).
    set (Y := chart_coord Uc phi psi Vc i c rho sB).
    set (G := fun j => (chart_extend Uc phi i c rho (g j);
                        chart_extend_smooth Uc phi psi Vc i c rho _ (isopenvec_open_ball c r) sV
                          (closed_ball_sub_open_ball c rho r hrho) (g j) (hg j))
                       : smooth_function psi Vc).
    set (bf := ((fun z => bb.1 z * f.1 z); issmoothfunction_mult Uc phi psi Vc _ _ bb.2 f.2)
               : smooth_function psi Vc).
    set (L := ((fun z => bb.1 z * bf.1 z); issmoothfunction_mult Uc phi psi Vc _ _ bb.2 bf.2)
              : smooth_function psi Vc).
    set (K := smooth_const Uc phi psi Vc (f.1 p)).
    set (bK := ((fun z => bb.1 z * K.1 z); issmoothfunction_mult Uc phi psi Vc _ _ bb.2 K.2)
               : smooth_function psi Vc).
    set (R1 := ((fun z => bb.1 z * bK.1 z); issmoothfunction_mult Uc phi psi Vc _ _ bb.2 bK.2)
               : smooth_function psi Vc).
    set (YG := fun j => ((fun z => (Y j).1 z * (G j).1 z);
                         issmoothfunction_mult Uc phi psi Vc _ _ (Y j).2 (G j).2)
                        : smooth_function psi Vc).
    set (S := ((fun z => sum_fin n (fun j => (YG j).1 z));
               issmoothfunction_sum_fin Uc phi psi Vc n _ (fun j => (YG j).2))
              : smooth_function psi Vc).
    set (Rt := ((fun z => R1.1 z + S.1 z); issmoothfunction_plus Uc phi psi Vc _ _ R1.2 S.2)
               : smooth_function psi Vc).
    assert (eLR : X.1 L = X.1 Rt).
    { apply (ap X.1). apply path_smooth_function. intro z.
      refine (chart_expand_identity Uc phi psi Vc i p u r rho hrho sV f.1 g _ z).
      intros y hy. refine (hdec y hy @ _). apply (ap (fun v => v + _)).
      exact (ap f.1 lp). }
    (** Leibniz's rule on both sides. *)
    pose proof (snd X.2 bb bf L.2) as eL. change (X.1 L = bb.1 p * X.1 bf + bf.1 p * X.1 bb) in eL.
    pose proof (snd X.2 bb f bf.2) as ebf. change (X.1 bf = bb.1 p * X.1 f + f.1 p * X.1 bb) in ebf.
    pose proof (snd X.2 bb bK R1.2) as eR1. change (X.1 R1 = bb.1 p * X.1 bK + bK.1 p * X.1 bb) in eR1.
    pose proof (snd X.2 bb K bK.2) as ebK. change (X.1 bK = bb.1 p * X.1 K + K.1 p * X.1 bb) in ebK.
    pose proof (derivation_const Uc phi psi Vc p X (f.1 p)) as eK. change (X.1 K = 0) in eK.
    pose proof (derivation_plus Uc phi psi Vc p X R1 S Rt.2) as eRt. change (X.1 Rt = X.1 R1 + X.1 S) in eRt.
    pose proof (derivation_sum Uc phi psi Vc p X n YG S.2) as eS. change (X.1 S = sum_fin n (fun j => X.1 (YG j))) in eS.
    (** The values at [p]. *)
    set (B := ball_bump c rho c).
    assert (bp : bb.1 p = B)
      by exact (chart_bump_on Uc phi i c rho p u).
    assert (eYG : forall j, X.1 (YG j) = B * chart_partial Uc phi psi Vc f i c
                                            vp j
                                         * X.1 (Y j)).
    { intro j. refine (snd X.2 (Y j) (G j) (YG j).2 @ _).
      rewrite (chart_coord_center Uc phi psi Vc i p u rho sB j).
      change ((G j).1 p) with (chart_extend Uc phi i c rho (g j) p).
      rewrite (chart_extend_on Uc phi i c rho _ p u).
      rewrite (chart_partial_eq Uc phi psi Vc f i c _ j (g j c) (hc j)).
      change (phi i p) with c. change (ball_bump c rho c) with B. cring_paths. }
    assert (pB : 0 < B).
    { apply ball_bump_pos.
      assert (e : c - c = 0) by (apply path_forall; intro k; change (c k - c k = 0); cring_paths).
      rewrite e, dot_zero_l. exact (Rmult_lt_0_compat _ _ prho prho). }
    rewrite eL, ebf, eRt, eR1, ebK, eK, eS, (sum_fin_ext n _ _ eYG) in eLR.
    change (bf.1 p) with (bb.1 p * f.1 p) in eLR. change (bK.1 p) with (bb.1 p * f.1 p) in eLR.
    change (K.1 p) with (f.1 p) in eLR. rewrite bp in eLR.
    assert (k : B * (B * X.1 f)
                = B * sum_fin n (fun j => chart_partial Uc phi psi Vc f i c vp j * X.1 (Y j))).
    { transitivity (B * (B * X.1 f + f.1 p * X.1 bb) + B * f.1 p * X.1 bb
                    - (B * (B * 0 + f.1 p * X.1 bb) + B * f.1 p * X.1 bb)); [cring_paths|].
      rewrite eLR, sum_fin_mult_l.
      transitivity (sum_fin n (fun j => B * chart_partial Uc phi psi Vc f i c vp j * X.1 (Y j)));
        [cring_paths|].
      apply sum_fin_ext; intro j. cring_paths. }
    transitivity ((B * (B * X.1 f)) / B).
    - cfield_paths. repeat split; positivity.
    - rewrite k. cfield_paths. repeat split; positivity.
  Qed.

End TangentChart.
