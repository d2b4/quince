(** The exterior derivative on an atlas with boundary. Chart by chart it is [half_d], Michor's [d]
    on a manifold with boundary: on each chart's image it is the derivative [half_ext_deriv] of the
    reading, from [Differential/HalfFormDeriv]. It is natural under the transitions
    ([half_d_transition]), so a form on the atlas ([ishalfform_half_d]); it is smooth
    ([issmoothhalfform_half_d]), additive ([half_d_plus]), and it vanishes where the form does
    ([ishalfsupportedin_half_d]), so it keeps compact support ([iscompactlysupported_half_d]).

    Original, the case with boundary of [Differential/ManifoldExtDeriv]. Michor, *Topics in
    Differential Geometry* (2008), author's PDF, 10.11 (p. 129), uses [d] on an [(m-1)]-form on a
    manifold with boundary, and that "[dω] again has compact support".

    Contents:
    1. The derivative on an atlas with boundary
    2. Naturality under the transitions

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.Tensor Require Import IteratedPartialsOpen.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec OpenSubsets Derivatives FrechetDerivative.
From Quince.Topology Require Import Space Compact FilterLimit Hausdorff.
From Quince.Differential Require Import CkOn C1On SmoothOn Atlas ExtDeriv FormSums Pullback
  PullbackExtDeriv PullbackPartials HalfSpace HalfJacobian HalfAtlas HalfExtDeriv HalfForm
  SmoothPlateau HalfFormDeriv.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section HalfD.

  Context `{Funext} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation vec := (fvec (R := R) n.+1).
  Local Notation dom := (half_transition_dom Uc psi Vc).
  Local Notation tau := (half_transition_map phi psi).
  Local Notation oV i := (hchart_open_cod (IsHalfChart := hatlas_chart i)).

  (** * 1. The derivative on an atlas with boundary *)

  (** Michor's [d], chart by chart. *)
  Definition half_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      {k : nat} (w : half_form (I := I) (n := n) k) (hs : IsSmoothHalfForm Vc w)
    : half_form (I := I) (n := n) k.+1
    := fun i => half_ext_deriv (Vc i) (oV i) (w i) (hs i).

  Example half_d_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      {k : nat} (w : half_form (I := I) (n := n) k) (hs : IsSmoothHalfForm Vc w) (i : I)
    : half_d w hs i = half_ext_deriv (Vc i) (oV i) (w i) (hs i)
    := idpath.

  Theorem issmoothhalfform_half_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hs : IsSmoothHalfForm Vc w) : IsSmoothHalfForm Vc (half_d w hs).
  Proof. exact (fun i => issmoothhalfreading_half_ext_deriv (Vc i) (w i) (oV i) (hs i)). Qed.

  (** [d (a + b) = d a + d b], on each chart's image. *)
  Theorem half_d_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      {k : nat} (a b c : half_form (I := I) (n := n) k) (ha : IsSmoothHalfForm Vc a)
    (hb : IsSmoothHalfForm Vc b) (hc : IsSmoothHalfForm Vc c)
    (e : forall i y v, Vc i y -> c i y v = a i y v + b i y v) (i : I) (y : vec) (vy : Vc i y)
    (v : Fin k.+1 -> vec)
    : half_d c hc i y v = half_d a ha i y v + half_d b hb i y v.
  Proof.
    exact (half_ext_deriv_plus (Vc i) (oV i) (a i) (b i) (c i) (ha i) (hb i) (hc i) (e i) y vy v).
  Qed.

  (** [d w] vanishes off a closed set off which [w] does. *)
  Theorem ishalfsupportedin_half_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hs : IsSmoothHalfForm Vc w) (K : M -> HProp) (cK : closed K)
    (hK : IsHalfSupportedIn psi Vc w K) : IsHalfSupportedIn psi Vc (half_d w hs) K.
  Proof.
    intros i y vy nk v.
    pose proof (snd (hchart_open_image (IsHalfChart := hatlas_chart i)
                       (fun x => Build_HProp (~ K x)) cK) y (vy, nk)) as h.
    strip_truncations. destruct h as [r [pr hr]].
    refine (half_ext_deriv_vanish (Vc i) (w i) (oV i) (hs i) y vy r pr _ v).
    intros h u hh ah.
    exact (hK i _ ah (snd (hr h hh (fst (oV i) _ ah))) u).
  Qed.

  (** * 2. Naturality under the transitions *)

  Section Transition.

    Context {k : nat} (w : half_form (I := I) (n := n) k) (hw : IsHalfForm Uc phi psi Vc w) (i j : I).

    (** The derivative of [G], read from its family of partials, where [G] is smooth. *)
    Local Lemma half_jacobian_of_family `{lem : ExcludedMiddle} `{ua : Univalence}
        (U : vec -> HProp) (oU : IsOpenVec U) (G : vec -> vec)
      (sG : IsSmoothMapOn U G) (P : Fin n.+1 -> list (Fin n.+1) -> vec -> R)
      (hP : forall l, prod (IsIteratedPartialsOn U 2 (fun z => G z l) (P l))
                           (PartialsContinuousOn U 2 (P l)))
      (z : vec) (uz : U z)
      : merely (HasDerivativeAt G z (matrix_apply (fun l c => P l [c] z))).
    Proof.
      refine (Trunc_functor (-1) _
                (deriv_of_isckmapon U oU 0 G (fun l => issmoothon_isckon U _ (sG l) 1))).
      intros [D [hD _]].
      assert (e : (fun l c => P l [c] z) = D z).
      { apply path_forall; intro l; apply path_forall; intro c.
        exact (uniqueness_limite _ _ _ _
                 (rpartial_eq_on U oU (P l nil) _ z uz c _ (fst (fst (hP l)))
                    (snd (fst (hP l)) nil _ z uz c))
                 (rpartial_of_deriv G (D z) z (hD z uz) l c)). }
      rewrite e. exact (hD z uz).
    Qed.

    (** [ω_α = u_αβ^* ω_β] gives [d ω_α = u_αβ^* d ω_β]: near [y], the reading in [i] is the
        pullback along an extension [G] of the transition of an extension of the reading in [j]. *)
    Theorem half_d_transition `{lem : ExcludedMiddle} `{ua : Univalence}
        `{A : !IsHalfAtlas Uc phi psi Vc} (hs : IsSmoothHalfForm Vc w)
        (y : vec) (hy : dom i j y) (J : matrix (R := R) n.+1 n.+1)
      (hJ : HasHalfJacobian (dom i j) (tau i j) y J) (v : Fin k.+1 -> vec)
      : half_d w hs i y v = half_d w hs j (tau i j y) (fun a => matrix_apply J (v a)).
    Proof.
      assert (oDm : IsOpenHalf (dom i j)) by exact (half_transition_dom_open Uc phi psi Vc i j).
      pose proof (half_transition_smooth Uc phi psi Vc i j y hy) as c0.
      assert (vj : Vc j (tau i j y)) by exact (fst (half_transition_maps Uc phi psi Vc i j y hy)).
      pose proof (hs j _ vj) as c1.
      pose proof (snd oDm y hy) as c2.
      strip_truncations.
      destruct c0 as [W0 [G [[oW0 w0] [sG eG]]]], c1 as [W1 [F1 h1]], c2 as [r [pr hr]].
      pose proof (ishalfextension_smooth_at h1) as E1.
      set (P1 := smooth_at_partials h1) in E1.
      destruct E1 as [[oW1 w1] [[fF1 hP1] eF1]].
      assert (Gy : G y = tau i j y) by exact (eG y w0 hy).
      set (U := (W0 ⊓ preimage G W1) ⊓ near_set y r).
      assert (oU : IsOpenVec U).
      { refine (isopenvec_meet _ _ _ (near_open y r)).
        exact (isopenvec_preimage W0 W1 G oW0 oW1 (issmoothmapon_continuous W0 oW0 G sG)). }
      assert (uy : U y).
      { refine ((w0, _), _).
        - change (W1 (G y)). rewrite Gy. exact w1.
        - change (dot (y - y) (y - y) < r).
          assert (e : y - y = 0).
          { apply path_forall; intro q. change (y q + - y q = 0). cring_paths. }
          rewrite e, dot_zero_l. exact pr. }
      assert (sU : IsSmoothMapOn U G).
      { intro l. exact (issmoothon_subset W0 U (fun z uz => fst (fst uz)) _ (sG l)). }
      set (Pt := fun l => smooth_family U oU (fun z => G z l) (issmoothon_isckon U _ (sU l))).
      assert (hPt : forall l, prod (IsIteratedPartialsOn U 2 (fun z => G z l) (Pt l))
                                   (PartialsContinuousOn U 2 (Pt l))).
      { intro l. exact (smooth_family_spec U oU _ (issmoothon_isckon U _ (sU l)) 2). }
      set (Jac := fun z : vec => (fun l c => Pt l [c] z) : matrix (R := R) n.+1 n.+1).
      assert (into : MapsInto U W1 G) by exact (fun z uz => snd (fst uz)).
      pose proof (isformpartialson_pullback U oU W1 oW1 G into Pt F1 P1 fF1 hPt hP1) as hPb.
      set (Pb := pullback_partials G Pt F1 P1) in hPb.
      assert (hE : IsHalfExtension (Vc i) (w i) y U (pullback G Jac F1) Pb).
      { refine ((oU, uy), ((isformon_pullback U W1 G Jac into F1 fF1, hPb), _)).
        intros z u uz vz.
        assert (dz : dom i j z).
        { assert (e : y + (z - y) = z).
          { apply path_forall; intro q. change (y q + (z q + - y q) = z q). cring_paths. }
          exact (transport (fun x => dom i j x) e
                   (hr (z - y) (snd uz)
                      (transport (fun x => halfspace n x) e^ (fst (oV i) z vz)))). }
        assert (Gz : G z = tau i j z) by exact (eG z (fst (fst uz)) dz).
        assert (vjz : Vc j (tau i j z)) by exact (fst (half_transition_maps Uc phi psi Vc i j z dz)).
        assert (hJz : HasHalfJacobian (dom i j) (tau i j) z (Jac z)).
        { pose proof (oW0 z (fst (fst uz))) as c.
          pose proof (half_jacobian_of_family U oU G sU Pt hPt z uz) as dG.
          strip_truncations. destruct c as [s [ps hs']].
          exact (tr (G; (s; (ps, (fun q hq aq => eG _ (hs' q hq) aq, dG))))). }
        unfold pullback. rewrite (snd hw i j z dz (Jac z) hJz u).
        refine (eF1 _ _ (snd (fst uz)) _ @ _).
        - rewrite Gz. exact vjz.
        - rewrite Gz. reflexivity. }
      assert (eJ : Jac y = J).
      { refine (hashalfjacobian_unique (dom i j) oDm (tau i j) y hy _ _ _ (tr hJ)).
        pose proof (oW0 y w0) as c.
        pose proof (half_jacobian_of_family U oU G sU Pt hPt y uy) as dG.
        strip_truncations. destruct c as [s [ps hs']].
        exact (tr (G; (s; (ps, (fun q hq aq => eG _ (hs' q hq) aq, dG))))). }
      unfold half_d.
      rewrite (half_ext_deriv_value (Vc i) (w i) (oV i) (hs i) y (fst hy) U _ Pb hE).
      rewrite (pullback_ext_deriv_on U oU W1 oW1 G into Pt F1 P1 fF1 hPt hP1 Pb hPb y uy).
      rewrite (half_ext_deriv_value (Vc j) (w j) (oV j) (hs j) _ vj W1 F1 _
                 (ishalfextension_smooth_at h1)).
      unfold pullback. rewrite Gy.
      change (ext_deriv (fun l => P1 [l]) (tau i j y) (fun a => matrix_apply (Jac y) (v a))
              = ext_deriv (fun l => P1 [l]) (tau i j y) (fun a => matrix_apply J (v a))).
      rewrite eJ. reflexivity.
    Qed.

  End Transition.

  Theorem ishalfform_half_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (hs : IsSmoothHalfForm Vc w)
    : IsHalfForm Uc phi psi Vc (half_d w hs).
  Proof.
    refine (fun i => isformon_half_ext_deriv (Vc i) (w i) (oV i) (hs i), _).
    intros i j y hy J hJ v. exact (half_d_transition w hw i j hs y hy J hJ v).
  Qed.

End HalfD.

Section HalfDCompact.

  Context `{PropResizing} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  (** Michor's "[dω] again has compact support". *)
  Theorem iscompactlysupported_half_d `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (w : half_form (I := I) (n := n) k)
    (hs : IsSmoothHalfForm Vc w) (hc : IsCompactlySupportedHalf psi Vc w)
    : IsCompactlySupportedHalf psi Vc (half_d Uc phi psi Vc w hs).
  Proof.
    refine (Trunc_functor (-1) _ hc). intros [K [cK hK]].
    exact (K; (cK, ishalfsupportedin_half_d Uc phi psi Vc w hs K
                     (compact_closed_hausdorff K cK) hK)).
  Qed.

End HalfDCompact.
