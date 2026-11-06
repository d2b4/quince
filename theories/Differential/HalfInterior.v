(** The interior of a half-open set, where the integral of a form on an atlas with boundary is
    taken. For [A] open in the half-space, [half_interior A] is its part with [x₀ < 0], open in
    [Rⁿ⁺¹] ([isopenvec_half_interior]). A smooth function on [A] is smooth there
    ([issmoothon_half_interior]) and bounded near each point of [A]
    ([issmoothhalffun_local_bound]), so on a compact part of [A] it is bounded
    ([compact_bound_local]), and cut off by the interior's indicator it is integrable when it
    vanishes off that part ([integrable_half_compact]): the boundary, where the indicator jumps, is
    not crossed by any continuity argument. Between interiors a transition is a [C¹]
    diffeomorphism ([half_transition_diffeo]), its Jacobian the half Jacobian of the transition
    ([hashalfjacobian_of_deriv]), since the boundary goes to the boundary.

    Original, over [Differential/HalfSpace], [HalfHull] and [HalfBoundary], following Michor,
    *Topics in Differential Geometry* (2008), author's PDF, 10.8 (p. 128).

    Contents:
    1. The interior
    2. Bounds on a compact set
    3. Integrability
    4. Transitions

    Layer: Differential.
    Dependencies: CkOn, CkOnCompose, SmoothOn, SmoothLocal, C1On, C1Diffeo, Chart, Atlas, ClosedBall, DetMeasurable,
    HalfSpace, HalfJacobian, HalfAtlas, HalfBoundary, HalfHull, SmoothPlateau, CompactIntegrable,
    ChartIntegral; Measure SigmaAlgebra, MeasurableMap, Borel, MeasurableReal, IndicatorReal, Integrable,
    BoxContinuous, VecSigma, LebesgueVec; Topology Space, Compact, CompactBox, EuclideanCompact, SupContinuous; Analysis FrechetDerivative,
    ContinuityVec, OpenVec, OpenSubsets; LinearAlgebra DotProduct; Algebra FreeModule, Matrix,
    MatrixRing; Reals Axioms, Derived, Ring, Order, Inequalities, Abs, MinMax; Numbers Linarith;
    Hierarchy FinSets, Operations, Notations, Subsets, Projective, List; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets Projective List.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import FrechetDerivative ContinuityVec OpenVec OpenSubsets.
From Quince.Topology Require Import Space Compact CompactBox EuclideanCompact SupContinuous.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal IndicatorReal Integrable
  BoxContinuous VecSigma LebesgueVec.
From Quince.Differential Require Import CkOn CkOnCompose SmoothOn SmoothLocal C1On C1Diffeo Chart
  Atlas ClosedBall DetMeasurable HalfSpace HalfJacobian HalfAtlas HalfBoundary HalfHull SmoothPlateau
  CompactIntegrable ChartIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Section HalfInterior.

  Context `{ExcludedMiddle} `{Funext} {n : nat}.

  Local Notation vec := (fvec (R := R) n.+1).

  (** * 1. The interior *)

  Definition half_interior (A : vec -> HProp) : vec -> HProp
    := A ⊓ fun x => Build_HProp (x fin_zero < 0).

  Example half_interior_at (A : vec -> HProp) (x : vec)
    : half_interior A x = (A ⊓ fun x => Build_HProp (x fin_zero < 0)) x
    := idpath.

  Lemma isopenvec_half_interior (A : vec -> HProp) (oA : IsOpenHalf A)
    : IsOpenVec (half_interior A).
  Proof.
    intros y [ay hy].
    pose proof (isopenhalf_interior A oA y ay hy) as h1.
    pose proof (isopenvec_cylinder fin_zero _ (open_half_line_lt 0) y hy) as h2.
    strip_truncations. destruct h1 as [r [pr hr]], h2 as [s [ps hs]].
    refine (tr (Rmin r s; (Rmin_pos _ _ pr ps, fun k hk => _))).
    exact (hr k (Rlt_le_trans _ _ _ hk (Rmin_l r s)), hs k (Rlt_le_trans _ _ _ hk (Rmin_r r s))).
  Qed.

  Theorem issmoothon_half_interior (A : vec -> HProp) (oA : IsOpenHalf A) (g : vec -> R)
    (hg : IsSmoothHalfFun A g) : IsSmoothOn (half_interior A) g.
  Proof.
    apply issmoothon_local. intros y [ay hy].
    pose proof (hg y ay) as h. strip_truncations. destruct h as [W [G [[oW wy] [sG eG]]]].
    pose proof (isopenvec_meet W (half_interior A) oW (isopenvec_half_interior A oA)) as oV.
    refine (tr (W ⊓ half_interior A; (oV, (wy, (ay, hy)), fun z hz => snd hz, _))).
    exact (issmoothon_ext _ _ _ (fun z hz => eG z (fst hz) (fst (snd hz)))
             (issmoothon_subset W _ (fun z hz => fst hz) G sG)).
  Qed.

  Lemma isckmapon_half_interior {m : nat} (A : vec -> HProp) (oA : IsOpenHalf A)
    (T : vec -> fvec (R := R) m) (hT : IsSmoothHalf A T) (K : nat)
    : IsCkMapOn (half_interior A) K T.
  Proof.
    intro a. refine (issmoothon_isckon _ _ (issmoothon_half_interior A oA (fun y => T y a) _) K).
    intros y ay. refine (Trunc_functor (-1) _ (hT y ay)). intros [W [F [[oW wy] [sF eF]]]].
    exact (W; (fun z => F z a; ((oW, wy), (sF a, fun z wz az => ap10 (eF z wz az) a)))).
  Qed.

  (** * 2. Bounds on a compact set *)

  Theorem issmoothhalffun_local_bound (A : vec -> HProp) (g : vec -> R) (hg : IsSmoothHalfFun A g)
    (y : vec) (ay : A y)
    : merely {O : vec -> HProp & {c : R
        & prod (prod (IsOpenVec O) (O y)) (forall z, O z -> A z -> Rabs (g z) ≤ c)}}.
  Proof.
    pose proof (hg y ay) as h. strip_truncations. destruct h as [W [G [[oW wy] [sG eG]]]].
    pose proof (isckon_continuous W oW 0 G (issmoothon_isckon _ _ sG 1) y wy (1 * 1)
                  (Rmult_lt_0_compat _ _ Rlt_0_1 Rlt_0_1)) as c.
    strip_truncations. destruct c as [d [pd hd]].
    pose proof (isopenvec_meet W (near_set y d) oW (near_open y d)) as oO.
    refine (tr (W ⊓ near_set y d; (Rabs (G y) + 1; ((oO, (wy, _)), fun z hz az => _)))).
    - change (dot (y - y) (y - y) < d).
      assert (e : y - y = 0).
      { apply path_forall; intro k. change (y k + - y k = 0). ring_paths. }
      rewrite e, dot_zero_l. exact pd.
    - destruct hz as [wz nz]. rewrite <- (eG z wz az).
      assert (s : y + (z - y) = z).
      { apply path_forall; intro k. change (y k + (z k + - y k) = z k). ring_paths. }
      pose proof (hd (z - y) nz) as q. rewrite s in q.
      change (dot (fun _ : Fin 1 => G z - G y) (fun _ => G z - G y) < 1 * 1) in q.
      rewrite dot_fin1 in q.
      pose proof (Rabs_def2 _ _ (abs_lt_of_sq_lt _ _ (Rlt_le_incl _ _ Rlt_0_1) q)) as [a1 a2].
      pose proof (Rle_abs (G y)) as b1. pose proof (Rle_abs (- G y)) as b2.
      rewrite Rabs_Ropp in b2.
      destruct (Rle_lt_dec 0 (G z)) as [l | l].
      + rewrite (Rabs_pos_eq _ l). linarith.
      + rewrite (Rabs_left _ l). linarith.
  Qed.

  Theorem compact_bound_local (K : vec -> HProp) (cK : @IsCompact _ (open_fvec n.+1) K)
    (g : vec -> R)
    (h : forall y, K y -> merely {O : vec -> HProp & {c : R
           & prod (prod (IsOpenVec O) (O y)) (forall z, O z -> K z -> Rabs (g z) ≤ c)}})
    : merely {c : R & forall z, K z -> Rabs (g z) ≤ c}.
  Proof.
    pose (V := fun (c : R) (x : vec) => Build_HProp (merely {y : vec & {d : R
                 & prod (dot (x - y) (x - y) < d)
                     (forall z, dot (z - y) (z - y) < d -> K z -> Rabs (g z) ≤ c)}})).
    assert (oV : forall c, IsOpenVec (V c)).
    { intros c x hx. pose proof hx as q. strip_truncations. destruct q as [y [d [hd b]]].
      pose proof (near_open y d x hd) as hn. strip_truncations. destruct hn as [s [ps hs]].
      exact (tr (s; (ps, fun k hk => tr (y; (d; (hs k hk, b)))))). }
    assert (cov : covers V K).
    { intros y ky. refine (Trunc_rec _ (h y ky)). intros [O [c [[oO oy] b]]].
      pose proof (oO y oy) as q. strip_truncations. destruct q as [r [pr hr]].
      refine (tr (c; tr (y; (r; (_, fun z hz kz => _))))).
      - assert (e : y - y = 0).
        { apply path_forall; intro k. change (y k + - y k = 0). ring_paths. }
        rewrite e, dot_zero_l. exact pr.
      - assert (s : y + (z - y) = z).
        { apply path_forall; intro k. change (y k + (z k + - y k) = z k). ring_paths. }
        pose proof (hr (z - y) hz) as q. rewrite s in q. exact (b z q kz). }
    pose proof (cK R V oV cov) as f.
    strip_truncations. destruct f as [l hl].
    assert (m : forall l : list R, {c : R & forall j, InList j l -> j ≤ c}).
    { intro l'. induction l' as [| j m [c hc]].
      - exact (0; fun _ e => Empty_rec e).
      - refine (Rabs j + Rabs c; fun a ia => _).
        pose proof (Rle_abs j) as p1. pose proof (Rabs_pos j) as p2.
        pose proof (Rle_abs c) as p3. pose proof (Rabs_pos c) as p4.
        destruct ia as [p | ia].
        + destruct p. linarith.
        + pose proof (hc a ia). linarith. }
    destruct (m l) as [c hc].
    refine (tr (c; fun z kz => _)).
    pose proof (hl z kz) as q. strip_truncations. destruct q as [j [ij hv]].
    strip_truncations. destruct hv as [y [d [hd b]]].
    exact (Rle_trans _ _ _ (b z hd kz) (hc j ij)).
  Qed.

End HalfInterior.

(** * 3. Integrability *)

Section Integrable.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat}.

  Local Notation vec := (fvec (R := R) n.+1).

  Lemma measurable_rind_half (A : vec -> HProp) (oA : IsOpenHalf A) (g : vec -> R)
    (hg : IsSmoothHalfFun A g) : IsMeasurableMap (fun x => rind (half_interior A) x * g x).
  Proof.
    pose proof (isopenvec_half_interior A oA) as oI.
    exact (measurable_rind_continuous_on _ oI g
             (isckon_continuous _ oI 0 g
                (issmoothon_isckon _ _ (issmoothon_half_interior A oA g hg) 1))).
  Qed.

  Theorem integrable_half_compact (A : vec -> HProp) (oA : IsOpenHalf A) (g : vec -> R)
    (hg : IsSmoothHalfFun A g) (K : vec -> HProp) (cK : @IsCompact _ (open_fvec n.+1) K)
    (sK : subset K A) (hz : forall x, A x -> ~ K x -> g x = 0)
    : IsIntegrable (lebesgue_vec n.+1) (fun x => rind (half_interior A) x * g x).
  Proof.
    pose proof (measurable_rind_half A oA g hg) as mf.
    pose proof (compact_in_box K cK) as b.
    pose proof (compact_bound_local K cK g (fun y ky =>
      Trunc_functor (-1) (fun c => (c.1; (c.2.1; (fst c.2.2, fun z oz kz => snd c.2.2 z oz (sK z kz)))))
        (issmoothhalffun_local_bound A g hg y (sK y ky)))) as c.
    strip_truncations. destruct b as [r [pr hr]], c as [c hc].
    pose proof (iscontinuous_of_continuous_at_vec (fun _ : vec => c)
                  (fun x => continuous_at_vec_const (fun _ => c) x)) as cF.
    pose proof (integrable_box_continuous n.+1 (fun _ => c) (fun _ => - r) (fun _ => r)
                  (fun _ => ltac:(linarith))) as i.
    refine (integrable_dominated (lebesgue_vec n.+1) _ _ _ (IsIntegrable0 := i)). intro x.
    destruct (LEM (half_interior A x) _) as [ix | nx].
    - destruct (LEM (K x) _) as [kx | nk].
      + rewrite (rind_in _ x ix), (rind_in _ x (hr x kx)).
        assert (e : 1 * g x = g x) by ring_paths. rewrite e.
        assert (e' : 1 * c = c) by ring_paths. rewrite e'.
        exact (Rle_trans _ _ _ (hc x kx) (Rle_abs c)).
      + rewrite (hz x (fst ix) nk).
        assert (e : rind (half_interior A) x * 0 = 0) by ring_paths. rewrite e, Rabs_R0.
        exact (Rabs_pos _).
    - rewrite (rind_out _ x nx).
      assert (e : 0 * g x = 0) by ring_paths. rewrite e, Rabs_R0. exact (Rabs_pos _).
  Qed.

End Integrable.

(** * 4. Transitions *)

Section Transitions.

  Context `{ExcludedMiddle} `{Univalence} {M : Type} `{Open M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
    (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp)
    `{A : !IsHalfAtlas Uc phi psi Vc}.

  Local Notation dom := (half_transition_dom Uc psi Vc).
  Local Notation tau := (half_transition_map phi psi).

  (** The boundary goes to the boundary, so the interior to the interior. *)
  Lemma half_transition_interior (i j : I) (y : fvec (R := R) n.+1)
    (hy : half_interior (dom i j) y) : half_interior (dom j i) (tau i j y).
  Proof.
    pose proof (half_transition_maps Uc phi psi Vc i j y (fst hy)) as d.
    refine (d, _).
    pose proof (fst (half_transition_dom_open Uc phi psi Vc j i) _ d) as l.
    change (tau i j y fin_zero ≤ 0) in l. change (tau i j y fin_zero < 0).
    destruct (Rle_lt_dec 0 (tau i j y fin_zero)) as [g | g]; [|exact g].
    pose proof (fst (half_transition_boundary_iff Uc phi psi Vc i j y (fst hy))
                  (Rle_antisym _ _ l g)) as z.
    pose proof (snd hy) as h0. change (y fin_zero < 0) in h0. rewrite z in h0.
    destruct (Rlt_irrefl _ h0).
  Qed.

  Theorem half_transition_diffeo (i j : I)
    : merely {Dg : fvec (R := R) n.+1 -> matrix (R := R) n.+1 n.+1
        & {Dh : fvec (R := R) n.+1 -> matrix (R := R) n.+1 n.+1
           & IsC1DiffeoOn (half_interior (dom i j)) (half_interior (dom j i))
               (tau i j) (tau j i) Dg Dh}}.
  Proof.
    pose proof (half_transition_dom_open Uc phi psi Vc i j) as o1.
    pose proof (half_transition_dom_open Uc phi psi Vc j i) as o2.
    exact (isc1diffeoon_of_isckmapon _ _ (isopenvec_half_interior _ o1) (isopenvec_half_interior _ o2)
             _ _ (half_transition_interior i j) (half_transition_interior j i)
             (fun x hx => half_transition_inverse Uc phi psi Vc i j x (fst hx))
             (fun x hx => half_transition_inverse Uc phi psi Vc j i x (fst hx))
             (isckmapon_half_interior _ o1 _ (half_transition_smooth Uc phi psi Vc i j) 1)
             (isckmapon_half_interior _ o2 _ (half_transition_smooth Uc phi psi Vc j i) 1)).
  Qed.

  (** A derivative is a half Jacobian: the map extends itself. *)
  Lemma hashalfjacobian_of_deriv {m : nat} (B : fvec (R := R) n.+1 -> HProp)
    (f : fvec (R := R) n.+1 -> fvec (R := R) m) (y : fvec (R := R) n.+1)
    (J : matrix (R := R) m n.+1) (d : HasDerivativeAt f y (matrix_apply J))
    : HasHalfJacobian B f y J.
  Proof. exact (tr (f; (1; (Rlt_0_1, (fun _ _ _ => idpath, d))))). Qed.

End Transitions.
