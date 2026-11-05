(** A countable cover of a manifold by bumps, the first step of
    Michor's partition of unity. A smooth function on [M] is
    continuous: the preimage of an open set of [R] is open
    ([issmoothfunction_open]), read through each chart as the preimage
    under [f ∘ ψᵢ] on [Vcᵢ]. A bump in an open set [O] ([IsBumpIn O f])
    is a smooth function, [≥ 0], that is [0] off a closed set inside
    [O]. At each point of an open [O] of a Hausdorff [M], a chart bump
    with its closed ball inside [Vcᵢ ∩ ψᵢ⁻¹(O)] is a bump in [O]
    positive there ([bump_at], Differential/ChartBump). For an open
    cover [W] of [M] with a countable base, there is a sequence of
    bumps, each in some [W j], whose positive sets cover [M]
    ([bump_cover]): the positive sets are open, and
    Topology/Lindelof takes a countable subcover. Example: [0] is a
    bump in any open set.

    Original, following Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), proof of 1.5 (p. 4):
    the functions [f_{α,x}] for [x ∈ U_α], and the countable subcover
    of the interiors of their supports.

    Contents:
    1. Smooth functions are continuous
    2. Bumps in an open set
    3. The countable cover by bumps

    Layer: Differential.
    Dependencies: Chart, Atlas, CkOn, CkOnCompose, ChartBump,
    ClosedBall; Topology Space, Base, FilterLimit, Compact, Interior,
    RealMetric, EuclideanCompact, Lindelof; Analysis OpenVec, OpenSubsets;
    LinearAlgebra DotProduct; Algebra FreeModule; Reals Axioms,
    Derived, Ring, Order, Inequalities; Numbers Linarith; Hierarchy
    FinSets, Operations, Notations, Orders, Subsets, Projective; HoTT
    Basics, Types, Truncations, ExcludedMiddle, Universes.TruncType.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Orders Subsets Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Topology Require Import Space Base FilterLimit Compact Interior RealMetric EuclideanCompact
  Lindelof.
From Quince.Differential Require Import CkOn CkOnCompose Chart Atlas ChartBump ClosedBall.

Local Open Scope hierarchy_scope.

(** A radius whose square is below a given positive bound. *)
Lemma small_radius (e : R) (pe : 0 < e) : {r : R & ((0 < r) * (r * r < e))%type}.
Proof.
  assert (sq : forall r : R, 0 < r -> r ≤ 1 -> r * r ≤ r).
  { intros r p q. pose proof (Rmult_le_compat_l r r 1 (Rlt_le_incl _ _ p) q) as h.
    rewrite Rmult_1_r in h. exact h. }
  destruct (Rle_lt_dec e 1) as [h | h].
  - pose proof (Rdiv_pos e 2 pe Rlt_0_2) as p. pose proof (Rhalf_lt_self e pe) as q.
    refine (e / 2; (p, _)). assert (l : e / 2 ≤ 1) by linarith. pose proof (sq _ p l). linarith.
  - pose proof (Rdiv_pos 1 2 Rlt_0_1 Rlt_0_2) as p. pose proof (Rhalf_lt_self 1 Rlt_0_1) as q.
    refine (1 / 2; (p, _)). assert (l : 1 / 2 ≤ 1) by linarith. pose proof (sq _ p l). linarith.
Qed.

Section BumpCover.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp) `{A : !IsSmoothAtlas Uc phi psi Vc}.

  (** * 1. Smooth functions are continuous *)

  Theorem issmoothfunction_open (f : M -> R) (hf : IsSmoothFunction psi Vc f)
    (O : R -> HProp) (oO : @is_open R open_R O) : is_open (preimage f O).
  Proof.
    apply open_of_neighborhood. intros x hx.
    pose proof (atlas_cover x) as c. strip_truncations. destruct c as [i u].
    pose proof (chart_open_cod (IsChart := atlas_chart i)) as oV.
    pose proof (isopenvec_preimage (Vc i) (fun t : fvec (R := R) 1 => O (t fin_last))
                  (fun y (_ : Fin 1) => f (psi i y)) oV (isopenvec_cylinder fin_last O oO)
                  (fun y vy => isckon_continuous _ oV 0 _ (issmoothon_isckon _ _ (hf i) 1) y vy))
      as oW.
    refine (tr (Uc i ⊓ preimage (phi i) (Vc i ⊓ preimage (fun y (_ : Fin 1) => f (psi i y))
                                           (fun t => O (t fin_last)));
                (chart_open_preimage (IsChart := atlas_chart i) _ oW,
                 (u, (chart_maps_to (IsChart := atlas_chart i) x u, _)), _))).
    - exact (transport (fun w => O (f w)) (chart_left (IsChart := atlas_chart i) x u)^ hx).
    - intros z hz. destruct hz as [uz [_ hz]].
      exact (transport (fun w => O (f w)) (chart_left (IsChart := atlas_chart i) z uz) hz).
  Qed.

  (** * 2. Bumps in an open set *)

  (** Smooth, [≥ 0], and [0] off a closed set inside [O]. *)
  Definition IsBumpIn (O : M -> HProp) (f : M -> R) : Type
    := (IsSmoothFunction psi Vc f * (forall z, 0 ≤ f z)
        * merely {K : M -> HProp & (closed K * subset K O * (forall z, ~ K z -> f z = 0))%type})%type.

  Global Instance ishprop_isbumpin (O : M -> HProp) (f : M -> R) : IsHProp (IsBumpIn O f)
    := _.

  (** [0] is a bump in any open set, vanishing off the empty set. *)
  Example isbumpin_zero (O : M -> HProp) : IsBumpIn O (fun _ => 0).
  Proof.
    refine (issmoothfunction_const Uc phi psi Vc 0, fun _ => Rle_refl 0,
            tr (fun _ => Build_HProp Empty; (_, fun _ e => Empty_rec e, fun _ _ => idpath))).
    exact (transport is_open (path_forall _ _ (fun _ => path_iff_hprop (fun _ => tt) (fun _ e => e)))^
             open_top).
  Qed.

  (** At a point of an open set, a bump in it positive there: a chart
      bump whose closed ball lies in [Vcᵢ ∩ ψᵢ⁻¹(O)]. *)
  Lemma bump_at (O : M -> HProp) (oO : is_open O) (x : M) (hx : O x)
    : merely {f : M -> R & (IsBumpIn O f * (0 < f x))%type}.
  Proof.
    pose proof (atlas_cover x) as c. strip_truncations. destruct c as [i u].
    pose proof (chart_open_image (IsChart := atlas_chart i) O oO (phi i x)
                  (chart_maps_to (IsChart := atlas_chart i) x u,
                   transport O (chart_left (IsChart := atlas_chart i) x u)^ hx)) as e.
    strip_truncations. destruct e as [r0 [pr0 hr0]].
    destruct (small_radius r0 pr0) as [r [pr rr]].
    assert (sB : forall y, vec_closed_ball (phi i x) r y -> (Vc i ⊓ preimage (psi i) O) y).
    { intros y hy. assert (e : phi i x + (y - phi i x) = y).
      { apply path_forall; intro k. change (phi i x k + (y k + - phi i x k) = y k). ring_paths. }
      rewrite <- e. apply hr0. exact (Rle_lt_trans _ _ _ hy rr). }
    refine (tr (chart_bump Uc phi i (phi i x) r; ((_, chart_bump_nonneg Uc phi i _ r, _),
                                                  chart_bump_pos Uc phi i x u r pr))).
    - exact (chart_bump_smooth Uc phi psi Vc i _ r (fun y hy => fst (sB y hy))).
    - refine (tr (chart_ball psi i (phi i x) r; (chart_ball_closed Uc phi psi Vc i _ r
                   (fun y hy => fst (sB y hy)), _, chart_bump_zero Uc phi psi Vc i _ r))).
      intros z hz. strip_truncations. destruct hz as [y [k p]]. destruct p.
      exact (snd (sB y k)).
  Qed.

  (** * 3. The countable cover by bumps *)

  Theorem bump_cover `{HasTrChoice 0 nat} `{!IsSecondCountable M} {J : Type} `{IsHSet J}
    (W : J -> M -> HProp) (oW : forall j, is_open (W j)) (cW : forall x, merely {j : J & W j x})
    : merely {s : nat -> option {j : J & {f : M -> R & IsBumpIn (W j) f}}
        & forall x, merely {k : nat & {b : {j : J & {f : M -> R & IsBumpIn (W j) f}}
                     & ((s k = Some b) * (0 < b.2.1 x))%type}}}.
  Proof.
    pose proof (second_countable (M := M)) as sc. strip_truncations. destruct sc as [B [oB hB]].
    refine (lindelof_seq B hB (fun b z => Build_HProp (0 < b.2.1 z)) _ _).
    - intro b. exact (issmoothfunction_open _ (fst (fst b.2.2)) _ (open_half_line 0)).
    - intro x. pose proof (cW x) as c. strip_truncations. destruct c as [j w].
      pose proof (bump_at (W j) (oW j) x w) as b. strip_truncations. destruct b as [f [bf pf]].
      exact (tr ((j; (f; bf)); pf)).
  Qed.

End BumpCover.
