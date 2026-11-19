(** A smooth plateau on a manifold with boundary. For a closed half-ball [half_ball c r] inside
    [Vcᵢ], its image under [ψᵢ] is compact ([half_image_compact]) and so closed in a Hausdorff [M]
    ([half_ball_image_closed]), and it lies in [Uᵢ]. The plateau of [Differential/SmoothPlateau],
    read through [φᵢ] and extended by [0] ([half_plateau]), is smooth on the atlas
    ([half_plateau_smooth]), between [0] and [1], [0] off the image ([half_plateau_zero]) and [1]
    where [|φᵢ z - c|² ≤ a] ([half_plateau_one]). A bump in an open set ([IsHalfBumpIn]) is a smooth
    function, [≥ 0], that is [0] off a closed set inside it.

    Original, the half-space case of [Differential/ChartBump] and [BumpCover], with a plateau in
    place of the bump, following Michor, *Topics in Differential Geometry* (2008), author's PDF,
    proof of 1.5 (p. 4), and 10.8 (p. 128).

    Contents:
    1. The image of a compact set
    2. The plateau
    3. Smoothness
    4. Bumps

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Universes.TruncType.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Topology Require Import Space FilterLimit Compact Hausdorff.
From Quince.Differential Require Import Chart SmoothPlateau ClosedBall HalfSpace HalfAtlas HalfHull
  HalfForm.

Local Open Scope hierarchy_scope.

(** The half-space is closed, so a closed half-ball is compact. *)
Section HalfBallCompact.

  Context {n : nat}.

  Lemma halfspace_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      : @closed _ _ (open_fvec n.+1) (halfspace n).
  Proof.
    intros x nx.
    assert (px : 0 < x fin_zero).
    { destruct (Rle_lt_dec (x fin_zero) 0) as [h | h]; [destruct (nx h) | exact h]. }
    assert (p2 : 0 < x fin_zero * x fin_zero) by exact (Rmult_lt_0_compat _ _ px px).
    refine (tr (x fin_zero * x fin_zero; (p2, fun k hk hs => _))).
    pose proof (coord_sq_le_dot k fin_zero) as c.
    assert (hs' : (x + k) fin_zero ≤ 0) by exact hs.
    change (x fin_zero + k fin_zero ≤ 0) in hs'.
    assert (l : x fin_zero ≤ - k fin_zero) by linarith.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ px) l) as q1.
    assert (l0 : 0 ≤ - k fin_zero) by linarith.
    pose proof (Rmult_le_compat_r _ _ _ l0 l) as q2.
    assert (e : (- k fin_zero) * (- k fin_zero) = k fin_zero * k fin_zero) by cring_paths.
    rewrite e in q2.
    pose proof (Rle_lt_trans _ _ _ c hk) as q3.
    apply (Rlt_irrefl (x fin_zero * x fin_zero)).
    refine (Rle_lt_trans _ _ _ (Rle_trans _ _ _ q1 q2) q3).
  Qed.

  Lemma half_ball_compact `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : fvec (R := R) n.+1) (r : R)
    : @IsCompact _ (open_fvec n.+1) (half_ball c r).
  Proof.
    exact (@compact_meet_closed _ _ _ (open_fvec n.+1) _ _ (vec_closed_ball_compact c r)
             halfspace_closed).
  Qed.

End HalfBallCompact.

Section HalfBump.

  Context `{PropResizing} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation vec := (fvec (R := R) n.+1).

  (** * 1. The image of a compact set *)

  Theorem half_image_compact `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (i : I) (K : vec -> HProp) (cK : @IsCompact _ (open_fvec n.+1) K)
    (sK : subset K (Vc i))
    : IsCompact (subset_image (psi i) K).
  Proof.
    intros J V oV cov.
    pose (P := fun j => Vc i ⊓ preimage (psi i) (V j)).
    assert (oP : forall j, IsOpenHalf (P j))
      by exact (fun j => hchart_open_image (IsHalfChart := hatlas_chart i) _ (oV j)).
    pose proof (cK J (fun j => half_hull (P j)) (fun j => isopenvec_half_hull (P j))
                  (fun y k => Trunc_functor (-1)
                     (fun jv => (jv.1; half_hull_self (P jv.1) (oP jv.1) y (sK y k, jv.2)))
                     (cov (psi i y) (tr (y; (k, idpath)))))) as a.
    strip_truncations. destruct a as [l a]. refine (tr (l; _)).
    intros z hz. strip_truncations. destruct hz as [y [k p]]. destruct p.
    refine (Trunc_functor (-1) (fun jv => (jv.1; (fst jv.2, _))) (a y k)).
    exact (snd (half_hull_half (P jv.1) y (snd jv.2)
                  (fst (hchart_open_cod (IsHalfChart := hatlas_chart i)) y (sK y k)))).
  Qed.

  (** [ψᵢ] of a closed half-ball. *)
  Definition half_ball_image `{ua : Univalence} (i : I) (c : vec) (r : R) : M -> HProp
    := subset_image (psi i) (half_ball c r).

  Example half_ball_image_at `{ua : Univalence} (i : I) (c : vec) (r : R) (z : M)
    : half_ball_image i c r z
      = Build_HProp (merely {y : vec & (half_ball c r y * (psi i y = z))%type})
    := idpath.

  Lemma half_ball_image_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (i : I) (c : vec) (r : R) (sB : subset (half_ball c r) (Vc i))
    : closed (half_ball_image i c r).
  Proof.
    exact (compact_closed_hausdorff _ (half_image_compact i _ (half_ball_compact c r) sB)).
  Qed.

  Lemma half_ball_image_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (i : I) (c : vec) (r : R) (sB : subset (half_ball c r) (Vc i))
    : subset (half_ball_image i c r) (Uc i).
  Proof.
    intros z hz. strip_truncations. destruct hz as [y [k p]]. destruct p.
    exact (hchart_maps_from (IsHalfChart := hatlas_chart i) y (sB y k)).
  Qed.

  (** * 2. The plateau *)

  (** [1] where [|φᵢ z - c|² ≤ a], [0] off the image of the half-ball of squared radius [r²]. *)
  Definition half_plateau `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : I) (c : vec) (a r : R) (z : M) : R
    := match LEM (Uc i z) _ with
       | inl _ => ball_plateau c a (r * r) (phi i z)
       | inr _ => 0
       end.

  Example half_plateau_off `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : I) (c : vec) (a r : R) (z : M) (nu : ~ Uc i z)
    : half_plateau i c a r z = 0.
  Proof.
    unfold half_plateau. destruct (LEM (Uc i z) _) as [u | _]; [destruct (nu u) | reflexivity].
  Qed.

  Lemma half_plateau_on `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : I) (c : vec) (a r : R) (z : M) (u : Uc i z)
    : half_plateau i c a r z = ball_plateau c a (r * r) (phi i z).
  Proof.
    unfold half_plateau. destruct (LEM (Uc i z) _) as [_ | nu]; [reflexivity | destruct (nu u)].
  Qed.

  Lemma half_plateau_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : I) (c : vec) (a r : R) (har : a < r * r) (z : M)
    : 0 ≤ half_plateau i c a r z.
  Proof.
    unfold half_plateau. destruct (LEM (Uc i z) _);
      [exact (ball_plateau_nonneg _ _ _ har _) | exact (Rle_refl 0)].
  Qed.

  Lemma half_plateau_le_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : I) (c : vec) (a r : R) (har : a < r * r) (z : M)
    : half_plateau i c a r z ≤ 1.
  Proof.
    unfold half_plateau. destruct (LEM (Uc i z) _);
      [exact (ball_plateau_le_one _ _ _ har _) | exact (Rlt_le_incl _ _ Rlt_0_1)].
  Qed.

  Lemma half_plateau_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : I) (c : vec) (a r : R) (har : a < r * r) (z : M) (u : Uc i z)
    (hz : dot (phi i z - c) (phi i z - c) ≤ a)
    : half_plateau i c a r z = 1.
  Proof.
    rewrite (half_plateau_on i c a r z u). exact (ball_plateau_one c a _ har _ hz).
  Qed.

  Lemma half_plateau_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (i : I) (c : vec) (a r : R) (z : M) (hz : ~ half_ball_image i c r z)
    : half_plateau i c a r z = 0.
  Proof.
    unfold half_plateau. destruct (LEM (Uc i z) _) as [u | _]; [|reflexivity].
    apply ball_plateau_zero.
    destruct (Rle_lt_dec (dot (phi i z - c) (phi i z - c)) (r * r)) as [h | h];
      [|exact (Rlt_le_incl _ _ h)].
    assert (s : halfspace n (phi i z)).
    { exact (fst (hchart_open_cod (IsHalfChart := hatlas_chart i)) _
               (hchart_maps_to (IsHalfChart := hatlas_chart i) z u)). }
    destruct (hz (tr (phi i z; ((h, s), hchart_left (IsHalfChart := hatlas_chart i) z u)))).
  Qed.

  (** * 3. Smoothness *)

  Theorem half_plateau_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (i : I) (c : vec) (a r : R) (har : a < r * r)
    (sB : subset (half_ball c r) (Vc i))
    : IsHalfSmoothFunction psi Vc (half_plateau i c a r).
  Proof.
    intro j.
    refine (issmoothhalffun_local (Vc j) _ _
              (fst (hchart_open_cod (IsHalfChart := hatlas_chart j)))).
    intros y vy. destruct (LEM (Uc i (psi j y)) _) as [u | nu].
    - pose proof (half_transition_dom_open Uc phi psi Vc j i) as oO.
      refine (tr (half_transition_dom Uc psi Vc j i;
                  (fun z => ball_plateau c a (r * r) (phi i (psi j z));
                   ((oO, (vy, u)), (_, _))))).
      + exact (issmoothhalffun_compose _ _ (half_transition_smooth Uc phi psi Vc j i) _
                 (ball_plateau_smooth c a _ har)).
      + intros z hz. exact (half_plateau_on i c a r _ (snd hz))^.
    - pose proof (hchart_open_image (IsHalfChart := hatlas_chart j)
                    (complement (half_ball_image i c r)) (half_ball_image_closed i c r sB)) as oO.
      refine (tr (_; (fun _ => 0; ((oO, (vy, fun k => nu (half_ball_image_sub i c r sB _ k))),
                                   (issmoothhalffun_const _ 0, _))))).
      intros z hz. exact (half_plateau_zero i c a r _ (snd hz))^.
  Qed.

  (** * 4. Bumps *)

  (** A smooth function, [≥ 0], that is [0] off a closed set inside [O]. *)
  Definition IsHalfBumpIn `{lem : ExcludedMiddle} `{ua : Univalence}
      (O : M -> HProp) (f : M -> R) : Type
    := (IsHalfSmoothFunction psi Vc f * (forall z, 0 ≤ f z)
        * merely {K : M -> HProp & (closed K * subset K O * (forall z, ~ K z -> f z = 0))%type})%type.

  Theorem half_plateau_bump `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} (i : I) (c : vec) (a r : R) (har : a < r * r)
    (sB : subset (half_ball c r) (Vc i))
    : IsHalfBumpIn (Uc i) (half_plateau i c a r).
  Proof.
    refine (half_plateau_smooth i c a r har sB, half_plateau_nonneg i c a r har,
            tr (half_ball_image i c r; (half_ball_image_closed i c r sB,
                                        half_ball_image_sub i c r sB,
                                        half_plateau_zero i c a r))).
  Qed.

End HalfBump.
