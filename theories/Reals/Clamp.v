(** Clamping to an interval: [clamp lo hi y] is [y] moved into
    [[lo, hi]], [Rmax lo (Rmin hi y)]. It lies there, fixes its points,
    sends what is below or above to the nearer end, is monotone, and,
    as [Rmax c] and [Rmin c] are, does not increase distances. Sections
    6 and 7 of Reals/MinMax until 2026-11-19 (known defect S2-21).

    Original over Reals/MinMax; nothing is copied.

    Contents:
    1. Clamping to an interval
    2. Clamping does not increase distances
    3. Examples

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist MinMax.
Local Open Scope hierarchy_scope.

(** * 1. Clamping to an interval *)

(** [y] moved into [[lo, hi]]. *)
Definition clamp `{lem : ExcludedMiddle} `{ua : Univalence}
  (lo hi y : R) : R := Rmax lo (Rmin hi y).

Lemma clamp_lo `{lem : ExcludedMiddle} `{ua : Univalence} (lo hi y : R) : lo ≤ clamp lo hi y.
Proof. exact (Rmax_l _ _). Qed.

Lemma clamp_hi `{lem : ExcludedMiddle} `{ua : Univalence}
  (lo hi y : R) (p : lo ≤ hi) : clamp lo hi y ≤ hi.
Proof. exact (Rmax_lub _ _ _ p (Rmin_l _ _)). Qed.

Lemma clamp_id `{lem : ExcludedMiddle} `{ua : Univalence}
  (lo hi y : R) (p : lo ≤ y) (q : y ≤ hi) : clamp lo hi y = y.
Proof. unfold clamp. rewrite (Rmin_right _ _ q). exact (Rmax_right _ _ p). Qed.

Lemma clamp_below `{lem : ExcludedMiddle} `{ua : Univalence}
  (lo hi y : R) (p : y ≤ lo) : clamp lo hi y = lo.
Proof. exact (Rmax_left _ _ (Rle_trans _ _ _ (Rmin_r _ _) p)). Qed.

Lemma clamp_above `{lem : ExcludedMiddle} `{ua : Univalence}
  (lo hi y : R) (p : lo ≤ hi) (q : hi ≤ y) : clamp lo hi y = hi.
Proof. unfold clamp. rewrite (Rmin_left _ _ q). exact (Rmax_right _ _ p). Qed.

Lemma clamp_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (lo hi y z : R) (p : y ≤ z) : clamp lo hi y ≤ clamp lo hi z.
Proof.
  unfold clamp. refine (Rmax_lub _ _ _ (Rmax_l _ _) (Rle_trans _ _ _ _ (Rmax_r _ _))).
  exact (Rmin_glb _ _ _ (Rmin_l _ _) (Rle_trans _ _ _ (Rmin_r _ _) p)).
Qed.

(** Clamped to [[-c, c]], a real is at most [c] in absolute value. *)
Lemma clamp_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (c y : R) (p : 0 ≤ c) : Rabs (clamp (- c) c y) ≤ c.
Proof.
  assert (q : - c ≤ c)
    by (refine (Rle_trans _ 0 _ _ p); rewrite <- Ropp_0; exact (Ropp_le_contravar _ _ p)).
  apply Rabs_le; [exact (clamp_lo _ _ _) | exact (clamp_hi _ _ _ q)].
Qed.

(** [clamp 0 1] lands in [[-1, 1]]. *)
Lemma unit_clamp_abs `{lem : ExcludedMiddle} `{ua : Univalence} (y : R) : Rabs (clamp 0 1 y) ≤ 1.
Proof.
  rewrite (Rabs_pos_eq _ (clamp_lo 0 1 y)). exact (clamp_hi 0 1 y (Rlt_le_incl 0 1 Rlt_0_1)).
Qed.

(** * 2. Clamping does not increase distances *)

Local Lemma Rmax_le_plus_dist `{lem : ExcludedMiddle} `{ua : Univalence}
  (c y z : R) : Rmax c y ≤ Rmax c z + Rdist y z.
Proof.
  apply Rmax_lub.
  - exact (Rle_trans _ _ _ (Rmax_l c z) (Rle_plus_nonneg _ _ (Rdist_pos y z))).
  - refine (Rle_trans _ (z + Rdist y z) _ _ (Rplus_le_compat_r _ _ _ (Rmax_r c z))).
    refine (Rle_rewrite_l (x := z + (y - z)) _ (Rplus_le_compat_l z _ _ (Rle_abs (y - z)))).
    cring_paths.
Qed.

Lemma Rmax_dist `{lem : ExcludedMiddle} `{ua : Univalence}
  (c y z : R) : Rdist (Rmax c y) (Rmax c z) ≤ Rdist y z.
Proof.
  apply Rdist_le_of_bounds; [| exact (Rmax_le_plus_dist c y z)].
  pose proof (Rmax_le_plus_dist c z y) as h. rewrite Rdist_sym in h.
  refine (Rle_rewrite_r (y := Rmax c y + Rdist y z - Rdist y z) _ (Rplus_le_compat_r _ _ _ h)).
  cring_paths.
Qed.

(** [Rmin c] is [Rmax (- c)] conjugated by the opposite. *)
Lemma Rmin_dist `{lem : ExcludedMiddle} `{ua : Univalence}
  (c y z : R) : Rdist (Rmin c y) (Rmin c z) ≤ Rdist y z.
Proof.
  assert (e : forall w, Rmin c w = - Rmax (- c) (- w)).
  { intro w. rewrite Ropp_Rmax, !Ropp_involutive. reflexivity. }
  rewrite !e, Rdist_opp, <- (Rdist_opp y z). exact (Rmax_dist _ _ _).
Qed.

Lemma clamp_dist `{lem : ExcludedMiddle} `{ua : Univalence}
  (lo hi y z : R) : Rdist (clamp lo hi y) (clamp lo hi z) ≤ Rdist y z.
Proof. exact (Rle_trans _ _ _ (Rmax_dist lo _ _) (Rmin_dist hi y z)). Qed.

(** * 3. Examples *)

Example clamp_inside `{lem : ExcludedMiddle} `{ua : Univalence}
  : clamp 0 1 0 = 0 := clamp_id 0 1 0 (Rle_refl 0) (Rlt_le_incl 0 1 Rlt_0_1).
