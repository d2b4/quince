(** The order on Dedekind cuts and their algebra: adding a cut preserves
    both orders, zero is below one, a product of positive cuts is
    positive and a product of non-negative cuts is non-negative, and
    the cuts are Archimedean: every cut is below the rational cut of
    some natural number.

    Original. Some statements are clauses of the HoTT Book's Definition
    11.2.7 (vi) (first edition, p. 380), for the cuts by its Theorem
    11.2.8 (p. 381): [0 < 1], and the forward directions of
    [x ≤ y ⇔ x + z ≤ y + z] and [x < y ⇔ x + z < y + z]. The two
    product facts are positive-cone forms, not the Book's clauses
    [x ≤ y ∧ 0 ≤ z ⇒ x z ≤ y z] and [0 < z ⇒ (x < y ⇔ x z < y z)]. The
    Archimedean property here is the bound by a natural number, not the
    Book's form (Theorem 11.2.6, p. 380, and p. 381: [Q] dense in the
    cuts), which is CutsConstructiveReals'. Cited for statements only;
    the proofs are written fresh.

    Contents:
    1. Addition and the order
    2. Products and the order
    3. The Archimedean property

    Layer: Numbers.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals
 RationalsOrderedField RationalsTactic RationalsMinMax RationalsArchimedean Linarith Cuts
 CutsApprox CutsAdd CutsBox CutsMult CutsSep CutsOrder.
From Stdlib Require Import Setoid Morphisms Ring.
Local Open Scope hierarchy_scope.

(** * 1. Addition and the order *)

Lemma cut_plus_le_l (z x y : Cut) : cut_le x y -> cut_le (cut_plus z x) (cut_plus z y).
Proof.
  intros h q l. refine (Trunc_functor (-1) _ l). intros [r [s [[lz lx] e]]].
  exact (r; (s; ((lz, h s lx), e))).
Qed.

Lemma cut_plus_lt_r (x y z : Cut) : cut_lt x y -> cut_lt (cut_plus x z) (cut_plus y z).
Proof.
  intro h. refine (Trunc_rec _ h). intros [a [ua la]].
  refine (Trunc_rec _ (fst (cut_lower_rounded y a) la)). intros [b [p lb]].
  assert (d : 0 < b - a) by linarith.
  refine (Trunc_functor (-1) _ (cut_approx z (b - a) d)). intros [c [lc uc]].
  exists (b + c). split.
  - refine (transport (sumset (upper x) (upper z)) (_ : a + (c + (b - a)) = b + c)
              (sumset_in _ _ _ _ ua uc)). q_ring.
  - exact (sumset_in _ _ _ _ lb lc).
Qed.

Lemma cut_zero_lt_one : cut_lt cut_zero cut_one.
Proof. exact (Q_cut_lt 0 1 idpath). Qed.

(** * 2. Products and the order *)

Lemma cut_mult_pos (x y : Cut)
  : cut_lt cut_zero x -> cut_lt cut_zero y -> cut_lt cut_zero (cut_mult x y).
Proof.
  intros hx hy. refine (Trunc_rec _ hx). intros [q [uq lq]]. change (0 < q) in uq.
  refine (Trunc_rec _ hy). intros [p [up lp]]. change (0 < p) in up.
  refine (Trunc_rec _ (cut_upper_inhabited x)). intros [b ub].
  refine (Trunc_rec _ (cut_upper_inhabited y)). intros [d ud].
  pose proof (Q_lt_trans _ _ _ uq (lower_lt_upper x q b lq ub)) as pb.
  pose proof (Q_lt_trans _ _ _ up (lower_lt_upper y p d lp ud)) as pd.
  set (B := Build_Box x y q b p d lq ub lp ud).
  assert (m : 0 < min4 q b p d).
  { apply min4_corners_gt.
    exact ((strict_ordered_ring_mult_pos _ _ uq up, strict_ordered_ring_mult_pos _ _ uq pd),
           (strict_ordered_ring_mult_pos _ _ pb up, strict_ordered_ring_mult_pos _ _ pb pd)). }
  apply tr. exists (Q_mid 0 (min4 q b p d)). split.
  - exact (Q_mid_lt_l _ _ m).
  - exact (tr (B; corners_gt_min4 _ _ _ _ _ (Q_mid_lt_r _ _ m))).
Qed.

Lemma cut_nonneg_upper (x : Cut) (b : Q) : cut_le cut_zero x -> upper x b -> 0 ≤ b.
Proof.
  intros h u. destruct (Q_le_lt_dec 0 b) as [p | p]; [exact p |].
  exact (Empty_rec (cut_disjoint x b (h b p) u)).
Qed.

Lemma cut_mult_nonneg (x y : Cut)
  : cut_le cut_zero x -> cut_le cut_zero y -> cut_le cut_zero (cut_mult x y).
Proof.
  intros hx hy q lq. change (q < 0) in lq.
  refine (Trunc_rec _ (cut_located (cut_mult x y) q (Q_mid q 0) (Q_mid_lt_l _ _ lq))).
  intros [l | u]; [exact l |].
  refine (Trunc_rec _ u). intros [B g].
  set (s := Q_max (box_a B) 0). set (t := Q_max (box_c B) 0).
  assert (sb : s ≤ box_b B).
  { apply (Q_max_case (fun w => w ≤ box_b B)).
    - exact (Q_lt_le _ _ (lower_lt_upper x _ _ (box_la B) (box_ub B))).
    - exact (cut_nonneg_upper x _ hx (box_ub B)). }
  assert (tb : t ≤ box_d B).
  { apply (Q_max_case (fun w => w ≤ box_d B)).
    - exact (Q_lt_le _ _ (lower_lt_upper y _ _ (box_lc B) (box_ud B))).
    - exact (cut_nonneg_upper y _ hy (box_ud B)). }
  pose proof (above_point _ _ _ _ _ s t g (Q_le_max_l _ _) sb (Q_le_max_l _ _) tb) as p.
  pose proof (ordered_ring_mult_nonneg s t (Q_le_max_r _ _) (Q_le_max_r _ _)) as n.
  exact (Empty_rec (Q_lt_not_le _ _ (Q_lt_trans _ _ _ p (Q_mid_lt_r _ _ lq)) n)).
Qed.

(** * 3. The Archimedean property *)

Theorem cut_archimedean (x : Cut) : merely {n : nat & cut_lt x (Q_cut (of_nat n))}.
Proof.
  refine (Trunc_rec _ (cut_upper_inhabited x)). intros [b u].
  refine (Trunc_functor (-1) _ (Q_archimedean b)). intros [n p].
  exact (n; tr (b; (u, p))).
Qed.

Example cut_archimedean_zero : merely {n : nat & cut_lt cut_zero (Q_cut (of_nat n))}
  := cut_archimedean cut_zero.
