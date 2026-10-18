(** The ring laws of multiplication of Dedekind cuts: one is a unit,
    multiplication is associative, and it distributes over addition.
    Each law is [cut_eq_sep]: a lower bound of one side that is an upper
    bound of the other would be both below and above the same rational
    product, evaluated at a common point of all the witness intervals.

    Original. The statements are the HoTT Book's (section 11.2), cited
    for their statements only; the proofs are written fresh.

    Contents:
    1. One
    2. Associativity
    3. Distributivity
    4. Mirrored forms

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, Cuts, CutsAdd, CutsAddLaws, CutsBox, CutsMult,
    CutsSep, Hierarchy Operations, Notations, OrderedRing; HoTT Basics,
    Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Cuts CutsAdd CutsAddLaws CutsBox
  CutsMult CutsSep.
Local Open Scope hierarchy_scope.

(** Two products of the same three points, bracketed both ways, from
    boxes for [x], [y] and for [y], [z]. *)
Lemma triple_point (x y z : Cut) (B1 B2 : Box x y) (B4 B5 : Box y z) (a3 b3 e f m M n N : Q)
  (la3 : lower x a3) (ub3 : upper x b3) (le : lower z e) (uf : upper z f)
  (g1 : corners_gt m (box_a B1) (box_b B1) (box_c B1) (box_d B1))
  (l2 : corners_lt M (box_a B2) (box_b B2) (box_c B2) (box_d B2))
  (g4 : corners_gt n (box_a B4) (box_b B4) (box_c B4) (box_d B4))
  (l5 : corners_lt N (box_a B5) (box_b B5) (box_c B5) (box_d B5))
  : {s : Q & {t : Q & {u : Q & prod (prod (prod (a3 ≤ s) (s ≤ b3)) (prod (e ≤ u) (u ≤ f)))
      (prod (prod (m ≤ s * t) (s * t ≤ M)) (prod (n ≤ t * u) (t * u ≤ N)))}}}.
Proof.
  set (s := max4' (box_a B1) (box_a B2) a3 a3).
  set (t := max4' (box_c B1) (box_c B2) (box_a B4) (box_a B5)).
  set (u := max4' (box_c B4) (box_c B5) e e).
  destruct (le_max4' (box_a B1) (box_a B2) a3 a3) as [[s1 s2] [s3 _]].
  destruct (le_max4' (box_c B1) (box_c B2) (box_a B4) (box_a B5)) as [[t1 t2] [t3 t4]].
  destruct (le_max4' (box_c B4) (box_c B5) e e) as [[u1 u2] [u3 _]].
  pose proof (box_la B1). pose proof (box_la B2). pose proof (box_ub B1). pose proof (box_ub B2).
  pose proof (box_lc B1). pose proof (box_lc B2). pose proof (box_ud B1). pose proof (box_ud B2).
  pose proof (box_la B4). pose proof (box_la B5). pose proof (box_ub B4). pose proof (box_ub B5).
  pose proof (box_lc B4). pose proof (box_lc B5). pose proof (box_ud B4). pose proof (box_ud B5).
  assert (sb : forall b, upper x b -> s ≤ b) by (intros; apply (max4'_le x); assumption).
  assert (tb : forall b, upper y b -> t ≤ b) by (intros; apply (max4'_le y); assumption).
  assert (ub : forall b, upper z b -> u ≤ b) by (intros; apply (max4'_le z); assumption).
  exists s, t, u. refine (((s3, sb _ ub3), (u3, ub _ uf)), ((_, _), (_, _))); apply Q_lt_le.
  - exact (below_point _ _ _ _ _ s t g1 s1 (sb _ (box_ub B1)) t1 (tb _ (box_ud B1))).
  - exact (above_point _ _ _ _ _ s t l2 s2 (sb _ (box_ub B2)) t2 (tb _ (box_ud B2))).
  - exact (below_point _ _ _ _ _ t u g4 t3 (tb _ (box_ub B4)) u1 (ub _ (box_ud B4))).
  - exact (above_point _ _ _ _ _ t u l5 t4 (tb _ (box_ub B5)) u2 (ub _ (box_ud B5))).
Qed.

Section Laws.

  Context `{Univalence}.

  (** * 1. One *)

  Theorem cut_mult_one_r (x : Cut) : cut_mult x cut_one = x.
  Proof.
    apply cut_eq_sep.
    - intros q h u. refine (Trunc_rec _ h). intros [B g].
      pose proof (box_lc B) as c1. pose proof (box_ud B) as d1. change (box_c B < 1) in c1.
      change (1 < box_d B) in d1.
      pose proof (below_point _ _ _ _ _ (box_a B) 1 g (Q_le_refl _)
                    (Q_lt_le _ _ (lower_lt_upper x _ _ (box_la B) (box_ub B)))
                    (Q_lt_le _ _ c1) (Q_lt_le _ _ d1)) as p.
      exact (Q_lt_irrefl q (Q_lt_trans _ _ _ (Q_lt_rewrite_r (Q_mult_1_r _) p)
                              (lower_lt_upper x _ _ (box_la B) u))).
    - intros q l h. refine (Trunc_rec _ h). intros [B g].
      pose proof (box_lc B) as c1. pose proof (box_ud B) as d1. change (box_c B < 1) in c1.
      change (1 < box_d B) in d1.
      pose proof (above_point _ _ _ _ _ (box_b B) 1 g
                    (Q_lt_le _ _ (lower_lt_upper x _ _ (box_la B) (box_ub B))) (Q_le_refl _)
                    (Q_lt_le _ _ c1) (Q_lt_le _ _ d1)) as p.
      exact (Q_lt_irrefl q (Q_lt_trans _ _ _ (lower_lt_upper x _ _ l (box_ub B))
                              (Q_lt_rewrite_l (Q_mult_1_r _) p))).
  Qed.

  (** * 2. Associativity *)

  Theorem cut_mult_assoc (x y z : Cut)
    : cut_mult (cut_mult x y) z = cut_mult x (cut_mult y z).
  Proof.
    apply cut_eq_sep.
    - intros q h h'. refine (Trunc_rec _ h). intros [B0 g0].
      refine (Trunc_rec _ h'). intros [B3 l3].
      refine (Trunc_rec _ (box_la B0)). intros [B1 g1].
      refine (Trunc_rec _ (box_ub B0)). intros [B2 l2].
      refine (Trunc_rec _ (box_lc B3)). intros [B4 g4].
      refine (Trunc_rec _ (box_ud B3)). intros [B5 l5].
      destruct (triple_point x y z B1 B2 B4 B5 _ _ _ _ _ _ _ _ (box_la B3) (box_ub B3)
                  (box_lc B0) (box_ud B0) g1 l2 g4 l5)
        as [s [t [u [[[s1 s2] [u1 u2]] [[m1 m2] [n1 n2]]]]]].
      pose proof (below_point _ _ _ _ _ _ _ g0 m1 m2 u1 u2) as p.
      pose proof (above_point _ _ _ _ _ _ _ l3 s1 s2 n1 n2) as p'.
      exact (Q_lt_irrefl q (Q_lt_trans _ _ _ p (Q_lt_rewrite_l (Q_mult_assoc s t u) p'))).
    - intros q h h'. refine (Trunc_rec _ h). intros [B3 g3].
      refine (Trunc_rec _ h'). intros [B0 l0].
      refine (Trunc_rec _ (box_la B0)). intros [B1 g1].
      refine (Trunc_rec _ (box_ub B0)). intros [B2 l2].
      refine (Trunc_rec _ (box_lc B3)). intros [B4 g4].
      refine (Trunc_rec _ (box_ud B3)). intros [B5 l5].
      destruct (triple_point x y z B1 B2 B4 B5 _ _ _ _ _ _ _ _ (box_la B3) (box_ub B3)
                  (box_lc B0) (box_ud B0) g1 l2 g4 l5)
        as [s [t [u [[[s1 s2] [u1 u2]] [[m1 m2] [n1 n2]]]]]].
      pose proof (below_point _ _ _ _ _ _ _ g3 s1 s2 n1 n2) as p.
      pose proof (above_point _ _ _ _ _ _ _ l0 m1 m2 u1 u2) as p'.
      exact (Q_lt_irrefl q (Q_lt_trans _ _ _ (Q_lt_rewrite_r (Q_mult_assoc s t u) p) p')).
  Qed.

  (** * 3. Distributivity *)

  Theorem cut_mult_plus_distr_l (x y z : Cut)
    : cut_mult x (cut_plus y z) = cut_plus (cut_mult x y) (cut_mult x z).
  Proof.
    apply cut_eq_sep.
    - intros q h h'. refine (Trunc_rec _ h). intros [B0 g0].
      refine (Trunc_rec _ (box_lc B0)). intros [c1 [c2 [[lc1 lc2] ev]]].
      refine (Trunc_rec _ (box_ud B0)). intros [d1 [d2 [[ud1 ud2] eV]]].
      refine (Trunc_rec _ h'). intros [r1 [r2 [[h1 h2] eq]]].
      refine (Trunc_rec _ h1). intros [B1 l1]. refine (Trunc_rec _ h2). intros [B2 l2].
      set (s := max4' (box_a B0) (box_a B1) (box_a B2) (box_a B0)).
      set (t := max4' c1 (box_c B1) c1 c1). set (u := max4' c2 (box_c B2) c2 c2).
      destruct (le_max4' (box_a B0) (box_a B1) (box_a B2) (box_a B0)) as [[s0 s1] [s2 _]].
      destruct (le_max4' c1 (box_c B1) c1 c1) as [[t0 t1] _].
      destruct (le_max4' c2 (box_c B2) c2 c2) as [[u0 u1] _].
      pose proof (box_la B0). pose proof (box_la B1). pose proof (box_la B2).
      pose proof (box_lc B1). pose proof (box_lc B2).
      assert (sb : forall b, upper x b -> s ≤ b) by (intros; apply (max4'_le x); assumption).
      assert (tb : forall b, upper y b -> t ≤ b) by (intros; apply (max4'_le y); assumption).
      assert (ub : forall b, upper z b -> u ≤ b) by (intros; apply (max4'_le z); assumption).
      pose proof (below_point _ _ _ _ _ s (t + u) g0 s0 (sb _ (box_ub B0))
                    (Q_le_rewrite_l ev^ (Q_plus_le_compat _ _ _ _ t0 u0))
                    (Q_le_rewrite_r eV^ (Q_plus_le_compat _ _ _ _ (tb _ ud1) (ub _ ud2)))) as p.
      pose proof (Q_plus_lt_compat _ _ _ _
                    (above_point _ _ _ _ _ s t l1 s1 (sb _ (box_ub B1)) t1 (tb _ (box_ud B1)))
                    (above_point _ _ _ _ _ s u l2 s2 (sb _ (box_ub B2)) u1 (ub _ (box_ud B2))))
        as p'.
      exact (Q_lt_irrefl q (Q_lt_trans _ _ _ (Q_lt_rewrite_r (Q_distr_l s t u) p)
                              (Q_lt_rewrite_r eq^ p'))).
    - intros q h h'. refine (Trunc_rec _ h'). intros [B0 l0].
      refine (Trunc_rec _ (box_lc B0)). intros [c1 [c2 [[lc1 lc2] ev]]].
      refine (Trunc_rec _ (box_ud B0)). intros [d1 [d2 [[ud1 ud2] eV]]].
      refine (Trunc_rec _ h). intros [r1 [r2 [[h1 h2] eq]]].
      refine (Trunc_rec _ h1). intros [B1 g1]. refine (Trunc_rec _ h2). intros [B2 g2].
      set (s := max4' (box_a B0) (box_a B1) (box_a B2) (box_a B0)).
      set (t := max4' c1 (box_c B1) c1 c1). set (u := max4' c2 (box_c B2) c2 c2).
      destruct (le_max4' (box_a B0) (box_a B1) (box_a B2) (box_a B0)) as [[s0 s1] [s2 _]].
      destruct (le_max4' c1 (box_c B1) c1 c1) as [[t0 t1] _].
      destruct (le_max4' c2 (box_c B2) c2 c2) as [[u0 u1] _].
      pose proof (box_la B0). pose proof (box_la B1). pose proof (box_la B2).
      pose proof (box_lc B1). pose proof (box_lc B2).
      assert (sb : forall b, upper x b -> s ≤ b) by (intros; apply (max4'_le x); assumption).
      assert (tb : forall b, upper y b -> t ≤ b) by (intros; apply (max4'_le y); assumption).
      assert (ub : forall b, upper z b -> u ≤ b) by (intros; apply (max4'_le z); assumption).
      pose proof (above_point _ _ _ _ _ s (t + u) l0 s0 (sb _ (box_ub B0))
                    (Q_le_rewrite_l ev^ (Q_plus_le_compat _ _ _ _ t0 u0))
                    (Q_le_rewrite_r eV^ (Q_plus_le_compat _ _ _ _ (tb _ ud1) (ub _ ud2)))) as p.
      pose proof (Q_plus_lt_compat _ _ _ _
                    (below_point _ _ _ _ _ s t g1 s1 (sb _ (box_ub B1)) t1 (tb _ (box_ud B1)))
                    (below_point _ _ _ _ _ s u g2 s2 (sb _ (box_ub B2)) u1 (ub _ (box_ud B2))))
        as p'.
      exact (Q_lt_irrefl q (Q_lt_trans _ _ _ (Q_lt_rewrite_l eq^ p')
                              (Q_lt_rewrite_l (Q_distr_l s t u) p))).
  Qed.

  (** * 4. Mirrored forms *)

  Theorem cut_mult_one_l (x : Cut) : cut_mult cut_one x = x.
  Proof. exact (cut_mult_comm _ _ @ cut_mult_one_r x). Qed.

  Theorem cut_mult_plus_distr_r (x y z : Cut)
    : cut_mult (cut_plus x y) z = cut_plus (cut_mult x z) (cut_mult y z).
  Proof.
    exact (cut_mult_comm _ _ @ cut_mult_plus_distr_l z x y
           @ ap011 cut_plus (cut_mult_comm z x) (cut_mult_comm z y)).
  Qed.

End Laws.
