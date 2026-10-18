(** A positive Dedekind cut times its reciprocal is one. By separation:
    a rational above one that is a lower bound of the product would lie
    below a product [s c] with [s] a point of [x] and [c] a lower bound
    of the reciprocal, which is at most one; a rational below one that
    is an upper bound would lie above [s d] with [d] an upper bound of
    the reciprocal, which is above one.

    Original. The statement is the HoTT Book's (section 11.2), cited
    for its statement only; the proof is written fresh.

    Contents:
    1. The product with the reciprocal

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsMinMax, Cuts, CutsAdd, CutsBox, CutsMult, CutsSep,
    CutsOrder, CutsInv, Hierarchy Operations, Notations, OrderedRing;
    HoTT Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Cuts CutsAdd CutsBox CutsMult CutsSep
  CutsOrder CutsInv.
Local Open Scope hierarchy_scope.

(** * 1. The product with the reciprocal *)

Theorem cut_mult_inv_pos `{Univalence} (x : Cut) (px : cut_lt cut_zero x)
  : cut_mult x (cut_inv_pos x px) = cut_one.
Proof.
  set (y := cut_inv_pos x px).
  apply cut_eq_sep.
  - intros q h u. change (1 < q) in u. pose proof (Q_lt_trans 0 1 q idpath u) as q0.
    refine (Trunc_rec _ h). intros [B g].
    refine (Trunc_rec _ (pos_lower x px)). intros [a0 [la0 pa0]].
    set (s := Q_max (box_a B) a0).
    pose proof (Q_lt_le_trans _ _ _ pa0 (Q_le_max_r (box_a B) a0)) as ps.
    assert (sb : forall b, upper x b -> s ≤ b).
    { intros b ub. apply (Q_max_case (fun w => w ≤ b)); apply Q_lt_le;
        apply (lower_lt_upper x); [exact (box_la B) | exact ub | exact la0 | exact ub]. }
    pose proof (below_point _ _ _ _ _ s (box_c B) g (Q_le_max_l _ _) (sb _ (box_ub B))
                  (Q_le_refl _) (Q_lt_le _ _ (lower_lt_upper y _ _ (box_lc B) (box_ud B)))) as p.
    assert (k : s * box_c B < q).
    { refine (Trunc_rec _ (box_lc B)). intros [n | [b' [ub' m]]].
      - assert (z : s * 0 = 0) by q_ring.
        exact (Q_le_lt_trans _ _ _ (Q_le_rewrite_r z (Q_mult_le_l s _ 0 (Q_lt_le _ _ ps) n)) q0).
      - destruct (Q_le_lt_dec 0 (box_c B)) as [c0 | cn].
        + refine (Q_le_lt_trans _ _ _ (Q_mult_le_r _ s b' c0 (sb _ ub')) _).
          exact (Q_lt_trans _ _ _ (Q_lt_rewrite_l (Q_mult_comm _ _) m) u).
        + assert (z : s * 0 = 0) by q_ring.
          exact (Q_le_lt_trans _ _ _ (Q_le_rewrite_r z (Q_mult_le_l s _ 0 (Q_lt_le _ _ ps)
                                                         (Q_lt_le _ _ cn))) q0). }
    exact (Q_lt_irrefl q (Q_lt_trans _ _ _ p k)).
  - intros q l h. change (q < 1) in l.
    refine (Trunc_rec _ h). intros [B g].
    refine (Trunc_rec _ (box_ud B)). intros [pd [a' [[la' pa'] m]]].
    set (s := Q_max (box_a B) a').
    assert (sb : s ≤ box_b B).
    { apply (Q_max_case (fun w => w ≤ box_b B)); apply Q_lt_le;
        apply (lower_lt_upper x); [exact (box_la B) | exact (box_ub B) | exact la' | exact (box_ub B)]. }
    pose proof (above_point _ _ _ _ _ s (box_d B) g (Q_le_max_l _ _) sb
                  (Q_lt_le _ _ (lower_lt_upper y _ _ (box_lc B) (box_ud B))) (Q_le_refl _)) as p.
    pose proof (Q_mult_le_r _ a' s (Q_lt_le _ _ pd) (Q_le_max_r _ _)) as k.
    pose proof (Q_lt_le_trans _ _ _ (Q_lt_rewrite_r (Q_mult_comm _ _) m) k) as k'.
    exact (Q_lt_irrefl q (Q_lt_trans _ _ _ l (Q_lt_trans _ _ _ k' p))).
Qed.
