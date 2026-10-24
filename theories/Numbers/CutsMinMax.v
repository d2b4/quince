(** The minimum and maximum of two Dedekind cuts, without excluded
    middle: the minimum has the conjunction of the two lower cuts as its
    lower cut and the disjunction of the upper cuts as its upper cut,
    the maximum the dual, and with them the order of CutsOrder is a
    lattice under [Univalence].

    Original. The statements are the lattice clause of the HoTT Book's
    Definition 11.2.7 (first edition, section 11.2.1), cited for its
    statement only; the proofs are written fresh.

    Contents:
    1. Minimum and maximum
    2. The lattice order
    3. Examples

    Layer: Numbers.
    Dependencies: Rationals, RationalsOrderedField, RationalsMinMax,
    Linarith, Cuts, CutsAdd, CutsMult, CutsOrder, CutsRing, CutsApart, Hierarchy
    Operations, Notations, Orders, LatticeOfOrder; HoTT Basics, Types,
    Truncations.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders LatticeOfOrder.
From Quince.Numbers Require Import Rationals RationalsOrderedField RationalsMinMax Linarith
  Cuts CutsAdd CutsMult CutsOrder CutsRing CutsApart.
Local Open Scope hierarchy_scope.

(** * 1. Minimum and maximum *)

Local Lemma Q_mid_lt_l (q a b : Q) : q < a -> q < b -> q < (q + Q_min a b) / 2.
Proof.
  intros ha hb. pose proof (Q_lt_min q a b ha hb). linarith.
Qed.

Local Lemma Q_mid_lt_min_l (q a b : Q) : q < Q_min a b -> (q + Q_min a b) / 2 < a.
Proof.
  intro h. pose proof (Q_min_le_l a b). linarith.
Qed.

Local Lemma Q_mid_lt_min_r (q a b : Q) : q < Q_min a b -> (q + Q_min a b) / 2 < b.
Proof.
  intro h. pose proof (Q_min_le_r a b). linarith.
Qed.

Local Lemma Q_mid_gt_r (r a b : Q) : a < r -> b < r -> (Q_max a b + r) / 2 < r.
Proof.
  intros ha hb. pose proof (Q_max_lt r a b ha hb). linarith.
Qed.

Local Lemma Q_mid_gt_max_l (r a b : Q) : Q_max a b < r -> a < (Q_max a b + r) / 2.
Proof.
  intro h. pose proof (Q_le_max_l a b). linarith.
Qed.

Local Lemma Q_mid_gt_max_r (r a b : Q) : Q_max a b < r -> b < (Q_max a b + r) / 2.
Proof.
  intro h. pose proof (Q_le_max_r a b). linarith.
Qed.

Definition cut_min (x y : Cut) : Cut.
Proof.
  snapply Build_Cut.
  - exact (fun q => Build_HProp (prod (lower x q) (lower y q))).
  - exact (fun r => Build_HProp (merely (upper x r + upper y r))).
  - refine (Trunc_rec _ (cut_lower_inhabited x)). intros [a la].
    refine (Trunc_rec _ (cut_lower_inhabited y)). intros [b lb].
    apply tr. exists (Q_min a b - 1). split.
    + refine (lower_down x _ a _ la). pose proof (Q_min_le_l a b). linarith.
    + refine (lower_down y _ b _ lb). pose proof (Q_min_le_r a b). linarith.
  - refine (Trunc_functor (-1) _ (cut_upper_inhabited x)). intros [r u].
    exists r. exact (tr (inl u)).
  - intro q. split.
    + intros [lx ly].
      refine (Trunc_rec _ (fst (cut_lower_rounded x q) lx)). intros [a [pa la]].
      refine (Trunc_rec _ (fst (cut_lower_rounded y q) ly)). intros [b [pb lb]].
      pose proof (Q_lt_min q a b pa pb) as m.
      apply tr. exists ((q + Q_min a b) / 2). split; [|split].
      * exact (Q_mid_lt_l q a b pa pb).
      * exact (lower_down x _ a (Q_mid_lt_min_l q a b m) la).
      * exact (lower_down y _ b (Q_mid_lt_min_r q a b m) lb).
    + intro h. refine (Trunc_rec _ h). intros [r [p [lx ly]]].
      exact (lower_down x q r p lx, lower_down y q r p ly).
  - intro r. split.
    + intro h. refine (Trunc_rec _ h). intros [u | u].
      * refine (Trunc_functor (-1) _ (fst (cut_upper_rounded x r) u)).
        intros [q [p u']]. exact (q; (p, tr (inl u'))).
      * refine (Trunc_functor (-1) _ (fst (cut_upper_rounded y r) u)).
        intros [q [p u']]. exact (q; (p, tr (inr u'))).
    + intro h. refine (Trunc_rec _ h). intros [q [p u]].
      refine (Trunc_functor (-1) _ u). intros [u' | u'].
      * exact (inl (upper_up x q r p u')).
      * exact (inr (upper_up y q r p u')).
  - intros q [lx ly] u. refine (Trunc_rec _ u). intros [u' | u'].
    + exact (cut_disjoint x q lx u').
    + exact (cut_disjoint y q ly u').
  - intros q r p.
    refine (Trunc_rec _ (cut_located x q r p)). intros [lx | ux].
    + refine (Trunc_functor (-1) _ (cut_located y q r p)). intros [ly | uy].
      * exact (inl (lx, ly)).
      * exact (inr (tr (inr uy))).
    + exact (tr (inr (tr (inl ux)))).
Defined. (* data: the cut whose lower cut the examples read *)

Definition cut_max (x y : Cut) : Cut.
Proof.
  snapply Build_Cut.
  - exact (fun q => Build_HProp (merely (lower x q + lower y q))).
  - exact (fun r => Build_HProp (prod (upper x r) (upper y r))).
  - refine (Trunc_functor (-1) _ (cut_lower_inhabited x)). intros [q l].
    exists q. exact (tr (inl l)).
  - refine (Trunc_rec _ (cut_upper_inhabited x)). intros [a ua].
    refine (Trunc_rec _ (cut_upper_inhabited y)). intros [b ub].
    apply tr. exists (Q_max a b + 1). split.
    + refine (upper_up x a _ _ ua). pose proof (Q_le_max_l a b). linarith.
    + refine (upper_up y b _ _ ub). pose proof (Q_le_max_r a b). linarith.
  - intro q. split.
    + intro h. refine (Trunc_rec _ h). intros [l | l].
      * refine (Trunc_functor (-1) _ (fst (cut_lower_rounded x q) l)).
        intros [r [p l']]. exact (r; (p, tr (inl l'))).
      * refine (Trunc_functor (-1) _ (fst (cut_lower_rounded y q) l)).
        intros [r [p l']]. exact (r; (p, tr (inr l'))).
    + intro h. refine (Trunc_rec _ h). intros [r [p l]].
      refine (Trunc_functor (-1) _ l). intros [l' | l'].
      * exact (inl (lower_down x q r p l')).
      * exact (inr (lower_down y q r p l')).
  - intro r. split.
    + intros [ux uy].
      refine (Trunc_rec _ (fst (cut_upper_rounded x r) ux)). intros [a [pa ua]].
      refine (Trunc_rec _ (fst (cut_upper_rounded y r) uy)). intros [b [pb ub]].
      pose proof (Q_max_lt r a b pa pb) as m.
      apply tr. exists ((Q_max a b + r) / 2). split; [|split].
      * exact (Q_mid_gt_r r a b pa pb).
      * exact (upper_up x a _ (Q_mid_gt_max_l r a b m) ua).
      * exact (upper_up y b _ (Q_mid_gt_max_r r a b m) ub).
    + intro h. refine (Trunc_rec _ h). intros [q [p [ux uy]]].
      exact (upper_up x q r p ux, upper_up y q r p uy).
  - intros q l [ux uy]. refine (Trunc_rec _ l). intros [l' | l'].
    + exact (cut_disjoint x q l' ux).
    + exact (cut_disjoint y q l' uy).
  - intros q r p.
    refine (Trunc_rec _ (cut_located x q r p)). intros [lx | ux].
    + exact (tr (inl (tr (inl lx)))).
    + refine (Trunc_functor (-1) _ (cut_located y q r p)). intros [ly | uy].
      * exact (inl (tr (inr ly))).
      * exact (inr (ux, uy)).
Defined. (* data: the cut whose lower cut the examples read *)

Lemma cut_min_lower (x y : Cut) (q : Q)
  : lower (cut_min x y) q <-> prod (lower x q) (lower y q).
Proof.
  exact (idmap, idmap).
Qed.

Lemma cut_max_lower (x y : Cut) (q : Q)
  : lower (cut_max x y) q <-> merely (lower x q + lower y q).
Proof.
  exact (idmap, idmap).
Qed.

#[export] Instance meet_cut : Meet Cut := cut_min.
#[export] Instance join_cut : Join Cut := cut_max.

(** * 2. The lattice order *)

Section Lattice.
  Context `{Univalence}.

  Global Instance islatticeorder_cut : IsLatticeOrder Cut.
  Proof.
    snapply Build_IsLatticeOrder.
    - snapply Build_IsPartialOrder.
      + snapply Build_IsPreOrder.
        * exact ishprop_cut_le.
        * exact cut_le_refl.
        * exact cut_le_trans.
      + exact cut_le_antisym.
    - intros x y q l. exact (fst l).
    - intros x y q l. exact (snd l).
    - intros x y z hx hy q l. exact (hx q l, hy q l).
    - intros x y q l. exact (tr (inl l)).
    - intros x y q l. exact (tr (inr l)).
    - intros x y z hx hy q l. refine (Trunc_rec _ l). intros [l' | l'].
      + exact (hx q l').
      + exact (hy q l').
  Qed.

End Lattice.

(** * 3. Examples *)

(** The minimum of zero and one has the lower cut of zero: a negative
    rational is in it; a rational below one is in their maximum. *)
Example cut_min_zero_one_lower (q : Q) (p : q < 0) : lower (cut_min cut_zero cut_one) q.
Proof.
  split.
  - exact p.
  - change (q < 1). linarith.
Qed.

Example cut_max_zero_one_lower (q : Q) (p : q < 1) : lower (cut_max cut_zero cut_one) q.
Proof.
  exact (tr (inr p)).
Qed.

