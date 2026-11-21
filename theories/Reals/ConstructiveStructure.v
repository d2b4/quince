(** Under excluded middle, the real numbers [R] of Reals/Dedekind are a
    constructive ordered field ([isconstructiveorderedfield_R]) and a
    constructive reals ([isconstructivereals_R]), with their own sum,
    product, order [≤], strict order [<], minimum, maximum and inverse,
    and with apartness [x < y + y < x] and reciprocal [recip x _ :=
    Rinv x], declared here.

    [R] is the type of the cuts at [Set], and the cuts are a
    constructive reals (Numbers/CutsConstructiveReals), but that proof
    does not instantiate at [R]'s own order: [R]'s [<] lives above
    [Set], while the cuts' proof keeps the order in the universe of the
    cuts' predicates, which is [Set] at [R]. So the structure is carried
    over by Numbers/ConstructiveTransfer, which needs only that the two
    structures agree: [R]'s operations are the cuts' along the paths of
    Reals/Dedekind, [<] is the cuts' order wrapped in a record, and the
    rest agree under excluded middle: [x ≤ y], which is "[<] or [=]",
    with the cuts' [cut_le] ([Rle_iff_cut_le]); [Rmin] and [Rmax], read
    off decisions of the order, with [cut_min] and [cut_max]
    ([cut_min_Rmin], [cut_max_Rmax]); and [Rinv] with [cut_recip] away
    from zero ([cut_recip_Rinv]).

    Original over Reals/Dedekind, Reals/MinMax and
    Numbers/CutsConstructiveReals; nothing is ported. No lemma here
    needs a change to Reals/Dedekind.v or Reals/Structure.v.

    Contents:
    1. Apartness and reciprocal
    2. The order, the lattice and the inverse against the cuts'
    3. The two structures

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations LatticeOfOrder
  ConstructiveOrderedField.
From Quince.Numbers Require Import OfQ CutsRing CutsOrder CutsApart CutsMinMax
  CutsConstructiveField ConstructiveReals CutsConstructiveReals
  ConstructiveTransfer.
From Quince.Reals Require Import Axioms MinMax Inequalities.
Local Open Scope hierarchy_scope.

(** * 1. Apartness and reciprocal *)

(** Two reals are apart when one is below the other. *)
#[export] Instance R_apart : Apart R := fun x y => sum (x < y) (y < x).

(** The reciprocal of a real apart from zero is its inverse. *)
#[export] Instance R_recip `{ExcludedMiddle} `{Univalence} : Recip R
  := fun x _ => Rinv x.

Example R_apart_zero_one `{Univalence} : apart (0 : R) 1 := inl Rlt_0_1.

Example R_recip_one `{ExcludedMiddle} `{Univalence}
  : recip (1 : R) (inr Rlt_0_1) = Rinv 1
  := idpath.

Lemma ishprop_R_apart `{Univalence} : is_mere_relation R apart.
Proof.
  intros x y. apply ishprop_sum; [exact _ | exact _ | ].
  intros l m. exact (Rlt_asym x y l m).
Qed.

(** * 2. The order, the lattice and the inverse against the cuts' *)

Lemma Rlt_iff_cut_lt (x y : R) : x < y <-> cut_lt x y.
Proof.
  split; [exact Rlt_cut | exact Build_Rlt].
Qed.

Lemma R_apart_iff_cut_apart (x y : R) : apart x y <-> cut_apart x y.
Proof.
  split; intros [l | l].
  - exact (inl (Rlt_cut l)).
  - exact (inr (Rlt_cut l)).
  - exact (inl (Build_Rlt l)).
  - exact (inr (Build_Rlt l)).
Qed.

Lemma Rle_iff_cut_le `{ExcludedMiddle} `{Univalence} (x y : R)
  : x ≤ y <-> cut_le x y.
Proof.
  split.
  - intros [l | p].
    + exact (cut_lt_le x y (Rlt_cut l)).
    + destruct p. exact (cut_le_refl x).
  - intros l. destruct (LEM (x < y) _) as [m | m].
    + exact (inl m).
    + right. apply cut_le_antisym; [exact l | ].
      exact (cut_not_lt_le x y (fun c => m (Build_Rlt c))).
Qed.

(** In the cuts' lattice, the minimum of two ordered cuts is the
    smaller, and the maximum the larger. *)
Local Lemma cut_min_of_le `{Univalence} (x y : R) (l : cut_le x y) : cut_min x y = x.
Proof.
  pose (L := @islatticeorder_cut _).
  apply cut_le_antisym.
  - exact (@meet_lb_l _ _ _ _ L x y).
  - exact (@meet_glb _ _ _ _ L x y x (cut_le_refl x) l).
Qed.

Local Lemma cut_min_of_ge `{Univalence} (x y : R) (l : cut_le y x) : cut_min x y = y.
Proof.
  pose (L := @islatticeorder_cut _).
  apply cut_le_antisym.
  - exact (@meet_lb_r _ _ _ _ L x y).
  - exact (@meet_glb _ _ _ _ L x y y l (cut_le_refl y)).
Qed.

Local Lemma cut_max_of_le `{Univalence} (x y : R) (l : cut_le x y) : cut_max x y = y.
Proof.
  pose (L := @islatticeorder_cut _).
  apply cut_le_antisym.
  - exact (@join_lub _ _ _ _ L x y y l (cut_le_refl y)).
  - exact (@join_ub_r _ _ _ _ L x y).
Qed.

Local Lemma cut_max_of_ge `{Univalence} (x y : R) (l : cut_le y x) : cut_max x y = x.
Proof.
  pose (L := @islatticeorder_cut _).
  apply cut_le_antisym.
  - exact (@join_lub _ _ _ _ L x y x (cut_le_refl x) l).
  - exact (@join_ub_l _ _ _ _ L x y).
Qed.

Lemma cut_min_Rmin `{ExcludedMiddle} `{Univalence} (x y : R) : cut_min x y = Rmin x y.
Proof.
  destruct (LEM (x ≤ y) _) as [l | n].
  - rewrite (Rmin_left x y l). exact (cut_min_of_le x y (fst (Rle_iff_cut_le x y) l)).
  - pose (l := cut_not_lt_le x y (fun c => n (inl (Build_Rlt c)))).
    rewrite (Rmin_right x y (snd (Rle_iff_cut_le y x) l)).
    exact (cut_min_of_ge x y l).
Qed.

Lemma cut_max_Rmax `{ExcludedMiddle} `{Univalence} (x y : R) : cut_max x y = Rmax x y.
Proof.
  destruct (LEM (x ≤ y) _) as [l | n].
  - rewrite (Rmax_right x y l). exact (cut_max_of_le x y (fst (Rle_iff_cut_le x y) l)).
  - pose (l := cut_not_lt_le x y (fun c => n (inl (Build_Rlt c)))).
    rewrite (Rmax_left x y (snd (Rle_iff_cut_le y x) l)).
    exact (cut_max_of_ge x y l).
Qed.

(** The cuts' reciprocal of a real apart from zero is its inverse:
    its product with the real is one. *)
Lemma cut_recip_Rinv `{ExcludedMiddle} `{Univalence} (x : R)
  (a : cut_apart x R_cut0) : (cut_recip x a : R) = Rinv x.
Proof.
  exact (inv_of_mult_one x (cut_recip x a : R)
           (ap10 (ap10 path_Rmult x) _ @ cut_mult_recip x a @ path_R1^)).
Qed.

(** * 3. The two structures *)

(** The cuts' structure, carried to [R]'s operations. The reciprocal's
    agreement is proved again inline: [cut_recip_Rinv]'s universes are
    fixed against [R]'s and do not meet those of
    [isconstructivereals_cut], while the inline proof takes the latter. *)
Theorem isconstructivereals_R `{ExcludedMiddle} `{Univalence}
  : IsConstructiveReals R.
Proof.
  refine (@isconstructivereals_transfer R R_cut_plus R_plus R_cut_mult R_mult
            R_cut0 R_zero R_cut1 R_one R_cut_opp R_neg apart_cut R_apart recip_cut R_recip
            le_cut R_le lt_cut R_lt meet_cut R_meet join_cut R_join
            path_Rplus^ path_Rmult^ path_R0^ path_R1^ path_Ropp^ _ _ _ _ _ _ _ _ _ _
            (@isconstructivereals_cut _
              : @IsConstructiveReals R R_cut_plus R_cut_mult R_cut0 R_cut1
                  R_cut_opp apart_cut recip_cut le_cut lt_cut meet_cut join_cut)).
  - intros x y. exact (iff_inverse (R_apart_iff_cut_apart x y)).
  - exact ishprop_R_apart.
  - intros x a a'.
    exact (inv_of_mult_one x (recip_cut x a : R)
             (ap10 (ap10 path_Rmult x) _ @ cut_mult_recip x a @ path_R1^)).
  - intros x y. exact (iff_inverse (Rle_iff_cut_le x y)).
  - intros x y. exact (iff_inverse (Rlt_iff_cut_lt x y)).
  - exact cut_min_Rmin.
  - exact cut_max_Rmax.
Qed.

Theorem isconstructiveorderedfield_R `{ExcludedMiddle} `{Univalence}
  : IsConstructiveOrderedField R.
Proof.
  exact (@cr_field R _ _ _ _ _ _ _ _ _ _ _ isconstructivereals_R).
Qed.
