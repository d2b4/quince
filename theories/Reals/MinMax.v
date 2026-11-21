(** Maximum and minimum of two reals: [Hierarchy/DecidablePseudoOrder]'s
    [dec_max] and [dec_min] at [R], which make [R] a lattice order and
    so a lattice. Each is a bound, is one of its arguments, is
    commutative and associative, and is the least upper bound or
    greatest lower bound in the non-strict and strict senses; the
    opposite of a maximum is the minimum of the opposites, and a
    nonnegative multiple of a maximum is the maximum of the multiples.
    Clamping to an interval, built from both, is in Reals/Clamp.

    Original. The statements follow Rocq Stdlib's Rbasic_fun.v in name
    where a name exists there; nothing is copied. The non-strict bounds,
    commutativity, associativity and the comparisons are the laws of
    [Hierarchy/LatticeOfOrder] at [R]; the strict bounds and the case
    analysis are proved by cases on the trichotomy.

    Contents:
    1. The lattice order of [R]
    2. [Rmax]
    3. [Rmin]
    4. Opposites and nonnegative multiples
    5. The maximum of finitely many terms
    6. Examples

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations RangeSum OrderedRing Lattice
  LatticeOfOrder DecidablePseudoOrder.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
Local Open Scope hierarchy_scope.

(** * 1. The lattice order of [R] *)

Definition Rmax `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : R := dec_max x y.

Definition Rmin `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : R := dec_min x y.

#[export] Instance R_meet `{lem : ExcludedMiddle} `{ua : Univalence} : Meet R := Rmin.
#[export] Instance R_join `{lem : ExcludedMiddle} `{ua : Univalence} : Join R := Rmax.

#[export] Instance R_islatticeorder `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsLatticeOrder R := islatticeorder_decidable.

#[export] Instance R_islattice `{lem : ExcludedMiddle} `{ua : Univalence}
  : IsLattice R := islattice_latticeorder.

(** * 2. [Rmax] *)

Lemma Rmax_l `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : x ≤ Rmax x y.
Proof. exact (join_ub_l x y). Qed.

Lemma Rmax_r `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : y ≤ Rmax x y.
Proof. exact (join_ub_r x y). Qed.

Lemma Rmax_lub `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : x ≤ z -> y ≤ z -> Rmax x y ≤ z.
Proof. exact (join_lub x y z). Qed.

Lemma Rmax_lub_lt `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : x < z -> y < z -> Rmax x y < z.
Proof.
  intros Hx Hy. unfold Rmax, dec_max. destruct (ordered_field_trichotomy x y); assumption.
Qed.

Lemma Rmax_right `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : x ≤ y -> Rmax x y = y.
Proof. exact (fst (lo_le_iff_join x y)). Qed.

Lemma Rmax_comm `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : Rmax x y = Rmax y x.
Proof. exact (lo_join_comm x y). Qed.

Lemma Rmax_left `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : y ≤ x -> Rmax x y = x.
Proof. intro H. exact (Rmax_comm x y @ Rmax_right y x H). Qed.

Lemma Rmax_assoc `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : Rmax x (Rmax y z) = Rmax (Rmax x y) z.
Proof. exact (lo_join_assoc x y z). Qed.

Lemma Rmax_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y x' y' : R) (hx : x ≤ x') (hy : y ≤ y') : Rmax x y ≤ Rmax x' y'.
Proof.
  exact (Rmax_lub _ _ _ (Rle_trans _ _ _ hx (Rmax_l _ _)) (Rle_trans _ _ _ hy (Rmax_r _ _))).
Qed.

Lemma Rmax_case `{lem : ExcludedMiddle} `{ua : Univalence}
  (P : R -> Type) (x y : R) : P x -> P y -> P (Rmax x y).
Proof.
  intros Hx Hy. unfold Rmax, dec_max. destruct (ordered_field_trichotomy x y); assumption.
Qed.

(** * 3. [Rmin] *)

Lemma Rmin_l `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : Rmin x y ≤ x.
Proof. exact (meet_lb_l x y). Qed.

Lemma Rmin_r `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : Rmin x y ≤ y.
Proof. exact (meet_lb_r x y). Qed.

Lemma Rmin_glb `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : z ≤ x -> z ≤ y -> z ≤ Rmin x y.
Proof. exact (meet_glb x y z). Qed.

Lemma Rmin_glb_lt `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : z < x -> z < y -> z < Rmin x y.
Proof.
  intros Hx Hy. unfold Rmin, dec_min. destruct (ordered_field_trichotomy x y); assumption.
Qed.

Lemma Rmin_pos `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : 0 < x -> 0 < y -> 0 < Rmin x y.
Proof. exact (Rmin_glb_lt x y 0). Qed.

Lemma Rmin_left `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : x ≤ y -> Rmin x y = x.
Proof. exact (fst (lo_le_iff_meet x y)). Qed.

Lemma Rmin_comm `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : Rmin x y = Rmin y x.
Proof. exact (lo_meet_comm x y). Qed.

Lemma Rmin_right `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R) : y ≤ x -> Rmin x y = y.
Proof. intro H. exact (Rmin_comm x y @ Rmin_left y x H). Qed.

Lemma Rmin_assoc `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y z : R) : Rmin x (Rmin y z) = Rmin (Rmin x y) z.
Proof. exact (lo_meet_assoc x y z). Qed.

Lemma Rmin_mono `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y x' y' : R) (hx : x ≤ x') (hy : y ≤ y') : Rmin x y ≤ Rmin x' y'.
Proof.
  exact (Rmin_glb _ _ _ (Rle_trans _ _ _ (Rmin_l _ _) hx) (Rle_trans _ _ _ (Rmin_r _ _) hy)).
Qed.

Lemma Rmin_case `{lem : ExcludedMiddle} `{ua : Univalence}
  (P : R -> Type) (x y : R) : P x -> P y -> P (Rmin x y).
Proof.
  intros Hx Hy. unfold Rmin, dec_min. destruct (ordered_field_trichotomy x y); assumption.
Qed.

(** * 4. Opposites and nonnegative multiples *)

Lemma Ropp_Rmax `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : - Rmax x y = Rmin (- x) (- y).
Proof.
  apply Rle_antisym.
  - exact (Rmin_glb _ _ _ (Ropp_le_contravar _ _ (Rmax_l x y))
                          (Ropp_le_contravar _ _ (Rmax_r x y))).
  - refine (Rle_rewrite_l (Ropp_involutive _) (Ropp_le_contravar _ _ (Rmax_lub x y _ _ _))).
    + exact (Rle_rewrite_l (Ropp_involutive x) (Ropp_le_contravar _ _ (Rmin_l (- x) (- y)))).
    + exact (Rle_rewrite_l (Ropp_involutive y) (Ropp_le_contravar _ _ (Rmin_r (- x) (- y)))).
Qed.

Lemma Ropp_Rmin `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : - Rmin x y = Rmax (- x) (- y).
Proof.
  apply Rle_antisym.
  - refine (Rle_rewrite_r (Ropp_involutive _) (Ropp_le_contravar _ _ (Rmin_glb x y _ _ _))).
    + exact (Rle_rewrite_r (Ropp_involutive x) (Ropp_le_contravar _ _ (Rmax_l (- x) (- y)))).
    + exact (Rle_rewrite_r (Ropp_involutive y) (Ropp_le_contravar _ _ (Rmax_r (- x) (- y)))).
  - exact (Rmax_lub _ _ _ (Ropp_le_contravar _ _ (Rmin_l x y))
                          (Ropp_le_contravar _ _ (Rmin_r x y))).
Qed.

Lemma Rmax_mult_l `{lem : ExcludedMiddle} `{ua : Univalence}
  (a x y : R) (ha : 0 ≤ a) : Rmax (a * x) (a * y) = a * Rmax x y.
Proof.
  destruct (Rle_lt_dec x y) as [h | h].
  - rewrite (Rmax_right _ _ h). exact (Rmax_right _ _ (Rmult_le_compat_l _ _ _ ha h)).
  - rewrite (Rmax_left _ _ (Rlt_le_incl _ _ h)).
    exact (Rmax_left _ _ (Rmult_le_compat_l _ _ _ ha (Rlt_le_incl _ _ h))).
Qed.

Lemma Rmax_mult_r `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y t : R) (ht : 0 ≤ t) : Rmax (x * t) (y * t) = Rmax x y * t.
Proof.
  rewrite (Rmult_comm x), (Rmult_comm y), (Rmult_comm (Rmax x y)). exact (Rmax_mult_l t x y ht).
Qed.

(** * 5. The maximum of finitely many terms *)

(** Each term below [N] is bounded by the fold of [Rmax] over the
    range; the limits of Analysis/ bound a convergent sequence by it. *)
Lemma fold_range_Rmax_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> R) (N n : nat) (p : (n < N)%nat)
  : f n ≤ fold_range Rmax 0 f N.
Proof.
  induction p as [| m p IH].
  - exact (Rmax_r _ _).
  - exact (Rle_trans _ _ _ IH (Rmax_l _ _)).
Qed.

(** The fold starts at [0], so it is nonnegative. *)
Lemma fold_range_Rmax_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : nat -> R) (n : nat) : 0 ≤ fold_range Rmax 0 f n.
Proof.
  induction n as [| n IH]; [exact (Rle_refl _) |].
  rewrite fold_range_succ. exact (Rle_trans _ _ _ IH (Rmax_l _ _)).
Qed.

(** * 6. Examples *)

Example Rmax_example `{lem : ExcludedMiddle} `{ua : Univalence}
  : Rmax 0 1 = 1 := Rmax_right 0 1 (Rlt_le_incl 0 1 Rlt_0_1).

Example Rmax_mono_example `{lem : ExcludedMiddle} `{ua : Univalence} : Rmax 0 0 ≤ Rmax 1 1 :=
  Rmax_mono 0 0 1 1 (Rlt_le_incl 0 1 Rlt_0_1) (Rlt_le_incl 0 1 Rlt_0_1).

Example Rmin_example `{lem : ExcludedMiddle} `{ua : Univalence}
  : Rmin 0 1 = 0 := Rmin_left 0 1 (Rlt_le_incl 0 1 Rlt_0_1).

Example Rmax_Rmin_absorb `{lem : ExcludedMiddle} `{ua : Univalence}
  : Rmax 1 (Rmin 1 0) = 1 := lo_join_absorb 1 0.
