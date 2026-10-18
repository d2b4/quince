(** The rationals are Archimedean: every rational lies below the image
    of some natural number, and so every rational lies below some
    natural multiple of any positive rational. The bound is found on a
    representing fraction n / d by cases on the sign of [n], with the
    integers written through [of_nat] so that [int_ring] closes the
    arithmetic.

    Original; nothing is copied.

    Contents:
    1. Integer bounds
    2. Naturals in the rationals
    3. The Archimedean property

    Layer: Numbers.
    Dependencies: Int, IntRing, IntOrder, IntSign, Rationals,
    RationalsRing, RationalsField, RationalsOrder,
    RationalsOrderedField, RationalsTactic, Hierarchy Operations,
    Notations, Ring, OrderedRing; HoTT Basics, Types, Truncations,
    Colimits.Quotient, Spaces.Int; Stdlib Setoid, Morphisms, Ring,
    Field.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Ring OrderedRing.
From Quince.Numbers Require Import Int IntRing IntOrder IntSign Rationals RationalsRing
  RationalsField RationalsOrder RationalsOrderedField RationalsTactic.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

#[local] Instance issemiring_int : IsSemiRing Int := issemiring_isring.

(** * 1. Integer bounds *)

Lemma int_pos_succ (t : nat) : int_pos (1 + of_nat t).
Proof. exact (transport int_pos (of_nat_int (S t))^ tt). Qed.

Lemma int_nonneg_of_nat' (n : nat) : int_nonneg (of_nat n).
Proof. exact (transport int_nonneg (of_nat_int n)^ (int_nonneg_of_nat n)). Qed.

Lemma int_pos_succ_nonneg (x : Int) : int_nonneg x -> int_pos (1 + x).
Proof.
  intro h. destruct (int_nonneg_to_nat x h) as [t e].
  rewrite <- e, <- of_nat_int. exact (int_pos_succ t).
Qed.

Lemma posS_of_nat (j : nat) : posS j = 1 + of_nat j.
Proof. exact (of_nat_int (S j))^. Qed.

(** For [n] and a positive [d], some [m] has [m d - n] positive. *)
Lemma int_archimedean (n d : Int) (p : int_pos d) : {m : nat & int_pos (of_nat m * d - n)}.
Proof.
  destruct d as [j | | j]; [destruct p | destruct p |].
  rewrite (posS_of_nat j).
  destruct n as [k | | k].
  - exists 1%nat.
    change (negS k) with (- posS k). rewrite (posS_of_nat k).
    refine (transport int_pos (_ : 1 + of_nat (j + S k)%nat = _) (int_pos_succ _)).
    rewrite of_nat_add. cbn [of_nat]. int_ring.
  - exists 1%nat.
    assert (e : 1 + of_nat j = of_nat (A := Int) 1 * (1 + of_nat j) - 0)
      by (cbn [of_nat]; int_ring).
    exact (transport int_pos e (int_pos_succ j)).
  - exists (S (S k)).
    rewrite (posS_of_nat k).
    refine (transport int_pos (_ : 1 + of_nat j * of_nat (S (S k)) = _)
              (int_pos_succ_nonneg _ (int_nonneg_mul _ _ (int_nonneg_of_nat' j)
                                        (int_nonneg_of_nat' (S (S k)))))).
    cbn [of_nat]. int_ring.
Qed.

(** * 2. Naturals in the rationals *)

Lemma Q_of_nat_frac (m : nat) : of_nat m = of_frac (Build_Frac (of_nat m) 1 tt).
Proof.
  induction m as [| m IH]; [reflexivity |].
  change (1 + of_nat m = of_frac (Build_Frac (1 + of_nat m) 1 tt)). rewrite IH.
  apply qglue. frac_simpl. int_ring.
Qed.

(** * 3. The Archimedean property *)

Lemma Q_archimedean (q : Q) : merely {m : nat & q < of_nat m}.
Proof.
  revert q. srapply Quotient_ind_hprop. intros [n d p].
  destruct (int_archimedean n d p) as [m H].
  apply tr. exists m. rewrite Q_of_nat_frac.
  change (int_pos_b (of_nat m * d - n * 1) = true). apply int_pos_to_b.
  refine (transport int_pos _ H). int_ring.
Qed.

Lemma Q_archimedean_scaled (d e : Q) : 0 < e -> merely {m : nat & d < of_nat m * e}.
Proof.
  intro pe. refine (Trunc_rec _ (Q_archimedean (d / e))). intros [m H].
  apply tr. exists m.
  refine (transport (fun w => w < of_nat m * e) (_ : d / e * e = d) (Q_mult_lt_r _ _ _ pe H)).
  apply Qeq_paths. field. intro h.
  exact (match Q_lt_irrefl 0 (transport (lt 0) (Qeq_paths _ _ h) pe) with end).
Qed.

Example Q_archimedean_example : merely {m : nat & (1 : Q) < of_nat m}
  := Q_archimedean 1.
