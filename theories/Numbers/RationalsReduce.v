(** Reduced representatives of rationals. The operations of
    Rationals.v do not reduce: the sum of [a / b] and [c / d] is
    [(a d + c b) / (b d)], so denominators multiply at every step, and
    on the unary integers of Numbers/Int a computation that adds and
    scales fractions many times, such as FourierMotzkin.v's
    elimination, grows without bound. [Q_reduce] maps a fraction to its
    quotient by the gcd of numerator and denominator. The candidate is
    computed by [nat] division and kept only when the cross-multiplied
    test [n' d = n d'] passes and [d'] is positive, so its correctness
    needs no lemma about division; otherwise the fraction is kept. As a
    map on [Q] it is the identity, [Q_reduce q = q], so a computation
    may apply it anywhere.

    Original.

    Contents:
    1. Reducing a fraction
    2. Reducing a rational

    Layer: Numbers.
    Dependencies: Int, Rationals, HoTT Basics, Types, Truncations,
    Colimits.Quotient, Spaces.Int, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From HoTT Require Import Spaces.Nat.Core Spaces.Nat.Division.
From Quince.Hierarchy Require Import Operations Notations Orders Ring.
From Quince.Numbers Require Import Int Rationals.
Local Open Scope hierarchy_scope.

(** * 1. Reducing a fraction *)

(** The absolute value of an integer, as a natural number. *)
Definition int_abs_nat (x : Int) : nat
  := match x with negS n => S n | posS n => S n | _ => O end.

(** [x / g] rounded toward zero, with the sign of [x]. *)
Definition int_div_nat (x : Int) (g : nat) : Int
  := match x with
     | negS n => - int_of_nat (nat_div (S n) g)
     | posS n => int_of_nat (nat_div (S n) g)
     | _ => int_of_nat O
     end.

Definition int_pos_dec (x : Int) : Decidable (int_pos x)
  := match x return Decidable (int_pos x) with
     | posS _ => inl tt
     | _ => inr idmap
     end.

Definition frac_gcd (q : Frac) : nat
  := nat_gcd (int_abs_nat (frac_num q)) (int_abs_nat (frac_den q)).

Definition frac_reduce (q : Frac) : Frac
  := let n := int_div_nat (frac_num q) (frac_gcd q) in
     let d := int_div_nat (frac_den q) (frac_gcd q) in
     match dec_paths (n * frac_den q) (frac_num q * d), int_pos_dec d with
     | inl _, inl p => Build_Frac n d p
     | _, _ => q
     end.

Lemma frac_reduce_eq (q : Frac) : frac_eq (frac_reduce q) q.
Proof.
  unfold frac_reduce.
  destruct (dec_paths _ _) as [e | _]; [destruct (int_pos_dec _) as [p | _] |].
  - exact e.
  - reflexivity.
  - reflexivity.
Qed.

Example frac_reduce_six_fourths
  : frac_reduce (Build_Frac (posS 5) (posS 3) tt) = Build_Frac (posS 2) (posS 1) tt
  := idpath.

(** * 2. Reducing a rational *)

Definition Q_reduce : Q -> Q
  := Quotient_rec frac_eq Q (fun q => of_frac (frac_reduce q))
       (fun q r e => qglue (frac_reduce_eq q) @ qglue e @ (qglue (frac_reduce_eq r))^).

Lemma Q_reduce_id (q : Q) : Q_reduce q = q.
Proof.
  revert q. srapply Quotient_ind_hprop. intro q. exact (qglue (frac_reduce_eq q)).
Qed.

Example Q_reduce_six_fourths
  : Q_reduce (frac 6%int 4%int tt) = frac 3%int 2%int tt
  := idpath.
