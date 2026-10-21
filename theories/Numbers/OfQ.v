(** The rationals in any ordered field: [of_Q] sends the class of a
    fraction [n / d] to [of_int n / of_int d], well defined because a
    positive denominator goes to a nonzero element; it preserves zero,
    one, addition, negation, multiplication and inverses, and agrees with
    [of_int] and [of_nat]. The order is OfQOrder.v.

    Original. The statement list is Coq-HoTT
    Classes.interfaces.rationals (RationalsToField and its
    SemiRingPreserving instance) and Mathlib's Rat.cast with
    [Rat.cast_add], [Rat.cast_mul], [Rat.cast_intCast]. The identities
    in the field are chains of its laws, not a registered field theory,
    so the whole file is universe polymorphic.

    Contents:
    1. Fraction identities in a decidable field
    2. [of_Q]
    3. The ring-map laws
    4. Agreement with [of_int] and [of_nat]

    Layer: Numbers.
    Dependencies: Int, IntOrder, IntRing, Rationals, RationalsRing,
    RationalsField, OfInt, Hierarchy Operations, Notations, Orders,
    Monoid, Ring, Field, DecField, OrderedRing, OrderedField, HoTT
    Basics, Types, Truncations, Colimits.Quotient, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field DecField.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Int IntOrder IntRing Rationals RationalsRing.
From Quince.Numbers Require Import RationalsField OfInt.
Local Open Scope hierarchy_scope.

(** * 1. Fraction identities in a decidable field *)

(** The identities [of_Q] needs, over any decidable field, each a
    chain of the field's laws. They were [dec_field] calls until
    2026-10-21; registering the field's theory needs a monomorphic
    section, whose fixed universe reached every field [of_Q] was used
    at. *)
Section FractionIdentities.

  Context {F : Type} `{IsDecField F}.

  Lemma frac_interchange (x y z w : F) : (x * y) * (z * w) = (x * z) * (y * w).
  Proof.
    refine ((sg_assoc (op := mult) _ _ _)^ @ ap (mult x) _ @ sg_assoc (op := mult) _ _ _).
    exact (sg_assoc (op := mult) _ _ _ @ ap (fun u => u * w) (cring_mult_comm y z)
           @ (sg_assoc (op := mult) _ _ _)^).
  Qed.

  Lemma frac_cancel (a b d : F) (hd : d <> 0) : (a * d) * (/ b * / d) = a / b.
  Proof.
    exact (frac_interchange _ _ _ _ @ ap (mult (a / b)) (decfield_mult_inv d hd)
           @ monoid_unit_r (op := mult) _).
  Qed.

  Lemma frac_inv_mult (b d : F) (hb : b <> 0) (hd : d <> 0) : / (b * d) = / b * / d.
  Proof.
    refine (decfield_inv_unique _ _ _).
    exact (frac_interchange _ _ _ _ @ ap011 mult (decfield_inv_l b hb) (decfield_inv_l d hd)
           @ monoid_unit_r (op := mult) _).
  Qed.

  Lemma div_cross (a b c d : F) (hb : b <> 0) (hd : d <> 0) (e : a * d = c * b)
    : a / b = c / d.
  Proof.
    refine (decfield_div_unique d c (a / b) hd _).
    exact (sg_assoc (op := mult) d a (/ b) @ ap (fun w => w * / b) (cring_mult_comm d a @ e)
           @ (sg_assoc (op := mult) c b (/ b))^ @ ap (mult c) (decfield_mult_inv b hb)
           @ monoid_unit_r (op := mult) c).
  Qed.

  Lemma div_one (a : F) : a / 1 = a.
  Proof. exact (ap (mult a) decfield_inv_one @ monoid_unit_r (op := mult) a). Qed.

  Lemma zero_div (b : F) : 0 / b = 0.
  Proof. exact (ring_mult_0_l _). Qed.

  Lemma div_plus_div (a b c d : F) (hb : b <> 0) (hd : d <> 0)
    : (a * d + c * b) / (b * d) = a / b + c / d.
  Proof.
    refine (ap (mult _) (frac_inv_mult b d hb hd) @ ring_distr_r _ _ _ @ _).
    refine (ap011 plus (frac_cancel a b d hd) _).
    exact (ap (mult (c * b)) (cring_mult_comm _ _) @ frac_cancel c d b hb).
  Qed.

  Lemma div_mult_div (a b c d : F) (hb : b <> 0) (hd : d <> 0)
    : (a * c) / (b * d) = (a / b) * (c / d).
  Proof. exact (ap (mult (a * c)) (frac_inv_mult b d hb hd) @ frac_interchange _ _ _ _). Qed.

  Lemma neg_div (a b : F) : (- a) / b = - (a / b).
  Proof. exact (ring_neg_mult_l _ _). Qed.

  Lemma div_sub_div (a b c d : F) (hb : b <> 0) (hd : d <> 0)
    : c / d - a / b = (c * b - a * d) * (/ b * / d).
  Proof.
    refine (_ @ (ring_distr_r _ _ _)^).
    refine (ap011 plus _ _).
    - exact ((frac_cancel c d b hb)^ @ ap (mult (c * b)) (cring_mult_comm _ _)).
    - exact (ap neg (frac_cancel a b d hd)^ @ (ring_neg_mult_l _ _)^).
  Qed.

  (** The right inverse of an element is its [/]. *)
  Lemma inv_of_mult_one (a b : F) (e : a * b = 1) : b = / a.
  Proof. exact (decfield_inv_unique a b (cring_mult_comm _ _ @ e))^. Qed.

End FractionIdentities.

(** * 2. The rationals in an ordered field *)

Section OfQ.

  Context {F : Type} `{IsOrderedField F}.

  #[local] Instance decidablepaths_F : DecidablePaths F := ordered_field_decidable_paths.

  Lemma of_int_den_ne_zero (q : Frac) : of_int (A := F) (frac_den q) <> 0.
  Proof.
    intro e. exact (ne_of_lt _ _ (of_int_pos _ (frac_den_pos q)) e^).
  Qed.

  Definition frac_to_field (q : Frac) : F := of_int (frac_num q) / of_int (frac_den q).

  Lemma frac_to_field_respect (q r : Frac) (e : frac_eq q r)
    : frac_to_field q = frac_to_field r.
  Proof.
    apply div_cross; try apply of_int_den_ne_zero.
    exact ((of_int_mul _ _)^ @ ap of_int e @ of_int_mul _ _).
  Qed.

  Definition of_Q : Q -> F := Quotient_rec frac_eq F frac_to_field frac_to_field_respect.

  Definition of_Q_frac (n d : Int) (p : int_pos d)
    : of_Q (frac n d p) = of_int n / of_int d := idpath.

  (** * 3. The ring-map laws *)

  Lemma of_Q_zero : of_Q 0 = 0.
  Proof. exact (zero_div _). Qed.

  Lemma of_Q_one : of_Q 1 = 1.
  Proof. exact (ap (fun w : F => w / w) of_int_one @ div_one one). Qed.

  Lemma of_Q_plus : forall x y : Q, of_Q (x + y) = of_Q x + of_Q y.
  Proof.
    srapply Quotient_ind2_hprop; intros q r.
    change (frac_to_field (frac_plus q r) = frac_to_field q + frac_to_field r).
    unfold frac_to_field; cbn [frac_num frac_den frac_plus].
    rewrite of_int_add, !of_int_mul.
    exact (div_plus_div _ _ _ _ (of_int_den_ne_zero q) (of_int_den_ne_zero r)).
  Qed.

  Lemma of_Q_mult : forall x y : Q, of_Q (x * y) = of_Q x * of_Q y.
  Proof.
    srapply Quotient_ind2_hprop; intros q r.
    change (frac_to_field (frac_mult q r) = frac_to_field q * frac_to_field r).
    unfold frac_to_field; cbn [frac_num frac_den frac_mult].
    rewrite !of_int_mul.
    exact (div_mult_div _ _ _ _ (of_int_den_ne_zero q) (of_int_den_ne_zero r)).
  Qed.

  Lemma of_Q_neg : forall x : Q, of_Q (- x) = - of_Q x.
  Proof.
    srapply Quotient_ind_hprop; intro q.
    change (frac_to_field (frac_neg q) = - frac_to_field q).
    unfold frac_to_field; cbn [frac_num frac_den frac_neg].
    rewrite of_int_neg. exact (neg_div _ _).
  Qed.

  Lemma of_Q_sub (x y : Q) : of_Q (x - y) = of_Q x - of_Q y.
  Proof. exact (of_Q_plus x (- y) @ ap (plus _) (of_Q_neg y)). Qed.

  Lemma of_Q_inv (x : Q) : of_Q (/ x) = / of_Q x.
  Proof.
    destruct (Q_eq_or_eqb_false x 0) as [e | ne].
    - destruct e^.
      exact (ap of_Q decfield_inv_0 @ of_Q_zero @ decfield_inv_0^ @ ap inv of_Q_zero^).
    - assert (nx : x <> 0) by exact (fun e => true_ne_false ((Q_eqb_paths e)^ @ ne)).
      apply inv_of_mult_one.
      exact ((of_Q_mult _ _)^ @ ap of_Q (Q_mult_inv x nx) @ of_Q_one).
  Qed.

  (** * 4. Agreement with [of_int] and [of_nat] *)

  Lemma of_Q_frac_one (n : Int) : of_Q (frac n 1 tt) = of_int n.
  Proof. exact (ap (fun w => of_int n / w) of_int_one @ div_one _). Qed.

End OfQ.

(** The integers in [Q] are the fractions over one. *)
Local Definition int_succ_plus (x : Int) : int_succ x = 1 + x := idpath.
Local Definition int_pred_plus (x : Int) : int_pred x = neg 1 + x := idpath.

Lemma Q_of_int_frac (z : Int) : of_int (A := Q) z = frac z 1 tt.
Proof.
  induction z as [| n IH | n IH].
  - reflexivity.
  - refine (of_int_succ _ @ ap (plus one) IH @ _).
    apply qglue. frac_simpl. rewrite (int_succ_plus n). int_ring.
  - refine (of_int_pred _ @ ap (plus (neg one)) IH @ _).
    apply qglue. frac_simpl. rewrite (int_pred_plus (int_neg n)). int_ring.
Qed.

Section Agreement.

  Context {F : Type} `{IsOrderedField F}.

  Lemma of_Q_of_int (z : Int) : of_Q (F := F) (of_int z) = of_int z.
  Proof. exact (ap of_Q (Q_of_int_frac z) @ of_Q_frac_one z). Qed.

  Lemma of_Q_of_nat (n : nat) : of_Q (F := F) (of_nat n) = of_nat n.
  Proof.
    refine (ap of_Q (of_int_of_nat (A := Q) n)^ @ _).
    exact (of_Q_of_int _ @ of_int_of_nat n).
  Qed.

End Agreement.
