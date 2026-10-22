(** The rationals in any constructive ordered field. [cof_of_Q] sends
    the class of a fraction [n / d] to [of_int n * recip (of_int d) _], as
    [of_Q] of OfQ.v does in an ordered field with decidable
    trichotomy; here a positive denominator goes to a positive element,
    so to one apart from zero, and the quotients of cross-equal
    fractions agree by [field_equal_quotients]. The map preserves zero,
    one, addition, negation, subtraction and multiplication, sends
    positive rationals to positive elements, and only those, and
    preserves and reflects [<] and preserves [≤].
    On an ordered field with decidable trichotomy, made constructive by
    [isconstructiveorderedfield_decidable], it is [of_Q].

    Original. HoTT Book (first edition, current online build) section
    11.2, the paragraph before Theorem 11.2.8 ("Every such field has a
    canonical embedding Q → F"), statement only; the statement list is
    OfQ.v's and OfQOrder.v's. No ring tactic works without decidable
    paths, so the field identities are proved by rewriting.

    Contents:
    1. Positive integers in a pseudo-ordered ring
    2. Quotients in a constructive field
    3. [cof_of_Q] and the ring-map laws
    4. Order
    5. Agreement with [of_Q]; the rationals

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsMinMax,
    RationalsConstructive, IntSign, OfInt, OfQ, OfQOrder; Hierarchy
    Operations, Notations, Orders, Apartness, Monoid, Ring, ApartRing,
    Field, ConstructiveField, PseudoOrder, PseudoOrderedRing,
    ConstructiveOrderedField, OrderedRing, OrderedField,
    DecidablePseudoOrder; HoTT Basics, Types, Truncations,
    Colimits.Quotient, Spaces.Int.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Orders Apartness Monoid Ring ApartRing
  Field ConstructiveField PseudoOrder PseudoOrderedRing ConstructiveOrderedField OrderedRing
  OrderedField DecidablePseudoOrder.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField
  IntSign OfInt OfQ OfQOrder RationalsMinMax RationalsConstructive.
Local Open Scope hierarchy_scope.

(** * 1. Positive integers in a pseudo-ordered ring *)

Section PositiveIntegers.

  Context {A : Type} `{IsPseudoOrderedRing A}.

  Lemma pseudo_plus_pos (x y : A) (p : 0 < x) (q : 0 < y) : 0 < x + y.
  Proof.
    refine (transitivity p _).
    refine (transport (fun w => w < x + y) (monoid_unit_r (op := plus) x) _).
    exact (pseudo_ordered_ring_plus_lt_l x 0 y q).
  Qed.

  Lemma pseudo_of_nat_pos (h : (1 : A) ≶ 0) (n : nat) : (0 : A) < of_nat (S n).
  Proof.
    induction n as [| n IH].
    - exact (transport (fun w => 0 < w) (monoid_unit_r (op := plus) (one : A))^
                 (pseudo_zero_lt_one h)).
    - exact (pseudo_plus_pos 1 _ (pseudo_zero_lt_one h) IH).
  Qed.

  Lemma pseudo_of_int_pos (h : (1 : A) ≶ 0) (x : Int) (p : int_pos x) : (0 : A) < of_int x.
  Proof.
    destruct (int_pos_to_nat x p) as [n e]. destruct e. exact (pseudo_of_nat_pos h n).
  Qed.

End PositiveIntegers.

Section CofOfQ.

  Context {F : Type} `{IsConstructiveOrderedField F}.

  (** * 2. Quotients in a constructive field *)

  (** A quotient depends on its numerator and denominator, not on the
      proof that the denominator is apart from zero. *)
  Lemma cof_div_path (a a' b b' : F) (hb : b ≶ 0) (hb' : b' ≶ 0) (p : a = a') (q : b = b')
    : a * recip b hb = a' * recip b' hb'.
  Proof. exact (ap011 mult p (field_recip_path b b' hb hb' q)). Qed.

  Lemma cof_div_mult_div (a b c d : F) (hb : b ≶ 0) (hd : d ≶ 0) (hbd : b * d ≶ 0)
    : (a * recip b hb) * (c * recip d hd) = (a * c) * recip (b * d) hbd.
  Proof.
    exact (mult_interchange _ _ _ _ @ ap (mult (a * c)) (field_recip_mult b d hb hd hbd)^).
  Qed.

  Lemma cof_div_scale (a b d : F) (hb : b ≶ 0) (hd : d ≶ 0) (hbd : b * d ≶ 0)
    : a * recip b hb = (a * d) * recip (b * d) hbd.
  Proof.
    refine ((monoid_unit_r (op := mult) _)^ @ ap (mult (a * recip b hb)) (field_recip_r d hd)^ @ _).
    exact (cof_div_mult_div a b d d hb hd hbd).
  Qed.

  Lemma cof_div_plus_div (a b c d : F) (hb : b ≶ 0) (hd : d ≶ 0) (hbd : b * d ≶ 0)
    : a * recip b hb + c * recip d hd = (a * d + c * b) * recip (b * d) hbd.
  Proof.
    refine (ap011 plus (cof_div_scale a b d hb hd hbd)
              (cof_div_scale c d b hd hb (field_mult_apart_zero d b hd hb)) @ _).
    refine (ap (plus _) (cof_div_path _ _ _ _ _ hbd idpath (cring_mult_comm d b)) @ _).
    exact (ring_distr_r _ _ _)^.
  Qed.

  (** * 3. [cof_of_Q] and the ring-map laws *)

  Lemma cof_of_int_den_pos (q : Frac) : (0 : F) < of_int (frac_den q).
  Proof. exact (pseudo_of_int_pos field_nontrivial _ (frac_den_pos q)). Qed.

  Definition cof_of_int_den_apart (q : Frac) : of_int (A := F) (frac_den q) ≶ 0
    := lt_apart_flip _ _ (cof_of_int_den_pos q).

  Definition cof_frac_to_field (q : Frac) : F
    := of_int (frac_num q) * recip (of_int (frac_den q)) (cof_of_int_den_apart q).

  Lemma cof_frac_to_field_respect (q r : Frac) (e : frac_eq q r)
    : cof_frac_to_field q = cof_frac_to_field r.
  Proof.
    apply (snd (field_equal_quotients _ _ _ _
                  (cof_of_int_den_apart q) (cof_of_int_den_apart r))).
    exact ((of_int_mul _ _)^ @ ap of_int e @ of_int_mul _ _).
  Qed.

  Definition cof_of_Q : Q -> F
    := Quotient_rec frac_eq F cof_frac_to_field cof_frac_to_field_respect.

  Definition cof_of_Q_frac (n d : Int) (p : int_pos d)
    : cof_of_Q (frac n d p) = of_int n * recip (of_int d) (cof_of_int_den_apart (Build_Frac n d p))
    := idpath.

  (** The carrier is a set, its apartness being tight, so equations
      between images of rationals are propositions. *)
  Context `{Funext}.

  Lemma cof_of_Q_zero : cof_of_Q 0 = 0.
  Proof. exact (ring_mult_0_l _). Qed.

  Lemma cof_of_Q_one : cof_of_Q 1 = 1.
  Proof.
    exact (cof_div_path _ _ _ _ _ field_nontrivial of_int_one of_int_one
           @ field_recip_r one field_nontrivial).
  Qed.

  Lemma cof_of_Q_plus : forall x y : Q, cof_of_Q (x + y) = cof_of_Q x + cof_of_Q y.
  Proof.
    srapply Quotient_ind2_hprop; intros q r.
    change (cof_frac_to_field (frac_plus q r) = cof_frac_to_field q + cof_frac_to_field r).
    unfold cof_frac_to_field; cbn [frac_num frac_den frac_plus].
    pose (hqr := field_mult_apart_zero _ _ (cof_of_int_den_apart q) (cof_of_int_den_apart r)).
    refine (cof_div_path _ _ _ _ _ hqr _ (of_int_mul _ _) @ _).
    - rewrite of_int_add, !of_int_mul. reflexivity.
    - exact (cof_div_plus_div _ _ _ _ (cof_of_int_den_apart q) (cof_of_int_den_apart r) hqr)^.
  Qed.

  Lemma cof_of_Q_mult : forall x y : Q, cof_of_Q (x * y) = cof_of_Q x * cof_of_Q y.
  Proof.
    srapply Quotient_ind2_hprop; intros q r.
    change (cof_frac_to_field (frac_mult q r) = cof_frac_to_field q * cof_frac_to_field r).
    unfold cof_frac_to_field; cbn [frac_num frac_den frac_mult].
    pose (hqr := field_mult_apart_zero _ _ (cof_of_int_den_apart q) (cof_of_int_den_apart r)).
    refine (cof_div_path _ _ _ _ _ hqr (of_int_mul _ _) (of_int_mul _ _) @ _).
    exact (cof_div_mult_div _ _ _ _ (cof_of_int_den_apart q) (cof_of_int_den_apart r) hqr)^.
  Qed.

  Lemma cof_of_Q_neg : forall x : Q, cof_of_Q (- x) = - cof_of_Q x.
  Proof.
    srapply Quotient_ind_hprop; intro q.
    change (cof_frac_to_field (frac_neg q) = - cof_frac_to_field q).
    unfold cof_frac_to_field; cbn [frac_num frac_den frac_neg].
    refine (cof_div_path _ _ _ _ _ (cof_of_int_den_apart q) (of_int_neg _) idpath @ _).
    exact (ring_neg_mult_l _ _).
  Qed.

  Lemma cof_of_Q_sub (x y : Q) : cof_of_Q (x - y) = cof_of_Q x - cof_of_Q y.
  Proof. exact (cof_of_Q_plus x (- y) @ ap (plus _) (cof_of_Q_neg y)). Qed.

  (** * 4. Order *)

  Lemma cof_of_Q_pos : forall x : Q, 0 < x -> 0 < cof_of_Q x.
  Proof.
    srapply Quotient_ind_hprop; intros q p.
    apply pseudo_ordered_ring_mult_pos.
    - apply (pseudo_of_int_pos field_nontrivial), int_pos_of_b.
      exact (ap int_pos_b (frac_diff_zero_l q)^ @ p).
    - exact (cof_recip_pos _ _ (cof_of_int_den_pos q)).
  Qed.

  Lemma cof_of_Q_lt (x y : Q) (p : x < y) : cof_of_Q x < cof_of_Q y.
  Proof.
    apply (snd (pseudo_lt_minus_pos _ _)).
    refine (transport (fun w => 0 < w) (cof_of_Q_sub y x) _).
    exact (cof_of_Q_pos _ (sub_pos_of_lt x y p)).
  Qed.

  Lemma cof_of_Q_pos_reflect (q : Q) (p : 0 < cof_of_Q q) : 0 < q.
  Proof.
    destruct (Q_trichotomy 0 q) as [[l | e] | g].
    - exact l.
    - destruct e. pose proof (transport (fun w => 0 < w) cof_of_Q_zero p) as n.
      exact (Empty_rec (pseudo_order_antisym _ _ (n, n))).
    - pose proof (transport (fun w => _ < w) cof_of_Q_zero (cof_of_Q_lt _ _ g)) as n.
      exact (Empty_rec (pseudo_order_antisym _ _ (p, n))).
  Qed.

  Lemma cof_of_Q_lt_reflect (x y : Q) (p : cof_of_Q x < cof_of_Q y) : x < y.
  Proof.
    apply lt_of_sub_pos, cof_of_Q_pos_reflect.
    refine (transport (fun w => 0 < w) (cof_of_Q_sub y x)^ _).
    exact (fst (pseudo_lt_minus_pos _ _) p).
  Qed.

  Lemma cof_of_Q_le (x y : Q) (p : x ≤ y) : cof_of_Q x ≤ cof_of_Q y.
  Proof.
    apply not_lt_le_flip. intro q.
    exact (Q_lt_not_le _ _ (cof_of_Q_lt_reflect _ _ q) p).
  Qed.

End CofOfQ.

(** * 5. Agreement with [of_Q] *)

(** On an ordered field with decidable trichotomy, seen as a
    constructive one, [cof_of_Q] is [of_Q]: both send a fraction to the
    same quotient. *)
Lemma cof_of_Q_decidable `{Funext} {F : Type} `{IsOrderedField F} `{DecidablePaths F}
  : forall x : Q,
    @cof_of_Q F _ _ _ _ _ apart_decidable recip_of_inv _ _ dec_min dec_max
      isconstructiveorderedfield_decidable x = of_Q x.
Proof.
  srapply Quotient_ind_hprop. intro q. reflexivity.
Qed.

(** At [Q] the map computes: the fraction [-2 / 3] goes to itself. *)
Example cof_of_Q_Q_neg_two_thirds `{Funext}
  : Q_eqb (@cof_of_Q Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q
             (frac (- (2 : Int)) 3 tt))
      (frac (- (2 : Int)) 3 tt) = true
  := idpath.

(** At [Q] it is the identity. *)
Lemma cof_of_Q_Q `{Funext} (x : Q)
  : @cof_of_Q Q _ _ _ _ _ apart_Q recip_Q _ _ Q_meet Q_join isconstructiveorderedfield_Q x = x.
Proof. exact (cof_of_Q_decidable x @ of_Q_id x). Qed.
