(** The additive group of Dedekind cuts: addition is commutative and
    associative, the cut of 0 is its unit, and negation gives inverses.
    Each law is a [path_cut] between predicates that are logically
    equivalent; commutativity and associativity hold already for sums
    of arbitrary predicates, the unit law uses roundedness, and the
    inverse law uses the approximation lemma.

    Original. The statements are those of the HoTT Book's section 11.2
    for the additive structure, cited for their statements only; the
    proofs are written fresh.

    Contents:
    1. Sums of predicates commute and associate
    2. Commutativity and associativity of addition
    3. The unit
    4. Inverses

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsMinMax,
    RationalsTactic, Cuts, CutsApprox, CutsAdd, Hierarchy Operations,
    Notations, OrderedRing; HoTT Basics, Types, Truncations; Stdlib
    Setoid, Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsMinMax Cuts CutsApprox CutsAdd.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Sums of predicates commute and associate *)

Lemma sumset_comm (A B : Q -> HProp) (q : Q) : sumset A B q -> sumset B A q.
Proof.
  intro h. refine (Trunc_rec _ h). intros [r [s [[a b] e]]].
  refine (transport (sumset B A) (_ : s + r = q) (sumset_in _ _ _ _ b a)).
  rewrite e. q_ring.
Qed.

Lemma sumset_assoc_l (A B C : Q -> HProp) (q : Q)
  : sumset A (sumset B C) q -> sumset (sumset A B) C q.
Proof.
  intro h. refine (Trunc_rec _ h). intros [r [t [[a h'] e]]].
  refine (Trunc_rec _ h'). intros [s [u [[b c] e']]].
  refine (transport (sumset (sumset A B) C) (_ : r + s + u = q)
            (sumset_in _ _ _ _ (sumset_in _ _ _ _ a b) c)).
  rewrite e, e'. q_ring.
Qed.

Lemma sumset_assoc_r (A B C : Q -> HProp) (q : Q)
  : sumset (sumset A B) C q -> sumset A (sumset B C) q.
Proof.
  intro h. refine (Trunc_rec _ h). intros [t [u [[h' c] e]]].
  refine (Trunc_rec _ h'). intros [r [s [[a b] e']]].
  refine (transport (sumset A (sumset B C)) (_ : r + (s + u) = q)
            (sumset_in _ _ _ _ a (sumset_in _ _ _ _ b c))).
  rewrite e, e'. q_ring.
Qed.

Section Laws.

  Context `{Univalence}.

  (** * 2. Commutativity and associativity of addition *)

  Theorem cut_plus_comm (x y : Cut) : cut_plus x y = cut_plus y x.
  Proof.
    apply path_cut; intro q; split; apply sumset_comm.
  Qed.

  Theorem cut_plus_assoc (x y z : Cut)
    : cut_plus x (cut_plus y z) = cut_plus (cut_plus x y) z.
  Proof.
    apply path_cut; intro q; split; first [apply sumset_assoc_l | apply sumset_assoc_r].
  Qed.

  (** * 3. The unit *)

  Theorem cut_plus_zero_r (x : Cut) : cut_plus x cut_zero = x.
  Proof.
    apply path_cut; intro q; split.
    - intro h. refine (Trunc_rec _ h). intros [r [s [[l p] e]]].
      change (s < 0) in p. refine (lower_down x q r _ l).
      refine (Q_lt_rewrite_l e^ (Q_lt_rewrite_r (Q_plus_0_r r)
                (strict_ordered_ring_plus_lt_l r s 0 p))).
    - intro l. refine (Trunc_rec _ (fst (cut_lower_rounded x q) l)). intros [r [p l']].
      refine (transport (sumset (lower x) (lower cut_zero)) (_ : r + (q - r) = q)
                (sumset_in _ _ _ _ l' _)); [q_ring |].
      exact (Q_lt_rewrite_r (Q_plus_neg_r r) (strict_ordered_ring_plus_lt_r q r (- r) p)).
    - intro h. refine (Trunc_rec _ h). intros [a [s [[u p] e]]].
      change (0 < s) in p. refine (upper_up x a q _ u).
      exact (Q_lt_rewrite_r e^ (Q_lt_add_pos a s p)).
    - intro u. refine (Trunc_rec _ (fst (cut_upper_rounded x q) u)). intros [a [p u']].
      refine (transport (sumset (upper x) (upper cut_zero)) (_ : a + (q - a) = q)
                (sumset_in _ _ _ _ u' (Q_lt_sub_pos a q p))). q_ring.
  Qed.

  (** * 4. Inverses *)

  Theorem cut_plus_neg_r (x : Cut) : cut_plus x (cut_neg x) = cut_zero.
  Proof.
    apply path_cut; intro q; split.
    - intro h. refine (Trunc_rec _ h). intros [r [s [[l u] e]]].
      change (q < 0).
      refine (Q_lt_rewrite_l e^ (Q_lt_rewrite_r (_ : - s + s = 0)
                (strict_ordered_ring_plus_lt_r r (- s) s (lower_lt_upper x _ _ l u)))).
      q_ring.
    - intro p. change (q < 0) in p.
      assert (n0 : - (0 : Q) = 0) by q_ring.
      pose proof (Q_lt_rewrite_l n0 (Q_neg_lt q 0 p)) as pe.
      refine (Trunc_rec _ (cut_approx x (- q) pe)). intros [c [l u]].
      refine (transport (sumset (lower x) (lower (cut_neg x))) (_ : c + - (c + - q) = q)
                (sumset_in (lower x) (lower (cut_neg x)) c (- (c + - q)) l
                   (transport (upper x) (_ : c + - q = - - (c + - q)) u))); q_ring.
    - intro h. refine (Trunc_rec _ h). intros [a [b [[u l] e]]].
      change (0 < q).
      refine (Q_lt_rewrite_r e^ (Q_lt_rewrite_l (_ : - b + b = 0)
                (strict_ordered_ring_plus_lt_r (- b) a b (lower_lt_upper x _ _ l u)))).
      q_ring.
    - intro p. change (0 < q) in p.
      refine (Trunc_rec _ (cut_approx x q p)). intros [c [l u]].
      refine (transport (sumset (upper x) (upper (cut_neg x))) (_ : c + q + - c = q)
                (sumset_in (upper x) (upper (cut_neg x)) (c + q) (- c) u
                   (transport (lower x) (_ : c = - - c) l))); q_ring.
  Qed.

  Theorem cut_plus_zero_l (x : Cut) : cut_plus cut_zero x = x.
  Proof. exact (cut_plus_comm _ _ @ cut_plus_zero_r x). Qed.

  Theorem cut_plus_neg_l (x : Cut) : cut_plus (cut_neg x) x = cut_zero.
  Proof. exact (cut_plus_comm _ _ @ cut_plus_neg_r x). Qed.

End Laws.
