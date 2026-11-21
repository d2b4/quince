(** The multiplicative laws of the positive binary numbers:
    multiplication has unit [1], is commutative and associative,
    distributes over addition, and meets the successor on either side.

    Re-proved from Coq-HoTT Spaces.Pos.Spec (lines 157–168 and 209–275)
    onto the Quince tower, with upstream's proofs. Differences:
    upstream's [mul_xO_r] and [mul_xI_r] are [pos_mul_x0_r] and
    [pos_mul_x1_r], named after the constructors [x0] and [x1]. The
    additive laws are Numbers/PosLaws.

    Contents:
    1. One is neutral
    2. Commutativity, distributivity and associativity

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Spaces.Pos.Spec (lines 157–168,
    209–275); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 68 upstream
    lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.Overture Basics.Tactics.
From Quince.Numbers Require Import Pos PosOps PosLaws.

Local Set Universe Minimization ToSet.
Local Open Scope positive_scope.

(** * 1. One is neutral *)

(** ** One is neutral for multiplication *)

Lemma pos_mul_1_l p : 1 * p = p.
Proof.
  reflexivity.
Qed.

Lemma pos_mul_1_r p : p * 1 = p.
Proof.
  induction p; cbn; trivial; by apply ap.
Qed.

(** * 2. Commutativity, distributivity and associativity *)

(** ** Right reduction properties for multiplication *)
Lemma pos_mul_x0_r p q : p * q~0 = (p * q)~0.
Proof.
  induction p; simpl; f_ap; f_ap; trivial.
Qed.

Lemma pos_mul_x1_r p q : p * q~1 = p + (p * q)~0.
Proof.
  induction p; simpl; trivial; f_ap.
  rewrite IHp.
  rewrite pos_add_assoc.
  rewrite (pos_add_comm q p).
  symmetry.
  apply pos_add_assoc.
Qed.

(** ** Commutativity of multiplication *)
Lemma pos_mul_comm p q : p * q = q * p.
Proof.
  induction q; simpl.
  1: apply pos_mul_1_r.
  + rewrite pos_mul_x0_r.
    f_ap.
  + rewrite pos_mul_x1_r.
    f_ap; f_ap.
Qed.

(** ** Distributivity of addition over multiplication *)
Theorem pos_mul_add_distr_l p q r :
  p * (q + r) = p * q + p * r.
Proof.
  induction p; cbn; [reflexivity | f_ap | ].
  rewrite IHp.
  set (m:=(p*q)~0).
  set (n:=(p*r)~0).
  change ((p*q+p*r)~0) with (m+n).
  rewrite 2 pos_add_assoc; f_ap.
  rewrite <- 2 pos_add_assoc; f_ap.
  apply pos_add_comm.
Qed.

Theorem pos_mul_add_distr_r p q r :
  (p + q) * r = p * r + q * r.
Proof.
  rewrite 3 (pos_mul_comm _ r); apply pos_mul_add_distr_l.
Qed.

(** ** Associativity of multiplication *)
Theorem pos_mul_assoc p q r : p * (q * r) = p * q * r.
Proof.
  induction p; simpl; rewrite ?IHp; trivial.
  by rewrite pos_mul_add_distr_r.
Qed.

(** ** [pos_succ] and [pos_mul] *)

Lemma pos_mul_succ_l p q
  : (pos_succ p) * q = p * q + q.
Proof.
  by rewrite <- pos_add_1_r, pos_mul_add_distr_r, pos_mul_1_l.
Qed.

Lemma pos_mul_succ_r p q
  : p * (pos_succ q) = p + p * q.
Proof.
  by rewrite <- pos_add_1_l, pos_mul_add_distr_l, pos_mul_1_r.
Qed.
