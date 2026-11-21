(** The rationals as a commutative ring: the ring laws of [Q] by
    quotient induction, each reduced to an integer ring identity, and
    the instances [isabgroup_plus_Q], [iscommutativemonoid_mult_Q] and
    [iscommutativering_Q] on the hierarchy.

    Re-proved from Coq-HoTT Classes.implementations.field_of_fractions
    (the Frac module's ring laws and the FracField module's F_ring)
    onto the Quince tower over Numbers/Rationals. Difference: upstream
    proves each law by rewriting with the ring laws of the base ring;
    here every law is one call of [cring_paths] after quotient induction
    into an hProp, which needs no Funext because [Q] is a set.

    Contents:
    1. The additive laws
    2. The multiplicative and distributive laws
    3. The instances; examples

    Layer: Numbers.

    Provenance: Coq-HoTT; module
    HoTT.Classes.implementations.field_of_fractions (module Frac ring laws,
    FracField `F_ring`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 560
    upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring CRingTactic.
From Quince.Numbers Require Import Int Rationals.
Local Open Scope hierarchy_scope.
Local Set Universe Minimization ToSet.

(** A law on classes is a path between classes, which [qglue] turns
    into a cross-multiplication identity over the integers. *)
Local Ltac q_law := apply qglue; frac_simpl; cring_paths.

(** * 1. The additive laws *)

Lemma Q_plus_assoc : forall x y z : Q, x + (y + z) = (x + y) + z.
Proof. srapply Quotient_ind3_hprop; intros q r s; q_law. Qed.

Lemma Q_plus_comm : forall x y : Q, x + y = y + x.
Proof. srapply Quotient_ind2_hprop; intros q r; q_law. Qed.

Lemma Q_plus_0_l : forall x : Q, 0 + x = x.
Proof. srapply Quotient_ind_hprop; intro q; q_law. Qed.

Lemma Q_plus_0_r : forall x : Q, x + 0 = x.
Proof. srapply Quotient_ind_hprop; intro q; q_law. Qed.

Lemma Q_plus_neg_l : forall x : Q, - x + x = 0.
Proof. srapply Quotient_ind_hprop; intro q; q_law. Qed.

Lemma Q_plus_neg_r : forall x : Q, x - x = 0.
Proof. srapply Quotient_ind_hprop; intro q; q_law. Qed.

(** * 2. The multiplicative and distributive laws *)

Lemma Q_mult_assoc : forall x y z : Q, x * (y * z) = (x * y) * z.
Proof. srapply Quotient_ind3_hprop; intros q r s; q_law. Qed.

Lemma Q_mult_comm : forall x y : Q, x * y = y * x.
Proof. srapply Quotient_ind2_hprop; intros q r; q_law. Qed.

Lemma Q_mult_1_l : forall x : Q, 1 * x = x.
Proof. srapply Quotient_ind_hprop; intro q; q_law. Qed.

Lemma Q_mult_1_r : forall x : Q, x * 1 = x.
Proof. srapply Quotient_ind_hprop; intro q; q_law. Qed.

Lemma Q_distr_l : forall x y z : Q, x * (y + z) = x * y + x * z.
Proof. srapply Quotient_ind3_hprop; intros q r s; q_law. Qed.

Lemma Q_distr_r : forall x y z : Q, (x + y) * z = x * z + y * z.
Proof. srapply Quotient_ind3_hprop; intros q r s; q_law. Qed.

(** * 3. The instances *)

Global Instance isabgroup_plus_Q : IsAbGroup (A := Q) plus zero neg.
Proof.
  constructor.
  - constructor.
    + constructor.
      * constructor.
        { exact _. }
        { exact Q_plus_assoc. }
      * exact Q_plus_0_l.
      * exact Q_plus_0_r.
    + exact Q_plus_neg_l.
    + exact Q_plus_neg_r.
  - exact Q_plus_comm.
Qed.

Global Instance iscommutativemonoid_mult_Q : IsCommutativeMonoid (A := Q) mult one.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * exact Q_mult_assoc.
    + exact Q_mult_1_l.
    + exact Q_mult_1_r.
  - exact Q_mult_comm.
Qed.

Global Instance iscommutativering_Q : IsCommutativeRing Q.
Proof.
  constructor.
  - constructor.
    + exact _.
    + exact (commonoid_monoid (IsCommutativeMonoid := iscommutativemonoid_mult_Q)).
    + exact Q_distr_l.
    + exact Q_distr_r.
  - exact Q_mult_comm.
Qed.

(** The ring lemmas of the hierarchy apply to [Q]. *)
Example Q_mult_0_l (x : Q) : 0 * x = 0 := ring_mult_0_l x.
Example Q_neg_mult (x y : Q) : (- x) * y = - (x * y) := ring_neg_mult_l x y.
Example Q_half_minus_half : frac 1 2 tt - frac 1 2 tt = 0 := Q_plus_neg_r _.
