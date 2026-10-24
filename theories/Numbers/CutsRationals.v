(** The rationals inside the Dedekind cuts. A rational [q] is lower for
    a cut exactly when its rational cut lies below the cut, and upper
    exactly when it lies above (the HoTT Book's Lemma 11.2.2); adding a
    rational cut shifts both predicates; and [Q_cut] preserves
    negation, products and the integers, so with CutsRing's
    [Q_cut_plus] it is a ring map. No excluded middle is used.

    Original. The statement of Lemma 11.2.2 is the HoTT Book's (first
    edition, section 11.2.1, p. 379), cited for its statement only; the
    proofs are written fresh, by the route of docs/hints/02-numbers.md.

    Contents:
    1. Rationals below and above a cut
    2. Adding a rational cut
    3. Rational cuts as a ring map
    4. Examples

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsOrderedField, RationalsTactic,
    Linarith, OfInt, QIntervals, Cuts, CutsAdd, CutsBox, CutsMult,
    CutsSep, CutsOrder, CutsRing, Hierarchy Operations, Notations,
    OrderedRing; HoTT Basics, Types, Truncations, Spaces.Int.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Int Rationals RationalsOrderedField RationalsTactic Linarith
  OfInt QIntervals Cuts CutsAdd CutsBox CutsMult CutsSep CutsOrder CutsRing.
Local Open Scope hierarchy_scope.

(** * 1. Rationals below and above a cut *)

(** The HoTT Book's Lemma 11.2.2. *)
Lemma lower_iff_Q_cut_lt (x : Cut) (q : Q) : lower x q <-> cut_lt (Q_cut q) x.
Proof.
  split.
  - intro l. exact (fst (cut_lower_rounded x q) l).
  - intro h. refine (Trunc_rec _ h). intros [r [p l]]. exact (lower_down x q r p l).
Qed.

Lemma upper_iff_lt_Q_cut (x : Cut) (q : Q) : upper x q <-> cut_lt x (Q_cut q).
Proof.
  split.
  - intro u. refine (Trunc_functor (-1) _ (fst (cut_upper_rounded x q) u)).
    intros [r [p u']]. exact (r; (u', p)).
  - intro h. refine (Trunc_rec _ h). intros [r [u p]]. exact (upper_up x r q p u).
Qed.

(** * 2. Adding a rational cut *)

Lemma lower_plus_Q_cut (x : Cut) (e q : Q)
  : lower (cut_plus x (Q_cut e)) q <-> lower x (q - e).
Proof.
  split.
  - intro h. refine (Trunc_rec _ h). intros [r [s [[lr ls] p]]].
    change (s < e) in ls. destruct p^. refine (lower_down x _ r _ lr). linarith.
  - intro l. refine (Trunc_rec _ (fst (cut_lower_rounded x (q - e)) l)). intros [r [p lr]].
    refine (transport (sumset (lower x) (lower (Q_cut e))) (_ : r + (q - r) = q)
              (sumset_in _ _ r (q - r) lr _)).
    + q_ring.
    + change (q - r < e). linarith.
Qed.

Lemma upper_plus_Q_cut (x : Cut) (e q : Q)
  : upper (cut_plus x (Q_cut e)) q <-> upper x (q - e).
Proof.
  split.
  - intro h. refine (Trunc_rec _ h). intros [r [s [[ur us] p]]].
    change (e < s) in us. destruct p^. refine (upper_up x r _ _ ur). linarith.
  - intro u. refine (Trunc_rec _ (fst (cut_upper_rounded x (q - e)) u)). intros [r [p ur]].
    refine (transport (sumset (upper x) (upper (Q_cut e))) (_ : r + (q - r) = q)
              (sumset_in _ _ r (q - r) ur _)).
    + q_ring.
    + change (e < q - r). linarith.
Qed.

(** * 3. Rational cuts as a ring map *)

Section RingMap.

  Context `{Univalence}.

  Lemma Q_cut_neg (q : Q) : Q_cut (- q) = cut_neg (Q_cut q).
  Proof.
    apply path_cut; intro s; split; cbn; intro p; linarith.
  Qed.

  (** A product lies between the corner products of any box around its
      factors, so it is neither above nor below all of them. *)
  Lemma Q_cut_mult (a b : Q) : Q_cut (a * b) = cut_mult (Q_cut a) (Q_cut b).
  Proof.
    apply cut_eq_sep.
    - intros q l u. change (q < a * b) in l. refine (Trunc_rec _ u). intros [B g].
      destruct B as [a0 b0 c0 d0 la ub lc ud]; cbn in g.
      change (a0 < a) in la. change (a < b0) in ub.
      change (c0 < b) in lc. change (b < d0) in ud.
      destruct g as [[g1 g2] [g3 g4]].
      destruct (corner_above a0 b0 c0 d0 a b ltac:(linarith) ltac:(linarith)
                  ltac:(linarith) ltac:(linarith)) as [[h | h] | [h | h]]; linarith.
    - intros q l u. change (a * b < q) in u. refine (Trunc_rec _ l). intros [B g].
      destruct B as [a0 b0 c0 d0 la ub lc ud]; cbn in g.
      change (a0 < a) in la. change (a < b0) in ub.
      change (c0 < b) in lc. change (b < d0) in ud.
      destruct g as [[g1 g2] [g3 g4]].
      destruct (corner_below a0 b0 c0 d0 a b ltac:(linarith) ltac:(linarith)
                  ltac:(linarith) ltac:(linarith)) as [[h | h] | [h | h]]; linarith.
  Qed.

  Lemma of_int_cut (n : Int) : of_int (A := Cut) n = Q_cut (of_int n).
  Proof.
    destruct n as [n | | n].
    - change (cut_neg (of_nat (A := Cut) (S n)) = Q_cut (- of_nat (S n))).
      rewrite of_nat_cut. exact (Q_cut_neg _)^.
    - reflexivity.
    - exact (of_nat_cut (S n)).
  Qed.

End RingMap.

(** * 4. Examples *)

(** Two is upper for the cut of one, so the cut of one lies below it. *)
Example Q_cut_one_below_two : cut_lt (Q_cut 1) (Q_cut 2)
  := fst (upper_iff_lt_Q_cut (Q_cut 1) 2) idpath.

(** Shifting the cut of zero by one puts [1/2] below it. *)
Example lower_plus_Q_cut_half : lower (cut_plus (Q_cut 0) (Q_cut 1)) (1 / 2).
Proof. apply (snd (lower_plus_Q_cut _ _ _)). change (1 / 2 - 1 < 0). linarith. Qed.
