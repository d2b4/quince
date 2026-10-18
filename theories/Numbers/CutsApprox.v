(** Approximation of a Dedekind cut: for every positive rational [e],
    merely some [c] is a lower bound of the cut and [c + e] an upper
    bound. Starting from a lower bound [a] and an upper bound below
    [a + n δ], locatedness at [a + δ] and [a + 2 δ] either finishes or
    moves [a] up by [δ]; induction on [n] and the Archimedean property
    of the rationals give the result. With it, translation lemmas on
    the rational order used by the operations on cuts.

    Original. The statement is the HoTT Book's approximation lemma for
    Dedekind cuts (section 11.2), cited for its statement only; the
    proof is written fresh.

    Contents:
    1. Order lemmas on the rationals
    2. Stepping along a cut
    3. Approximation

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic,
    RationalsArchimedean, Cuts, Hierarchy Operations, Notations,
    OrderedRing; HoTT Basics, Types, Truncations; Stdlib Setoid,
    Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic RationalsArchimedean Cuts.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Order lemmas on the rationals *)

Lemma Q_lt_rewrite_l {x x' y : Q} : x = x' -> x < y -> x' < y.
Proof. intros []. exact idmap. Qed.

Lemma Q_lt_rewrite_r {x y y' : Q} : y = y' -> x < y -> x < y'.
Proof. intros []. exact idmap. Qed.

Lemma Q_lt_add_pos (r d : Q) : 0 < d -> r < r + d.
Proof.
  intro p. exact (Q_lt_rewrite_l (Q_plus_0_r r) (strict_ordered_ring_plus_lt_l r 0 d p)).
Qed.

Lemma Q_sub_pos_lt (r d : Q) : 0 < d -> r - d < r.
Proof.
  intro p. refine (Q_lt_rewrite_r (_ : r - d + d = r) (Q_lt_add_pos _ d p)). q_ring.
Qed.

Lemma Q_lt_sub_pos (q q' : Q) : q < q' -> 0 < q' - q.
Proof.
  intro p. refine (Q_lt_rewrite_l (_ : q - q = 0) (strict_ordered_ring_plus_lt_r q q' (- q) p)).
  q_ring.
Qed.

Lemma Q_plus_lt_compat (a b c d : Q) : a < b -> c < d -> a + c < b + d.
Proof.
  intros p p'.
  exact (Q_lt_trans _ _ _ (strict_ordered_ring_plus_lt_r a b c p)
           (strict_ordered_ring_plus_lt_l b c d p')).
Qed.

Lemma Q_half_of_pos (e : Q) : 0 < e -> 0 < e / Q_two.
Proof. intro p. exact (strict_ordered_ring_mult_pos e (/ Q_two) p Q_half_pos). Qed.

Lemma Q_halves (e : Q) : e / Q_two + e / Q_two = e.
Proof. unfold Q_two. apply Qeq_paths. field. exact Q_two_Qneq. Qed.

(** * 2. Stepping along a cut *)

Lemma cut_step (x : Cut) (d : Q) (pd : 0 < d) (n : nat)
  : forall a : Q, lower x a -> upper x (a + of_nat n * d)
    -> merely {c : Q & prod (lower x c) (upper x (c + d + d))}.
Proof.
  induction n as [| n IH]; intros a l u.
  - refine (Empty_rec (cut_disjoint x a l _)).
    refine (transport (upper x) (_ : a + of_nat O * d = a) u). cbn [of_nat]. q_ring.
  - refine (Trunc_rec _ (cut_located x (a + d) (a + d + d) (Q_lt_add_pos _ d pd))).
    intros [l' | u'].
    + refine (IH (a + d) l' (transport (upper x) _ u)).
      change (a + (1 + of_nat n) * d = a + d + of_nat n * d). q_ring.
    + apply tr. exists a. exact (l, u').
Qed.

(** * 3. Approximation *)

Theorem cut_approx (x : Cut) (e : Q) : 0 < e -> merely {c : Q & prod (lower x c) (upper x (c + e))}.
Proof.
  intro pe. pose proof (Q_half_of_pos e pe) as pd.
  refine (Trunc_rec _ (cut_lower_inhabited x)). intros [a l].
  refine (Trunc_rec _ (cut_upper_inhabited x)). intros [b u].
  refine (Trunc_rec _ (Q_archimedean_scaled (b - a) (e / Q_two) pd)). intros [n H].
  refine (Trunc_functor (-1) (fun c => _) (cut_step x (e / Q_two) pd n a l _)).
  - destruct c as [c [lc uc]]. exists c. refine (lc, transport (upper x) _ uc).
    refine (ap (plus c) (Q_halves e)^ @ _)^. q_ring.
  - refine (upper_up x b _ _ u).
    refine (Q_lt_rewrite_l (_ : b - a + a = b) (Q_lt_rewrite_r (_ : of_nat n * (e / Q_two) + a = _)
              (strict_ordered_ring_plus_lt_r _ _ a H))); q_ring.
Qed.

Example cut_approx_Q_cut (q : Q) : merely {c : Q & prod (lower (Q_cut q) c) (upper (Q_cut q) (c + 1))}
  := cut_approx (Q_cut q) 1 idpath.
