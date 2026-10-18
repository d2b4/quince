(** Addition and negation of Dedekind cuts. The sum of two predicates
    [A], [B] on the rationals holds at [q] when merely [q = r + s] with
    [A r] and [B s]; the sum of two cuts takes the sums of their lower
    and of their upper predicates. The negation of a cut swaps its
    predicates through [q ↦ - q]. Zero is the rational cut of 0.
    Locatedness of the sum uses the approximation lemma.

    Original. The definitions are the HoTT Book's (section 11.2),
    cited for their statements only; the proofs are written fresh.

    Contents:
    1. Sums of predicates
    2. Addition
    3. Negation and zero

    Layer: Numbers.
    Dependencies: Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, RationalsTactic, Cuts,
    CutsApprox, Hierarchy Operations, Notations, OrderedRing; HoTT
    Basics, Types, Truncations; Stdlib Setoid, Morphisms, Ring, Field.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations OrderedRing.
From Quince.Numbers Require Import Rationals RationalsRing RationalsField RationalsOrder
  RationalsOrderedField RationalsTactic Cuts CutsApprox.
From Stdlib Require Import Setoid Morphisms Ring Field.
Local Open Scope hierarchy_scope.

(** * 1. Sums of predicates *)

Definition sumset (A B : Q -> HProp) (q : Q) : HProp
  := Build_HProp (merely {r : Q & {s : Q & prod (prod (A r) (B s)) (q = r + s)}}).

Lemma sumset_in (A B : Q -> HProp) (r s : Q) : A r -> B s -> sumset A B (r + s).
Proof. intros a b. exact (tr (r; (s; ((a, b), idpath)))). Qed.

Lemma Q_neg_lt (a b : Q) : a < b -> - b < - a.
Proof.
  intro p. refine (Q_lt_rewrite_l (_ : a + (- a - b) = - b)
                     (Q_lt_rewrite_r (_ : b + (- a - b) = - a)
                        (strict_ordered_ring_plus_lt_r a b _ p))); q_ring.
Qed.

(** * 2. Addition *)

Definition cut_plus (x y : Cut) : Cut.
Proof.
  snapply (Build_Cut (sumset (lower x) (lower y)) (sumset (upper x) (upper y))).
  - refine (Trunc_rec _ (cut_lower_inhabited x)). intros [a la].
    refine (Trunc_rec _ (cut_lower_inhabited y)). intros [c lc].
    exact (tr (a + c; sumset_in _ _ _ _ la lc)).
  - refine (Trunc_rec _ (cut_upper_inhabited x)). intros [a ua].
    refine (Trunc_rec _ (cut_upper_inhabited y)). intros [c uc].
    exact (tr (a + c; sumset_in _ _ _ _ ua uc)).
  - intro q. split.
    + intro h. refine (Trunc_rec _ h). intros [r [s [[lr ls] e]]].
      refine (Trunc_rec _ (fst (cut_lower_rounded x r) lr)). intros [r' [p lr']].
      apply tr. exists (r' + s). refine (_, sumset_in _ _ _ _ lr' ls).
      exact (Q_lt_rewrite_l e^ (strict_ordered_ring_plus_lt_r r r' s p)).
    + intro h. refine (Trunc_rec _ h). intros [q' [p h']].
      refine (Trunc_rec _ h'). intros [r [s [[lr ls] e]]].
      pose proof (Q_lt_sub_pos q q' p) as d.
      refine (transport (sumset (lower x) (lower y)) (_ : r - (q' - q) + s = q)
                (sumset_in _ _ _ _ (lower_down x _ r (Q_sub_pos_lt r _ d) lr) ls)).
      rewrite e. q_ring.
  - intro r. split.
    + intro h. refine (Trunc_rec _ h). intros [a [b [[ua ub] e]]].
      refine (Trunc_rec _ (fst (cut_upper_rounded x a) ua)). intros [a' [p ua']].
      apply tr. exists (a' + b). refine (_, sumset_in _ _ _ _ ua' ub).
      exact (Q_lt_rewrite_r e^ (strict_ordered_ring_plus_lt_r a' a b p)).
    + intro h. refine (Trunc_rec _ h). intros [q [p h']].
      refine (Trunc_rec _ h'). intros [a [b [[ua ub] e]]].
      pose proof (Q_lt_sub_pos q r p) as d.
      refine (transport (sumset (upper x) (upper y)) (_ : a + (r - q) + b = r)
                (sumset_in _ _ _ _ (upper_up x a _ (Q_lt_add_pos a _ d) ua) ub)).
      rewrite e. q_ring.
  - intros q hl hu. refine (Trunc_rec _ hl). intros [r [s [[lr ls] e]]].
    refine (Trunc_rec _ hu). intros [a [b [[ua ub] e']]].
    refine (Q_lt_irrefl q (Q_lt_rewrite_l e^ (Q_lt_rewrite_r e'^ _))).
    exact (Q_plus_lt_compat _ _ _ _ (lower_lt_upper x r a lr ua) (lower_lt_upper y s b ls ub)).
  - intros q r p.
    set (e := (r - q) / Q_two).
    pose proof (Q_half_of_pos _ (Q_lt_sub_pos q r p)) as pe.
    assert (Hr : q + e + e = r).
    { transitivity (q + (e + e)); [q_ring |]. unfold e. rewrite Q_halves. q_ring. }
    refine (Trunc_rec _ (cut_approx x e pe)). intros [c [lc uc]].
    refine (Trunc_rec _ (cut_approx y e pe)). intros [d [ld ud]].
    apply tr. destruct (Q_trichotomy q (c + d)) as [[l | k] | g].
    + left.
      assert (lt : q - d < c).
      { refine (Q_lt_rewrite_r (_ : c + d - d = c) (strict_ordered_ring_plus_lt_r q _ (- d) l)).
        q_ring. }
      refine (transport (sumset (lower x) (lower y)) (_ : q - d + d = q)
                (sumset_in _ _ _ _ (lower_down x _ c lt lc) ld)). q_ring.
    + right. refine (transport (sumset (upper x) (upper y)) (_ : c + e + (d + e) = r)
                       (sumset_in _ _ _ _ uc ud)).
      rewrite <- Hr, k. q_ring.
    + right.
      assert (gt : c + e < r - (d + e)).
      { refine (Q_lt_rewrite_l (_ : c + d - d + e = c + e) _); [q_ring |].
        refine (Q_lt_rewrite_r (_ : q + e + e - (d + e) = r - (d + e)) _); [rewrite Hr; q_ring |].
        refine (Q_lt_rewrite_r (_ : q + (e - d) = q + e + e - (d + e)) _); [q_ring |].
        refine (Q_lt_rewrite_l (_ : c + d + (e - d) = c + d - d + e) _); [q_ring |].
        exact (strict_ordered_ring_plus_lt_r _ _ (e - d) g). }
      refine (transport (sumset (upper x) (upper y)) (_ : r - (d + e) + (d + e) = r)
                (sumset_in _ _ _ _ (upper_up x (c + e) _ gt uc) ud)). q_ring.
Defined.

Example cut_plus_lower (x y : Cut) (q : Q)
  : lower (cut_plus x y) q = sumset (lower x) (lower y) q := idpath.

(** * 3. Negation and zero *)

Definition cut_neg (x : Cut) : Cut.
Proof.
  srapply (Build_Cut (fun q => upper x (- q)) (fun q => lower x (- q))).
  - refine (Trunc_functor (-1) (fun h => _) (cut_upper_inhabited x)). destruct h as [b u].
    exists (- b). refine (transport (upper x) (_ : b = - - b) u). q_ring.
  - refine (Trunc_functor (-1) (fun h => _) (cut_lower_inhabited x)). destruct h as [a l].
    exists (- a). refine (transport (lower x) (_ : a = - - a) l). q_ring.
  - intro q. split.
    + intro u. refine (Trunc_functor (-1) (fun h => _) (fst (cut_upper_rounded x (- q)) u)).
      destruct h as [a [p ua]]. exists (- a).
      refine (Q_lt_rewrite_l (_ : - - q = q) (Q_neg_lt _ _ p), transport (upper x) _ ua); q_ring.
    + intro h. refine (Trunc_rec _ h). intros [r [p u]].
      exact (upper_up x (- r) (- q) (Q_neg_lt _ _ p) u).
  - intro r. split.
    + intro l. refine (Trunc_functor (-1) (fun h => _) (fst (cut_lower_rounded x (- r)) l)).
      destruct h as [a [p la]]. exists (- a).
      refine (Q_lt_rewrite_r (_ : - - r = r) (Q_neg_lt _ _ p), transport (lower x) _ la); q_ring.
    + intro h. refine (Trunc_rec _ h). intros [q [p l]].
      exact (lower_down x (- r) (- q) (Q_neg_lt _ _ p) l).
  - intros q u l. exact (cut_disjoint x (- q) l u).
  - intros q r p. refine (Trunc_functor (-1) _ (cut_located x (- r) (- q) (Q_neg_lt _ _ p))).
    intros [l | u]; [right; exact l | left; exact u].
Defined.

Example cut_neg_lower (x : Cut) (q : Q) : lower (cut_neg x) q = upper x (- q) := idpath.

Definition cut_zero : Cut := Q_cut 0.

Example cut_zero_lower : lower cut_zero (neg 1) := idpath.
