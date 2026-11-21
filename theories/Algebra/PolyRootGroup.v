(** Grouping a list of roots by value, and polynomials that vanish everywhere. Over a
    commutative ring with decidable paths, [group_roots rs] collects equal members of the
    list [rs] into one entry [(λ, m)], [m] the number of times [λ] occurs, so that
    [Π (x - a)] over [rs] is [Π (x - λ)ᵐ] over the entries ([pfrac_den_group_roots]). The
    [λ] are distinct ([nodup_group_roots]) and are exactly the members of [rs]
    ([inlist_group_roots]), every [m] is positive ([group_roots_pos]), and the [m] add up
    to the length of [rs] ([group_roots_total]). Over a decidable field with decidable
    paths and an injective map [nat → K], a polynomial whose value is [0] everywhere is
    [0] ([poly_zero_of_eval_zero]): it has more roots than its degree allows.

    Original, following M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in
    Complex Analysis*, edition 1.6 (August 2025), Exercise 5.4.11 (p. 89, rendered
    2026-11-20), whose factorization [c (z - z₁)^{j₁} ⋯ (z - z_k)^{j_k}] with
    [j₁ + ⋯ + j_k = n] is what grouping a list of [n] roots gives. Beck does not ask the
    [zᵢ] to be distinct; here they are, so each [jᵢ] is the multiplicity of section 8.2
    (p. 125). The ring is any commutative ring with decidable paths, and the roots are
    given as a list.

    Contents:
    1. Grouping a list
    2. The product it gives
    3. Distinct, positive, total, the same members
    4. A polynomial that vanishes everywhere

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength ListSeq Notations Monoid Ring Field DecField
  CRingTactic Power.
From Quince.Algebra Require Import Polynomial PolyRing PolyDegree PolyEval PolyRoots
  PartialFractionsDef PartialFractionsEval PolyLinearProduct.
From Quince.Combinatorics Require Import ListNoDup.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section RootGroup.

  Context `{Funext} {R : Type} `{IsCommutativeRing R} `{DecidablePaths R}.

  Local Notation P := (poly (R := R)).

  (** * 1. Grouping a list *)

  (** Raise the exponent of [a]'s entry, or append [(a, 1)] if there is none. *)
  Fixpoint insert_root (a : R) (l : list (R * nat)) : list (R * nat)
    := match l with
       | nil => [(a, 1%nat)]
       | (b, m) :: l =>
           match dec_paths a b with
           | inl _ => (b, S m) :: l
           | inr _ => (b, m) :: insert_root a l
           end
       end.

  Fixpoint group_roots (rs : list R) : list (R * nat)
    := match rs with
       | nil => nil
       | a :: rs => insert_root a (group_roots rs)
       end.

  Example insert_root_nil (a : R) : insert_root a nil = [(a, 1%nat)] := idpath.

  Example group_roots_twice (a : R) : group_roots [a, a] = [(a, 2%nat)].
  Proof.
    cbn. destruct (dec_paths a a) as [_ | n]; [reflexivity | destruct (n idpath)].
  Qed.

  (** * 2. The product it gives *)

  Lemma pfrac_den_insert_root (a : R) (l : list (R * nat))
    : pfrac_den (insert_root a l) = linear_factor a * pfrac_den l.
  Proof.
    induction l as [| [b m] l IH]; cbn [insert_root].
    - change (npow (linear_factor a) 1 * 1 = linear_factor a * 1). cbn [npow].
      exact (monoid_unit_r _).
    - destruct (dec_paths a b) as [e | n]; cbn [pfrac_den npow].
      + destruct e. cring_paths.
      + rewrite IH. cring_paths.
  Qed.

  Theorem pfrac_den_group_roots (rs : list R)
    : pfrac_den (group_roots rs) = linear_prod rs.
  Proof.
    induction rs as [| a rs IH]; [reflexivity |].
    cbn [group_roots linear_prod]. rewrite pfrac_den_insert_root, IH. reflexivity.
  Qed.

  (** * 3. Distinct, positive, total, the same members *)

  Lemma inlist_insert_root (a x : R) (l : list (R * nat))
    : InList x (list_map fst (insert_root a l)) -> (a = x) + InList x (list_map fst l).
  Proof.
    induction l as [| [b m] l IH]; cbn [insert_root].
    - intros [e | []]. exact (inl e).
    - destruct (dec_paths a b) as [e | n].
      + intro i. exact (inr i).
      + intros [e | i]; [exact (inr (inl e)) |].
        destruct (IH i) as [e | j]; [exact (inl e) | exact (inr (inr j))].
  Qed.

  Lemma inlist_insert_root' (a x : R) (l : list (R * nat))
    : (a = x) + InList x (list_map fst l) -> InList x (list_map fst (insert_root a l)).
  Proof.
    induction l as [| [b m] l IH]; cbn [insert_root].
    - intros [e | []]. exact (inl e).
    - destruct (dec_paths a b) as [e | n].
      + intros [e' | i]; [exact (inl (e^ @ e')) | exact i].
      + intros [e | [e' | i]]; [exact (inr (IH (inl e))) | exact (inl e') |].
        exact (inr (IH (inr i))).
  Qed.

  Lemma nodup_insert_root (a : R) (l : list (R * nat))
    (hl : list_nodup (list_map fst l)) : list_nodup (list_map fst (insert_root a l)).
  Proof.
    induction l as [| [b m] l IH]; cbn [insert_root].
    - exact (fun i => i, tt).
    - destruct hl as [hb hl]. destruct (dec_paths a b) as [e | n].
      + exact (hb, hl).
      + refine (_, IH hl). intro i.
        destruct (inlist_insert_root a b l i) as [e | j]; [exact (n e) | exact (hb j)].
  Qed.

  Theorem nodup_group_roots (rs : list R) : list_nodup (list_map fst (group_roots rs)).
  Proof.
    induction rs as [| a rs IH]; [exact tt |]. exact (nodup_insert_root a _ IH).
  Qed.

  Theorem inlist_group_roots (rs : list R) (x : R)
    : prod (InList x (list_map fst (group_roots rs)) -> InList x rs)
        (InList x rs -> InList x (list_map fst (group_roots rs))).
  Proof.
    induction rs as [| a rs IH]; [exact (idmap, idmap) |]. split.
    - intro i. destruct (inlist_insert_root a x _ i) as [e | j].
      + exact (inl e).
      + exact (inr (fst IH j)).
    - intros [e | j]; apply inlist_insert_root'; [exact (inl e) | exact (inr (snd IH j))].
  Qed.

  Lemma insert_root_pos (a : R) (l : list (R * nat))
    (hl : for_all (fun p => (0 < snd p)%nat) l)
    : for_all (fun p => (0 < snd p)%nat) (insert_root a l).
  Proof.
    induction l as [| [b m] l IH]; cbn [insert_root].
    - exact (_, tt).
    - destruct hl as [hb hl]. destruct (dec_paths a b) as [e | n].
      + exact (_, hl).
      + exact (hb, IH hl).
  Qed.

  Theorem group_roots_pos (rs : list R)
    : for_all (fun p => (0 < snd p)%nat) (group_roots rs).
  Proof.
    induction rs as [| a rs IH]; [exact tt |]. exact (insert_root_pos a _ IH).
  Qed.

  Lemma pfrac_deg_insert_root (a : R) (l : list (R * nat))
    : pfrac_deg (insert_root a l) = S (pfrac_deg l).
  Proof.
    induction l as [| [b m] l IH]; cbn [insert_root]; [reflexivity |].
    destruct (dec_paths a b) as [e | n]; cbn [pfrac_deg fst snd].
    - reflexivity.
    - rewrite IH. exact (nat_add_succ_r m _).
  Qed.

  Theorem group_roots_total (rs : list R) : pfrac_deg (group_roots rs) = length rs.
  Proof.
    induction rs as [| a rs IH]; [reflexivity |].
    cbn [group_roots length]. rewrite pfrac_deg_insert_root, IH. reflexivity.
  Qed.

End RootGroup.

(** * 4. A polynomial that vanishes everywhere *)

Section Vanish.

  Context `{Funext} {K : Type} `{IsDecField K} `{DecidablePaths K}.

  Local Notation P := (poly (R := K)).

  Lemma inlist_seq_rev_lt (n k : nat) (i : InList k (seq_rev n)) : (k < n)%nat.
  Proof.
    induction n as [| n IH]; [destruct i |].
    destruct i as [e | i]; [destruct e; exact _ |]. exact (leq_succ_r (IH i)).
  Qed.

  Lemma nodup_map_seq_rev (e : nat -> K) (he : forall i j, e i = e j -> i = j) (n : nat)
    : list_nodup (list_map e (seq_rev n)).
  Proof.
    induction n as [| n IH]; [exact tt |]. refine (_, IH). intro i.
    destruct (inlist_map' e (seq_rev n) (e n) i) as [k [ek ik]].
    destruct (he _ _ ek). exact (lt_irrefl _ (inlist_seq_rev_lt _ _ ik)).
  Qed.

  (** A polynomial with [F(z) = 0] at every [z] is [0]: on [n + 1] distinct points
      [e 0, …, e n] it would have more roots than a degree below [n + 1] allows. *)
  Theorem poly_zero_of_eval_zero (e : nat -> K) (he : forall i j, e i = e j -> i = j)
    (F : P) (hF : forall z, eval F z = 0) : F = 0.
  Proof.
    apply poly_path. intro k.
    destruct (dec_paths (pcoeff F k) (pcoeff 0 k)) as [z | nz]; [exact z |].
    apply Empty_rec. refine (Trunc_rec _ (deg_bound F)). intros [d hd].
    assert (hF0 : F <> 0) by (intro e0; apply nz; rewrite e0; reflexivity).
    assert (hd' : deg_lt F (S d))
      by exact (fun j => ap (pcoeff F) (nat_add_succ_r d j)^ @ hd (S j)).
    pose proof (roots_in_length_decfield (list_map e (seq_rev (S d)))
      (nodup_map_seq_rev e he (S d)) d F hd' hF0 (fun x _ => hF x)) as h.
    rewrite length_list_map, length_seq_rev in h.
    exact (lt_irrefl d h).
  Qed.

End Vanish.
