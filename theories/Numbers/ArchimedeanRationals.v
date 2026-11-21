(** The rationals in an Archimedean field: below and above every
    element lies a rational, every element lies between an integer and
    its successor, between two elements lies a rational, an element is
    determined by the rationals below it, and a rational lies below a
    sum exactly when it splits into one below each summand. An Archimedean field here
    is Hierarchy/OrderedRing.v's [IsArchimedeanField], whose trichotomy
    is decidable, so the floor is found by a bounded search over the
    naturals.

    Original. The statement list is Mathlib's (at the commit the ledger
    pins) Algebra/Order/Archimedean/Basic.lean: [exists_rat_lt],
    [exists_rat_gt], [exists_floor] (here an integer [k] as a rational,
    with [k - 1 ≤ z < k]), [exists_rat_btwn] and
    [eq_of_forall_rat_lt_iff_lt]; the splitting of a sum is stated here
    for CompleteFieldMap.v. The density proof is the usual one:
    scale the gap above [1] by a natural [n], and take the floor of
    [n x] plus one.

    Contents:
    1. A bounded search over the naturals
    2. Rationals below and above an element, and the floor
    3. Density, and an element determined by the rationals below it;
       sums

    Layer: Numbers.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CFieldTactic.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Rationals RationalsField RationalsOrder RationalsOrderedField.
From Quince.Numbers Require Import OfQ OfQOrder Linarith.
Local Open Scope hierarchy_scope.

(** * 1. A bounded search over the naturals *)

(** A decidable family that fails at [0] and holds at [N] changes from
    failing to holding at some [j]. *)
Lemma nat_search_step (P : nat -> Type) (dec : forall n, Decidable (P n))
  (N : nat) (n0 : ~ P 0%nat) (pN : P N) : {j : nat & ((~ P j) * P (S j))%type}.
Proof.
  induction N as [|N IH].
  - exact (Empty_rec (n0 pN)).
  - destruct (dec N) as [p | np].
    + exact (IH p).
    + exact (N; (np, pN)).
Defined. (* data: the index found *)

Example nat_search_step_three
  : (nat_search_step (fun j => j = 3%nat) (fun j => dec_paths j 3%nat) 3%nat
       (fun e => ltac:(discriminate e)) idpath).1 = 2%nat
  := idpath.

(** * 2. Rationals below and above an element, and the floor *)

Section ArchimedeanRationals.

  Context {F : Type} `{IsArchimedeanField F}.

  Local Lemma lt_dec (x y : F) : Decidable (x < y).
  Proof.
    destruct (le_lt_dec y x) as [l | l].
    - exact (inr (fun p => strict_ordered_ring_lt_not_le x y p l)).
    - exact (inl l).
  Defined. (* data: the decision is computed with *)

  Local Lemma pos_ne (t : F) (h : 0 < t) : t <> 0.
  Proof. intro e. exact (ne_of_lt _ _ h e^). Qed.

  Lemma of_Q_below (x : F) : merely {q : Q & of_Q q < x}.
  Proof.
    pose proof (archimedean_field_archimedean (- x)) as h. strip_truncations.
    destruct h as [m hm]. apply tr. exists (- of_nat m).
    rewrite of_Q_neg, of_Q_of_nat. linarith.
  Qed.

  Lemma of_Q_above (x : F) : merely {q : Q & x < of_Q q}.
  Proof.
    pose proof (archimedean_field_archimedean x) as h. strip_truncations.
    destruct h as [m hm]. apply tr. exists (of_nat m).
    rewrite of_Q_of_nat. exact hm.
  Qed.

  (** An integer [k], as a rational, with [k - 1 ≤ z < k]: the first
      [j] with [z + M < j], where [- z < M]. *)
  Lemma of_Q_floor (z : F) : merely {k : Q & ((of_Q k - 1 ≤ z) * (z < of_Q k))%type}.
  Proof.
    pose proof (archimedean_field_archimedean (- z)) as hm.
    strip_truncations. destruct hm as [M hM].
    pose proof (archimedean_field_archimedean (z + of_nat M)) as hn.
    strip_truncations. destruct hn as [N hN].
    destruct (nat_search_step (fun j => z + of_nat M < of_nat (A := F) j)
                (fun j => lt_dec _ _) N) as [j [nj sj]].
    - intro l. rewrite of_nat_zero in l. linarith.
    - exact hN.
    - apply tr. exists (of_nat (S j) - of_nat M).
      rewrite of_Q_sub, !of_Q_of_nat. split.
      + destruct (le_lt_dec (of_nat j) (z + of_nat M)) as [l | l].
        * change (of_nat (A := F) (S j)) with (1 + of_nat (A := F) j). linarith.
        * exact (Empty_rec (nj l)).
      + linarith.
  Qed.

  (** * 3. Density, and an element determined by the rationals below it *)

  Theorem of_Q_dense (x y : F) (p : x < y)
    : merely {q : Q & ((x < of_Q q) * (of_Q q < y))%type}.
  Proof.
    pose proof (sub_pos_of_lt _ _ p) as hd.
    pose proof (archimedean_field_archimedean (/ (y - x))) as hn.
    strip_truncations. destruct hn as [n hn].
    pose proof (inv_pos _ hd) as hi.
    pose proof (lt_le_trans _ _ _ (transitivity hi hn) (reflexivity _)) as hN.
    assert (hNd : 1 < of_nat n * (y - x)).
    { pose proof (strict_ordered_ring_mult_lt_r _ _ _ hd hn) as h.
      assert (e : / (y - x) * (y - x) = 1) by (cfield_paths; exact (pos_ne _ hd)).
      rewrite e in h. exact h. }
    pose proof (of_Q_floor (of_nat n * x)) as hk.
    strip_truncations. destruct hk as [k [hk1 hk2]].
    apply tr. exists (k / of_nat n).
    assert (e : of_Q (k / of_nat n) = of_Q k / of_nat (A := F) n)
      by (rewrite of_Q_mult, of_Q_inv, of_Q_of_nat; reflexivity).
    rewrite e. pose proof (inv_pos _ hN) as hNi.
    set (N := of_nat (A := F) n) in *. set (K := of_Q (F := F) k) in *.
    split.
    - assert (e1 : K / N - x = (K - N * x) * / N) by (cfield_paths; exact (pos_ne _ hN)).
      pose proof (strict_ordered_ring_mult_pos _ _ (sub_pos_of_lt _ _ hk2) hNi) as h1.
      rewrite <- e1 in h1. exact (lt_of_sub_pos _ _ h1).
    - assert (e1 : y - K / N = (N * y - K) * / N) by (cfield_paths; exact (pos_ne _ hN)).
      assert (e2 : N * (y - x) = N * y - N * x) by cfield_paths.
      assert (h0 : K < N * y).
      { clear - hk1 hNd e2. rewrite e2 in hNd. linarith. }
      pose proof (strict_ordered_ring_mult_pos _ _ (sub_pos_of_lt _ _ h0) hNi) as h1.
      rewrite <- e1 in h1. exact (lt_of_sub_pos _ _ h1).
  Qed.

  (** Two elements with the same rationals below them are equal. *)
  Theorem of_Q_lower_path (x y : F) (h : forall q : Q, of_Q q < x <-> of_Q q < y) : x = y.
  Proof.
    destruct (ordered_field_trichotomy x y) as [[l | e] | g].
    - apply Empty_rec. pose proof (of_Q_dense _ _ l) as d. strip_truncations.
      destruct d as [q [xq qy]].
      exact (irreflexivity (of_Q (F := F) q) (transitivity (snd (h q) qy) xq)).
    - exact e.
    - apply Empty_rec. pose proof (of_Q_dense _ _ g) as d. strip_truncations.
      destruct d as [q [yq qx]].
      exact (irreflexivity (of_Q (F := F) q) (transitivity (fst (h q) qx) yq)).
  Qed.

  (** A rational lies below a sum exactly when it splits as one below
      each summand. *)
  Theorem of_Q_lt_plus_iff (q : Q) (x y : F)
    : of_Q q < x + y <-> merely {r : Q & ((of_Q r < x) * (of_Q (q - r) < y))%type}.
  Proof.
    (* [of_Q] of a variable is generalized before [linarith], which
       would read it as a constant. *)
    split.
    - intro l. assert (l' : of_Q q - y < x)
        by (revert l; generalize (of_Q (F := F) q); intros a l; linarith).
      pose proof (of_Q_dense _ _ l') as d. strip_truncations. destruct d as [r [qr rx]].
      apply tr. exists r. split; [exact rx |]. rewrite of_Q_sub.
      revert qr; generalize (of_Q (F := F) q) (of_Q (F := F) r); intros a b qr; linarith.
    - intro h. strip_truncations. destruct h as [r [rx ry]].
      rewrite of_Q_sub in ry. revert rx ry.
      generalize (of_Q (F := F) q) (of_Q (F := F) r); intros a b rx ry; linarith.
  Qed.

End ArchimedeanRationals.
