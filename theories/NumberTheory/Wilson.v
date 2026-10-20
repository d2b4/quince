(** Wilson's theorem: for a prime [p], [(p - 1)! ≡ -1 (mod p)]. In the
    field [zmod p], as in any decidable field (DecField.v), the only
    classes equal to their own inverse are [1] and [-1]. Remove [1] and
    [-1] from the list of nonzero residues; the rest has no repetition, is closed under inversion
    and has no fixed point, so by InversePairs.v its product is one.
    The product of all nonzero residues is therefore [1 · (-1) = -1],
    and it is the class of [(p - 1)!].

    Original (Wilson's theorem, first proved by Lagrange in 1771; the
    pairing proof is Gauss's), with Mathlib [ZMod.wilsons_lemma] and
    [Nat.prime_iff_fac_equiv_neg_one] as the statement list only.

    Contents:
    1. The pairing of nonzero classes
    2. Wilson's theorem

    Layer: NumberTheory.
    Dependencies: IntDivides, IntMod, IntModField, WilsonResidues;
    Combinatorics ListSum, Permutation, PermutationCons, ListNoDup;
    Algebra QuotientGroup, IdealGenerated, QuotientRing, Divisibility,
    CRingTactic, InversePairs; Numbers Int; Hierarchy Operations,
    Notations, Monoid, Ring, Field, DecField; HoTT Basics, Types,
    Spaces.Nat, Spaces.Int, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Nat.Division
  Spaces.Nat.Factorial Spaces.Int Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field DecField.
From Quince.Combinatorics Require Import ListSum Permutation PermutationCons ListNoDup.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import QuotientGroup IdealGenerated QuotientRing Divisibility
  CRingTactic InversePairs.
From Quince.NumberTheory Require Import IntDivides IntMod IntModField WilsonResidues.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Wilson.

  Context (p : Prime).

  Local Notation P := (int_of_nat (nat_of_prime p)).
  Local Notation F := (zmod P).

  (** * 1. The pairing of nonzero classes *)

  (** A list of nonzero classes without repetition, missing [1] and
      [-1] and containing every other nonzero class, has product one. *)
  Lemma zmod_pairs_rest (r : list F) (hr : list_nodup r) (nz : forall y, InList y r -> y <> 0)
    (no1 : ~ InList 1 r) (nom1 : ~ InList (- one) r)
    (full : forall y, y <> 0 -> (y = 1) + (y = - one) + InList y r)
    : list_prod r = 1.
  Proof.
    apply (@inverse_pairs_prod F _ _ iscommutativemonoid_mult_iscommutativering inv r).
    - intros y i. exact (decfield_mult_inv y (nz y i), decfield_inv_inv y (nz y i)).
    - exact hr.
    - intros y i. destruct (full (/ y) (decfield_inv_nonzero y (nz y i))) as [[e | e] | j].
      + elim (no1 (transport (fun w => InList w r)
                     ((decfield_inv_inv y (nz y i))^ @ ap inv e @ decfield_inv_one) i)).
      + refine (Empty_rec (nom1 (transport (fun w => InList w r) _ i))).
        refine ((decfield_inv_inv y (nz y i))^ @ ap inv e @ decfield_inv_unique _ _ _). cring_paths.
      + exact j.
    - intros y i e.
      destruct (decfield_square_one y (ap (mult y) e^ @ decfield_mult_inv y (nz y i))) as [a | a].
      + exact (no1 (transport (fun w => InList w r) a i)).
      + exact (nom1 (transport (fun w => InList w r) a i)).
  Qed.

  (** * 2. Wilson's theorem *)

  Theorem wilson_zmod : zmod_class P (int_of_nat (factorial (nat_pred p))) = - one.
  Proof.
    refine ((residues_prod p _)^ @ _).
    pose (hp := lt_zero_prime p).
    assert (hpl : (nat_pred p < p)%nat).
    { refine (transport (fun k => (nat_pred p < k)%nat) (nat_succ_pred p hp) _). exact _. }
    pose (l := residues p (nat_pred p)).
    pose (inl' := fun y (ny : y <> 0) => residues_full p y ny : InList y l).
    pose (i1 := inl' 1 decfield_nontrivial).
    pose (s1 := perm_select (one : F) l i1).
    pose (nd1 := nodup_select (one : F) l i1 (residues_nodup p _ hpl)).
    pose (l1 := list_select (one : F) l i1).
    assert (in1 : forall y, InList y l1 -> InList y l)
      by exact (fun y j => perm_inlist (perm_sym s1) y (inr j)).
    assert (full1 : forall y, y <> 0 -> (y = 1) + InList y l1).
    { intros y ny. destruct (perm_inlist s1 y (inl' y ny)) as [e | j];
        [exact (inl e^) | exact (inr j)]. }
    refine (@perm_list_prod F _ _ iscommutativemonoid_mult_iscommutativering _ _ s1
            @ monoid_unit_l (op := mult) _ @ _).
    destruct (dec ((1 : F) = - one)) as [e | ne].
    - refine (_ @ e). apply zmod_pairs_rest.
      + exact (snd nd1).
      + exact (fun y j => residues_nonzero p _ hpl y (in1 y j)).
      + exact (fst nd1).
      + exact (transport (fun w => ~ InList w l1) e (fst nd1)).
      + intros y ny. destruct (full1 y ny) as [a | j]; [exact (inl (inl a)) | exact (inr j)].
    - pose (i2 := inlist_select _ _ l i1 (inl' (- one) decfield_neg_one_nonzero) ne).
      pose (s2 := perm_select (- one : F) l1 i2).
      pose (nd2 := nodup_select (- one : F) l1 i2 (snd nd1)).
      assert (in2 : forall y, InList y (list_select (- one : F) l1 i2) -> InList y l1)
        by exact (fun y j => perm_inlist (perm_sym s2) y (inr j)).
      refine (@perm_list_prod F _ _ iscommutativemonoid_mult_iscommutativering _ _ s2
              @ ap (mult (- one)) _ @ monoid_unit_r (op := mult) (- one)).
      apply zmod_pairs_rest.
      + exact (snd nd2).
      + exact (fun y j => residues_nonzero p _ hpl y (in1 y (in2 y j))).
      + exact (fun j => fst nd1 (in2 _ j)).
      + exact (fst nd2).
      + intros y ny. destruct (full1 y ny) as [a | j]; [exact (inl (inl a)) |].
        destruct (perm_inlist s2 y j) as [e | k]; [exact (inl (inr e^)) | exact (inr k)].
  Qed.

  Theorem wilson : multiples_of P (int_of_nat (factorial (nat_pred p)) + 1).
  Proof.
    refine (transport (multiples_of P) _ (fst (zmod_path_iff P _ (- one)) wilson_zmod)).
    cring_paths.
  Qed.

End Wilson.

Example wilson_mod_11
  : zmod_eqb 11%int (zmod_class 11%int (int_of_nat (factorial 10))) (- one) = true := idpath.
