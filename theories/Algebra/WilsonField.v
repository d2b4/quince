(** Wilson's theorem in a decidable field: a list without repetition
    whose members are exactly the nonzero elements has product [-1].
    The only elements equal to their own inverse are [1] and [-1]
    (DecField.v). Remove [1], and [-1] if it differs from [1]; the rest
    has no repetition, is closed under inversion and has no fixed point,
    so by InversePairs.v its product is one. The whole product is
    therefore [1 · (-1) = -1]; when [1 = -1] it is [1], which is [-1].
    NumberTheory/Wilson is this theorem at [zmod p].

    Original; the argument is Gauss's pairing proof of Wilson's theorem
    (Disquisitiones Arithmeticae, art. 77), stated for any decidable
    field over lists.

    Contents:
    1. The pairing of nonzero elements
    2. Wilson's theorem
    3. Examples

    Layer: Algebra.
    Dependencies: InversePairs, CRingTactic; Combinatorics ListSum,
    Permutation, PermutationCons, ListNoDup; Hierarchy Operations,
    Notations, Monoid, Ring, Field, DecField; HoTT Basics, Types,
    Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Field DecField.
From Quince.Combinatorics Require Import ListSum Permutation PermutationCons ListNoDup.
From Quince.Algebra Require Import CRingTactic InversePairs.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section WilsonField.

  Context {F : Type} `{Plus F, Mult F, Zero F, One F, Neg F, Inv F} `{!IsDecField F}
    `{DecidablePaths F}.

  (** * 1. The pairing of nonzero elements *)

  (** A list of nonzero elements without repetition, missing [1] and
      [-1] and containing every other nonzero element, has product one. *)
  Lemma decfield_pairs_rest (r : list F) (hr : list_nodup r)
    (nz : forall y, InList y r -> y <> 0) (no1 : ~ InList 1 r) (nom1 : ~ InList (- one) r)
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

  Theorem decfield_wilson (l : list F) (hl : list_nodup l)
    (nz : forall y, InList y l -> y <> 0) (full : forall y, y <> 0 -> InList y l)
    : list_prod l = - one.
  Proof.
    pose (i1 := full 1 decfield_nontrivial).
    pose (s1 := perm_select (one : F) l i1).
    pose (nd1 := nodup_select (one : F) l i1 hl).
    pose (l1 := list_select (one : F) l i1).
    assert (in1 : forall y, InList y l1 -> InList y l)
      by exact (fun y j => perm_inlist (perm_sym s1) y (inr j)).
    assert (full1 : forall y, y <> 0 -> (y = 1) + InList y l1).
    { intros y ny. destruct (perm_inlist s1 y (full y ny)) as [e | j];
        [exact (inl e^) | exact (inr j)]. }
    refine (@perm_list_prod F _ _ iscommutativemonoid_mult_iscommutativering _ _ s1
            @ monoid_unit_l (op := mult) _ @ _).
    destruct (dec ((1 : F) = - one)) as [e | ne].
    - refine (_ @ e). apply decfield_pairs_rest.
      + exact (snd nd1).
      + exact (fun y j => nz y (in1 y j)).
      + exact (fst nd1).
      + exact (transport (fun w => ~ InList w l1) e (fst nd1)).
      + intros y ny. destruct (full1 y ny) as [a | j]; [exact (inl (inl a)) | exact (inr j)].
    - pose (i2 := inlist_select _ _ l i1 (full (- one) decfield_neg_one_nonzero) ne).
      pose (s2 := perm_select (- one : F) l1 i2).
      pose (nd2 := nodup_select (- one : F) l1 i2 (snd nd1)).
      assert (in2 : forall y, InList y (list_select (- one : F) l1 i2) -> InList y l1)
        by exact (fun y j => perm_inlist (perm_sym s2) y (inr j)).
      refine (@perm_list_prod F _ _ iscommutativemonoid_mult_iscommutativering _ _ s2
              @ ap (mult (- one)) _ @ monoid_unit_r (op := mult) (- one)).
      apply decfield_pairs_rest.
      + exact (snd nd2).
      + exact (fun y j => nz y (in1 y (in2 y j))).
      + exact (fun j => fst nd1 (in2 _ j)).
      + exact (fst nd2).
      + intros y ny. destruct (full1 y ny) as [a | j]; [exact (inl (inl a)) |].
        destruct (perm_inlist s2 y j) as [e | k]; [exact (inl (inr e^)) | exact (inr k)].
  Qed.

End WilsonField.

(** * 3. Examples *)

(** In the two-element field the only nonzero element is [true], and
    the theorem says its product, [true], is [-1], which is [true]. *)
Example decfield_wilson_bool
  : @list_prod Bool mult_bool_and' one_bool (true :: nil) = @neg Bool neg_bool true.
Proof.
  refine (@decfield_wilson Bool _ _ _ _ _ _ isdecfield_bool _ (true :: nil) (idmap, tt) _ _).
  - intros y [e | []]. exact (fun z => true_ne_false (e @ z)).
  - intros [|] ny; [exact (inl idpath) | elim (ny idpath)].
Qed.
