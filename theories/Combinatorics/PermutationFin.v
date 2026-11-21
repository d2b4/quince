(** Permutations of the list of a finite family. Two lists without
    repetition that have the same members are permutations of each
    other ([perm_nodup_inlist]). The list [fin_list m f] of a family
    [f : Fin m → X] (Hierarchy/ListPairs) has [f i] as a member for each
    [i], and is without repetition when [f] is injective. So the list of
    [f ∘ σ], for an equivalence [σ] of [Fin m], is a permutation of the
    list of [f] ([perm_fin_list_equiv]): a permutation of positions, as
    a function, is one of the relation [Permutation] of
    Combinatorics/Permutation, built from exchanges of adjacent
    members. Examples: the list of the identity of [Fin 2] has no
    repetition, and the exchange of [Fin 2]'s two members reverses a
    family's list.

    Original. [perm_nodup_inlist] is Rocq Stdlib's
    Sorting.Permutation [NoDup_Permutation] (membership in both
    directions for its [In] iff), nothing copied; the rest is Quince's
    own.

    Contents:
    1. Lists without repetition with the same members
    2. The list of a finite family
    3. Examples

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListPairs FinSets.
From Quince.Combinatorics Require Import Permutation PermutationCons ListNoDup.

Local Open Scope list_scope.

(** * 1. Lists without repetition with the same members *)

Section NoDup.

  Context {A : Type}.

  Theorem perm_nodup_inlist (l l' : list A) (h : list_nodup l) (h' : list_nodup l')
    (s : forall x, InList x l -> InList x l') (s' : forall x, InList x l' -> InList x l)
    : Permutation l l'.
  Proof.
    revert l' h' s s'; induction l as [| a l IH]; intros l' h' s s'.
    - destruct l' as [| b l']; [exact perm_nil | destruct (s' b (inl idpath))].
    - pose (i := s a (inl idpath)).
      refine (perm_trans _ (perm_sym (perm_select a l' i))).
      apply perm_skip.
      destruct (nodup_select a l' i h') as [na hs].
      apply IH; [exact (snd h) | exact hs | |].
      + intros x j. refine (inlist_select a x l' i (s x (inr j)) _).
        intro e. destruct e. exact (fst h j).
      + intros x j.
        destruct (s' x (perm_inlist (perm_sym (perm_select a l' i)) x (inr j))) as [e | k].
        * destruct e. elim (na j).
        * exact k.
  Qed.

End NoDup.

(** * 2. The list of a finite family *)

Section FinList.

  Lemma inlist_fin_list_at {X : Type} (m : nat) (f : Fin m -> X) (i : Fin m)
    : InList (f i) (fin_list m f).
  Proof.
    induction m as [| m IH]; [destruct i |].
    destruct i as [i | []]; [exact (inr (IH _ i)) | exact (inl idpath)].
  Qed.

  Lemma length_fin_list {X : Type} (m : nat) (f : Fin m -> X) : length (fin_list m f) = m.
  Proof. induction m as [| m IH]; [reflexivity | exact (ap S (IH _))]. Qed.

  Lemma nodup_fin_list {X : Type} (m : nat) (f : Fin m -> X)
    (hf : forall i j, f i = f j -> i = j)
    : list_nodup (fin_list m f).
  Proof.
    induction m as [| m IH]; [exact tt |].
    split.
    - intro h. destruct (inlist_fin_list m _ _ h) as [i e].
      exact (inl_ne_inr i tt (hf _ _ e)).
    - apply IH. intros i j e. exact (path_sum_inl _ (hf _ _ e)).
  Qed.

  (** Reindexing a family by an equivalence of [Fin m] permutes its list. *)
  Theorem perm_fin_list_equiv {X : Type} (m : nat) (σ : Fin m <~> Fin m) (f : Fin m -> X)
    : Permutation (fin_list m f) (fin_list m (fun i => f (σ i))).
  Proof.
    refine (transport (fun l => Permutation l _) (fin_list_map f m idmap)^ _).
    refine (transport (fun l => Permutation _ l) (fin_list_map f m σ)^ _).
    apply perm_map, perm_nodup_inlist.
    - apply nodup_fin_list. intros i j e. exact e.
    - apply nodup_fin_list. intros i j e. exact (equiv_inj σ e).
    - intros x _.
      exact (transport (fun y => InList y _) (eisretr σ x) (inlist_fin_list_at m σ (σ^-1 x))).
    - intros x _. exact (inlist_fin_list_at m idmap x).
  Qed.

End FinList.

(** * 3. Examples *)

Example nodup_fin_list_two : list_nodup (fin_list 2 idmap).
Proof. apply nodup_fin_list. intros i j e. exact e. Qed.

Example perm_fin_list_two {X : Type} (f : Fin 2 -> X)
  : Permutation (f (inr tt) :: f (inl (inr tt)) :: nil) (f (inl (inr tt)) :: f (inr tt) :: nil).
Proof.
  refine (perm_trans (perm_fin_list_equiv 2 (fin_transpose_last_two 0) f) _).
  exact (perm_refl _).
Qed.
