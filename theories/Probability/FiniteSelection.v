(** Finite selections from a sequence of subsets. A selection is a
    bound [N] and a choice [s : nat → Bool]; [sel_inter U s N] is the
    intersection of the [U k] with [k < N] and [s k = true], and
    [sel_prod p s N] the product of the [p k] over the same indices.
    Every finite set of indices is a selection. A point is in
    [sel_inter U s N] exactly when it is in every selected [U k]; one
    selected index [k] can be taken out of both, as [U k] and as the
    factor [p k]; a selection that picks nothing gives [⊤] and [1].
    Probability/Independence states independence through them.

    Original.

    Contents:
    1. Finite selections

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Universes.TruncType ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra.

Local Open Scope hierarchy_scope.

(** * 1. Finite selections *)

(** The events [U k] with [k < N] and [s k = true], intersected. *)
Fixpoint sel_inter {X : Type} (U : nat -> X -> HProp) (s : nat -> Bool) (N : nat) : X -> HProp
  := match N with
     | O => ⊤
     | S N' => sel_inter U s N' ⊓ (if s N' then U N' else ⊤)
     end.

(** The product of the [p k] with [k < N] and [s k = true]. *)
Fixpoint sel_prod (p : nat -> R) (s : nat -> Bool) (N : nat) : R
  := match N with
     | O => 1
     | S N' => sel_prod p s N' * (if s N' then p N' else 1)
     end.

(** The selection [s] with the index [k] left out. *)
Definition sel_drop (s : nat -> Bool) (k : nat) : nat -> Bool
  := fun m => match dec (m = k) with inl _ => false | inr _ => s m end.

Example sel_inter_two {X : Type} (U : nat -> X -> HProp) (s : nat -> Bool)
  : sel_inter U s 2 = ⊤ ⊓ (if s 0%nat then U 0%nat else ⊤) ⊓ (if s 1%nat then U 1%nat else ⊤)
  := idpath.

Example sel_prod_two (p : nat -> R) : sel_prod p (fun _ => true) 2 = 1 * p 0%nat * p 1%nat
  := idpath.

Example sel_drop_at (s : nat -> Bool) : sel_drop s 3 3 = false := idpath.

Section Selections.

  Lemma sel_inter_iff {X : Type} (U : nat -> X -> HProp) (s : nat -> Bool) (N : nat) (x : X)
    : sel_inter U s N x <-> (forall k, (k < N)%nat -> s k = true -> U k x).
  Proof.
    induction N as [| N IH].
    - split.
      + intros _ k lt. destruct (not_lt_zero_r _ lt).
      + intros _. exact tt.
    - split.
      + intros [a b] k lt e. destruct (leq_succ_dichotomy lt) as [p | l].
        * pose proof (ap nat_pred p) as q. cbn in q. destruct q^.
          rewrite e in b. exact b.
        * exact (fst IH a k l e).
      + intro h. refine (snd IH (fun k l => h k (leq_succ_r l)), _).
        change ((if s N then U N else ⊤) x).
        generalize (h N (leq_refl _)). destruct (s N); intro q; [exact (q idpath) | exact tt].
  Qed.

  Lemma sel_drop_ne (s : nat -> Bool) (k m : nat) (ne : m <> k) : sel_drop s k m = s m.
  Proof. unfold sel_drop. destruct (dec (m = k)) as [e | _]; [destruct (ne e) | reflexivity]. Qed.

  Lemma sel_prod_ext (p : nat -> R) (s t : nat -> Bool) (N : nat)
    (h : forall k, (k < N)%nat -> s k = t k)
    : sel_prod p s N = sel_prod p t N.
  Proof.
    induction N as [| N IH].
    - reflexivity.
    - change (sel_prod p s N * (if s N then p N else 1) = sel_prod p t N * (if t N then p N else 1)).
      rewrite (IH (fun k l => h k (leq_succ_r l))), (h N (leq_refl _)). reflexivity.
  Qed.

  Lemma sel_prod_drop `{ua : Univalence}
      (p : nat -> R) (s : nat -> Bool) (k N : nat) (hk : s k = true)
    (lt : (k < N)%nat)
    : sel_prod p s N = sel_prod p (sel_drop s k) N * p k.
  Proof.
    induction N as [| N IH].
    - destruct (not_lt_zero_r _ lt).
    - change (sel_prod p s N * (if s N then p N else 1)
              = sel_prod p (sel_drop s k) N * (if sel_drop s k N then p N else 1) * p k).
      destruct (leq_succ_dichotomy lt) as [e | l].
      + pose proof (ap nat_pred e) as q. cbn in q. destruct q.
        rewrite hk. unfold sel_drop at 2.
        destruct (dec (k = k)) as [_ | n]; [| destruct (n idpath)].
        rewrite (sel_prod_ext p (sel_drop s k) s k
                   (fun m l => sel_drop_ne s k m
                                 (fun e => lt_irrefl k (transport (fun w => (w < k)%nat) e l)))).
        cring_paths.
      + rewrite (IH l),
          (sel_drop_ne s k N (fun e => lt_irrefl k (transport (fun w => (k < w)%nat) e l))).
        cring_paths.
  Qed.


  Lemma sel_inter_drop `{ua : Univalence}
      {X : Type} (U : nat -> X -> HProp)
      (s : nat -> Bool) (k N : nat) (hk : s k = true) (lt : (k < N)%nat)
    : sel_inter U s N = sel_inter U (sel_drop s k) N ⊓ U k.
  Proof.
    apply path_subset.
    - intros x h. pose proof (fst (sel_inter_iff U s N x) h) as h'.
      refine (snd (sel_inter_iff U (sel_drop s k) N x) (fun m l e => _), h' k lt hk).
      destruct (dec (m = k)) as [p | ne].
      + destruct p^. exact (h' k l hk).
      + exact (h' m l ((sel_drop_ne s k m ne)^ @ e)).
    - intros x [a b]. pose proof (fst (sel_inter_iff U (sel_drop s k) N x) a) as a'.
      refine (snd (sel_inter_iff U s N x) (fun m l e => _)).
      destruct (dec (m = k)) as [p | ne].
      + destruct p^. exact b.
      + exact (a' m l (sel_drop_ne s k m ne @ e)).
  Qed.

  Lemma sel_inter_none `{ua : Univalence}
      {X : Type} (U : nat -> X -> HProp)
      (s : nat -> Bool) (N : nat) (h : forall k, (k < N)%nat -> s k = false)
    : sel_inter U s N = ⊤.
  Proof.
    apply path_subset.
    - intros x _. exact tt.
    - intros x _. exact (snd (sel_inter_iff U s N x)
                           (fun k l e => Empty_rec (false_ne_true ((h k l)^ @ e)))).
  Qed.

  Lemma sel_prod_none `{ua : Univalence} (p : nat -> R) (s : nat -> Bool) (N : nat)
    (h : forall k, (k < N)%nat -> s k = false)
    : sel_prod p s N = 1.
  Proof.
    induction N as [| N IH].
    - reflexivity.
    - change (sel_prod p s N * (if s N then p N else 1) = 1).
      rewrite (IH (fun k l => h k (leq_succ_r l))), (h N (leq_refl _)). cring_paths.
  Qed.

  Lemma measurable_sel_inter `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (U : nat -> X -> HProp) `{IsSigmaAlgebra X}
    (mU : forall k, is_measurable (U k)) (s : nat -> Bool) (N : nat)
    : is_measurable (sel_inter U s N).
  Proof.
    induction N as [| N IH].
    - exact measurable_top.
    - refine (measurable_meet _ _ IH _). destruct (s N); [exact (mU N) | exact measurable_top].
  Qed.

  Lemma sel_prod_congr (p q : nat -> R) (s : nat -> Bool) (N : nat)
    (h : forall k, (k < N)%nat -> s k = true -> p k = q k)
    : sel_prod p s N = sel_prod q s N.
  Proof.
    induction N as [| N IH].
    - reflexivity.
    - change (sel_prod p s N * (if s N then p N else 1) = sel_prod q s N * (if s N then q N else 1)).
      rewrite (IH (fun k l => h k (leq_succ_r l))).
      generalize (h N (leq_refl _)). destruct (s N); intro e; [rewrite (e idpath) |]; reflexivity.
  Qed.


End Selections.

Lemma sel_inter_congr `{ua : Univalence} {X : Type} (U V : nat -> X -> HProp) (s : nat -> Bool)
  (N : nat) (h : forall k, (k < N)%nat -> s k = true -> U k = V k)
  : sel_inter U s N = sel_inter V s N.
Proof.
  apply path_subset; intros x a.
  - exact (snd (sel_inter_iff V s N x)
             (fun k l e => transport (fun W : X -> HProp => W x) (h k l e) (fst (sel_inter_iff U s N x) a k l e))).
  - exact (snd (sel_inter_iff U s N x)
             (fun k l e => transport (fun W : X -> HProp => W x) (h k l e)^
                             (fst (sel_inter_iff V s N x) a k l e))).
Qed.

Lemma sel_inter_meet `{ua : Univalence}
    {X : Type} (U V : nat -> X -> HProp) (s : nat -> Bool) (n : nat)
  : sel_inter U s n ⊓ sel_inter V s n = sel_inter (fun k => U k ⊓ V k) s n.
Proof.
  apply path_subset; intros x a.
  - destruct a as [u v]. apply (snd (sel_inter_iff _ s n x)). intros k lt e.
    exact (fst (sel_inter_iff U s n x) u k lt e, fst (sel_inter_iff V s n x) v k lt e).
  - pose proof (fst (sel_inter_iff _ s n x) a) as w. split.
    + apply (snd (sel_inter_iff U s n x)). intros k lt e. exact (fst (w k lt e)).
    + apply (snd (sel_inter_iff V s n x)). intros k lt e. exact (snd (w k lt e)).
Qed.
