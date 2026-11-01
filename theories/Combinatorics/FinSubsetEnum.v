(** The members of a subset of [Fin k], listed. For [X : Fin k -> Bool],
    [sub_count k X] counts the members by recursion on [k], so that
    [Fin (sub_count k X)] unfolds to a sum of [Fin]s, and
    [sub_enum k X : Fin (sub_count k X) -> Fin k] lists them in order:
    each listed index is a member ([sub_enum_mem]), each member is
    listed ([sub_enum_hit]), and no index twice ([sub_enum_inj]). The
    count is FinSubsets' [subset_size] ([sub_count_size]); it is at
    most [k] ([sub_count_le]), and less than [k] when some index is not
    a member ([sub_count_lt]).

    Original, after Mathlib's [Finset.orderEmbOfFin]
    ([Mathlib/Data/Finset/Sort.lean], at the commit recorded in
    docs/sources/ledger/Mathlib.md), which lists a finite set of a
    linear order by [Fin] of its size; here the order is that of
    [Fin k] and the subset a map to [Bool].

    Contents:
    1. The count and the listing
    2. Members, injectivity and size
    3. Examples

    Layer: Combinatorics.
    Dependencies: FinSubsets, ListSum; Hierarchy FinSets; HoTT Basics,
    Types, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets.
From Quince.Combinatorics Require Import ListSum FinSubsets.

Local Open Scope nat_scope.

(** * 1. The count and the listing *)

Fixpoint sub_count (k : nat) : (Fin k -> Bool) -> nat
  := match k return (Fin k -> Bool) -> nat with
     | O => fun _ => O
     | S k' => fun X => if X (inr tt) then S (sub_count k' (fun i => X (inl i)))
                        else sub_count k' (fun i => X (inl i))
     end.

Fixpoint sub_enum (k : nat) : forall X : Fin k -> Bool, Fin (sub_count k X) -> Fin k
  := match k return forall X : Fin k -> Bool, Fin (sub_count k X) -> Fin k with
     | O => fun X j => Empty_rec j
     | S k' => fun X =>
         match X (inr tt) as b
               return Fin (if b then S (sub_count k' (fun i => X (inl i)))
                           else sub_count k' (fun i => X (inl i))) -> Fin (S k') with
         | true => fun j => match j with
                            | inl j' => inl (sub_enum k' (fun i => X (inl i)) j')
                            | inr _ => inr tt
                            end
         | false => fun j => inl (sub_enum k' (fun i => X (inl i)) j)
         end
     end.

(** * 2. Members, injectivity and size *)

Lemma bool_cases (b : Bool) : ((b = true) + (b = false))%type.
Proof. destruct b; [left | right]; reflexivity. Defined. (* computes: the branch it takes *)

Lemma sub_enum_mem (k : nat) (X : Fin k -> Bool) (j : Fin (sub_count k X))
  : X (sub_enum k X j) = true.
Proof.
  induction k as [| k IH]; [destruct j |].
  revert j. cbn. destruct (bool_cases (X (inr tt))) as [e | e]; rewrite e.
  - intros [j | []]; [exact (IH _ j) | exact e].
  - intro j. exact (IH _ j).
Qed.

Lemma sub_enum_hit (k : nat) (X : Fin k -> Bool) (i : Fin k) (h : X i = true)
  : {j : Fin (sub_count k X) & sub_enum k X j = i}.
Proof.
  induction k as [| k IH]; [destruct i |].
  destruct i as [i | []].
  - destruct (IH (fun i => X (inl i)) i h) as [j p]. cbn.
    destruct (bool_cases (X (inr tt))) as [e | e]; rewrite e.
    + exact (inl j; ap inl p).
    + exact (j; ap inl p).
  - cbn. rewrite h. exact (inr tt; idpath).
Defined. (* data: the position *)

Lemma sub_enum_inj (k : nat) (X : Fin k -> Bool) (j j' : Fin (sub_count k X))
  (e : sub_enum k X j = sub_enum k X j')
  : j = j'.
Proof.
  induction k as [| k IH]; [destruct j |].
  revert j j' e. cbn. destruct (bool_cases (X (inr tt))) as [c | c]; rewrite c.
  - intros [j | []] [j' | []] e; cbn in e.
    + exact (ap inl (IH _ _ _ (path_sum_inl _ e))).
    + destruct (inl_ne_inr _ _ e).
    + destruct (inl_ne_inr _ _ e^).
    + reflexivity.
  - intros j j' e. exact (IH _ _ _ (path_sum_inl _ e)).
Qed.

Lemma sub_count_le (k : nat) (X : Fin k -> Bool) : sub_count k X <= k.
Proof.
  induction k as [| k IH]; [exact (leq_refl 0) |].
  cbn. destruct (X (inr tt)); [exact (leq_succ (IH _)) | exact (leq_succ_r (IH _))].
Qed.

Lemma sub_count_lt (k : nat) (X : Fin k -> Bool) (i : Fin k) (h : X i = false)
  : sub_count k X < k.
Proof.
  induction k as [| k IH]; [destruct i |].
  destruct i as [i | []].
  - pose proof (IH (fun i => X (inl i)) i h) as q. cbn. destruct (X (inr tt)).
    + exact (leq_succ q).
    + exact (leq_succ_r q).
  - cbn. rewrite h. exact (leq_succ (sub_count_le k _)).
Qed.

Lemma sub_count_size (k : nat) (X : Fin k -> Bool) : sub_count k X = subset_size X.
Proof.
  induction k as [| k IH]; [reflexivity |].
  pose proof (IH (fun i => X (inl i))) as h. unfold subset_size in h |- *. cbn.
  destruct (X (inr tt)); cbn.
  - rewrite <- h. exact (nat_add_succ_r _ 0 @ ap S (nat_add_zero_r _))^.
  - rewrite <- h. exact (nat_add_zero_r _)^.
Qed.

(** * 3. Examples *)

Example sub_count_values
  : (sub_count 3 (fun i => GraphDelete.fin_eqb i fin_zero), sub_count 3 (fun _ => true),
     sub_count 3 (fun _ => false)) = (1, 3, 0)
  := idpath.

(** The first member of [{1, 2}] in [Fin 3] is [1]; the last of [Fin 3] is [2]. *)
Example sub_enum_values
  : (fin_to_nat (sub_enum 3 (fun i => negb (GraphDelete.fin_eqb i fin_zero)) fin_zero),
     fin_to_nat (sub_enum 3 (fun _ => true) fin_last)) = (1, 2)
  := idpath.

Example bool_cases_true : bool_cases true = inl idpath := idpath.
