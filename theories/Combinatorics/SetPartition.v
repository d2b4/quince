(** Set partitions of [Fin n] into [k] blocks, generated as Hardy
    generates them: a partition of [n + 1] elements is a partition of
    the first [n] with the new element added as a block of its own
    ([sp_new]) or into one of the existing blocks ([sp_ins]). The block
    of each element ([sp_block_of]) and the list of each block's
    elements ([sp_blocks]) are read off, and an element lies in exactly
    the block [sp_block_of] names, every block nonempty. [setparts n k]
    lists every [SetPart n k] once, and its length is the Stirling
    number of the second kind [stirling2 n k], by its recurrence. A
    partition has no more blocks than elements, a block no more
    elements than the set, and [setparts n k] is empty for [n < k]. That
    each partition of [Fin n] has exactly one [SetPart], Hardy's
    "clearly contains all partitions", is not proved here.

    Written here, following Hardy, "Combinatorics of Partial
    Derivatives", Electron. J. Combin. 13 (2006) #R1, arXiv
    math/0601149v1: section 3, the algorithm in the proof of
    Proposition 1, p. 5, for the generation; section 4.4, p. 9, for the
    Bell number [B₄ = 15] the examples check. The recurrence of
    [stirling2] is the count of that algorithm, which Hardy does not
    state.

    Contents:
    1. Set partitions and their blocks
    2. Every partition listed once
    3. The count

    Layer: Combinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength ListPairs FinSets.
From Quince.Combinatorics Require Import ListConcat ListNoDup PermutationFin ListNoDupConcat.
Local Open Scope list_scope.

(** * 1. Set partitions and their blocks *)

(** A partition of [Fin n] into [k] blocks, by how it was generated:
    the new element [inr tt] of [Fin n.+1] is a new last block
    ([sp_new]), or joins block [b] ([sp_ins]). *)
Inductive SetPart : nat -> nat -> Type :=
| sp_nil : SetPart 0 0
| sp_new {n k : nat} : SetPart n k -> SetPart n.+1 k.+1
| sp_ins {n k : nat} : SetPart n k -> Fin k -> SetPart n.+1 k.

(** The block of each element. *)
Fixpoint sp_block_of {n k : nat} (p : SetPart n k) : Fin n -> Fin k
  := match p in SetPart n k return Fin n -> Fin k with
     | sp_nil => fun i => i
     | @sp_new _ _ q => fun i => match i with
         | inl i' => inl (sp_block_of q i')
         | inr _ => inr tt
         end
     | @sp_ins _ _ q b => fun i => match i with
         | inl i' => sp_block_of q i'
         | inr _ => b
         end
     end.

(** {1, 2} {3}, with [3] the last element [inr tt]: it is in the new
    block. *)
Example sp_block_of_example
  : sp_block_of (sp_new (sp_ins (sp_new sp_nil) (inr tt))) (inr tt) = inr tt
  := idpath.

(** The elements of each block, the newest first. *)
Fixpoint sp_blocks {n k : nat} (p : SetPart n k) : Fin k -> list (Fin n)
  := match p in SetPart n k return Fin k -> list (Fin n) with
     | sp_nil => fun j => nil
     | @sp_new _ _ q => fun j => match j with
         | inl j' => list_map inl (sp_blocks q j')
         | inr _ => inr tt :: nil
         end
     | @sp_ins _ _ q b => fun j =>
         match dec (j = b) with
         | inl _ => inr tt :: list_map inl (sp_blocks q j)
         | inr _ => list_map inl (sp_blocks q j)
         end
     end.

(** {1, 3} {2}: the first block lists [3], then [1]. *)
Example sp_blocks_example
  : sp_blocks (sp_ins (sp_new (sp_new sp_nil)) (inl (inr tt))) (inl (inr tt))
    = inr tt :: inl (inl (inr tt)) :: nil
  := idpath.

(** An element listed in block [b] has block [b]. *)
Lemma sp_block_of_inlist {n k : nat} (p : SetPart n k) (b : Fin k)
    (i : Fin n)
  : InList i (sp_blocks p b) -> sp_block_of p i = b.
Proof.
  induction p as [| n k q IH | n k q IH c]; cbn.
  - intros [].
  - destruct b as [b | []]; cbn.
    + intro h. destruct (inlist_map' _ _ _ h) as [y [e h']]. destruct e.
      exact (ap inl (IH b y h')).
    + intros [e | []]. destruct e. reflexivity.
  - destruct (dec (b = c)) as [e | ne]; cbn.
    + destruct e. intros [e | h].
      * destruct e. reflexivity.
      * destruct (inlist_map' _ _ _ h) as [y [e h']]. destruct e. exact (IH b y h').
    + intro h. destruct (inlist_map' _ _ _ h) as [y [e h']]. destruct e. exact (IH b y h').
Qed.

(** Every element is listed in its block. *)
Lemma inlist_sp_blocks {n k : nat} (p : SetPart n k) (i : Fin n)
  : InList i (sp_blocks p (sp_block_of p i)).
Proof.
  induction p as [| n k q IH | n k q IH c]; cbn.
  - destruct i.
  - destruct i as [i | []]; cbn.
    + exact (inlist_map inl _ _ (IH i)).
    + exact (inl idpath).
  - destruct i as [i | []]; cbn.
    + destruct (dec (sp_block_of q i = c)) as [e | ne]; cbn.
      * exact (inr (inlist_map inl _ _ (IH i))).
      * exact (inlist_map inl _ _ (IH i)).
    + destruct (dec (c = c)) as [e | ne]; cbn.
      * exact (inl idpath).
      * destruct (ne idpath).
Qed.

(** No block lists an element twice. *)
Lemma sp_blocks_nodup {n k : nat} (p : SetPart n k) (b : Fin k)
  : list_nodup (sp_blocks p b).
Proof.
  induction p as [| n k q IH | n k q IH c]; cbn.
  - exact tt.
  - destruct b as [b | []]; cbn.
    + exact (list_nodup_map inl (fun x y => path_sum_inl _) _ (IH b)).
    + exact (idmap, tt).
  - destruct (dec (b = c)) as [e | ne]; cbn.
    + refine (_, list_nodup_map inl (fun x y => path_sum_inl _) _ (IH b)).
      intro h. destruct (inlist_map' _ _ _ h) as [y [e' _]].
      exact (inl_ne_inr _ _ e').
    + exact (list_nodup_map inl (fun x y => path_sum_inl _) _ (IH b)).
Qed.

(** No block is empty. *)
Lemma sp_block_of_surj {n k : nat} (p : SetPart n k) (b : Fin k)
  : {i : Fin n & sp_block_of p i = b}.
Proof.
  induction p as [| n k q IH | n k q IH c].
  - destruct b.
  - destruct b as [b | []].
    + destruct (IH b) as [i e]. exact (inl i; ap inl e).
    + exact (inr tt; idpath).
  - destruct (IH b) as [i e]. exact (inl i; e).
Qed.

(** * 2. Every partition listed once *)

(** Hardy's algorithm: the partitions of [n.+1] elements into [j.+1]
    blocks are those of [n] into [j] with a new block, then those of
    [n] into [j.+1] with the new element added to each block. *)
Fixpoint setparts (n k : nat) : list (SetPart n k)
  := match n, k with
     | O, O => sp_nil :: nil
     | O, S _ => nil
     | S _, O => nil
     | S m, S j => list_map sp_new (setparts m j)
                   ++ list_concat (list_map (fun p => list_map (sp_ins p) (fin_list j.+1 idmap))
                                            (setparts m j.+1))
     end.

(** Three partitions of a 3-set into 2 blocks, seven of a 4-set. *)
Example setparts_3_2 : length (setparts 3%nat 2%nat) = 3%nat := idpath.
Example setparts_4_2 : length (setparts 4%nat 2%nat) = 7%nat := idpath.

(** Every partition is listed. *)
Theorem setparts_complete {n k : nat} (p : SetPart n k)
  : InList p (setparts n k).
Proof.
  induction p as [| n k q IH | n k q IH c]; cbn.
  - exact (inl idpath).
  - apply (equiv_inlist_app _ _ _). exact (inl (inlist_map sp_new _ _ IH)).
  - destruct k as [| j]; [destruct c |]; cbn.
    apply (equiv_inlist_app _ _ _). right.
    refine (inlist_list_concat _ (list_map (sp_ins q) (fin_list j.+1 idmap)) _ _ _).
    + exact (inlist_map (sp_ins q) _ _ (inlist_fin_list_at j.+1 idmap c)).
    + exact (inlist_map (fun p => list_map (sp_ins p) (fin_list j.+1 idmap)) _ _ IH).
Qed.

(** What a partition of [n.+1] elements was generated from. *)
Local Definition sp_last (n k : nat) : Type
  := match k with O => Empty | S j => SetPart n j end + SetPart n k * Fin k.

Local Definition sp_split {n k : nat} (p : SetPart n k)
  : match n with O => Unit | S m => sp_last m k end
  := match p in SetPart n k return match n with O => Unit | S m => sp_last m k end with
     | sp_nil => tt
     | @sp_new _ _ q => inl q
     | @sp_ins _ _ q b => inr (q, b)
     end.

(** The two constructors are injective and never agree. *)
Lemma sp_new_inj {n k : nat} (p q : SetPart n k)
  : sp_new p = sp_new q -> p = q.
Proof. intro e. exact (path_sum_inl _ (ap sp_split e)). Qed.

Lemma sp_ins_inj {n k : nat} (p q : SetPart n k) (b c : Fin k)
  : sp_ins p b = sp_ins q c -> (p = q) * (b = c).
Proof.
  intro e. pose proof (path_sum_inr _ (ap sp_split e)) as e'.
  exact (ap fst e', ap snd e').
Qed.

Lemma sp_new_ne_ins {n k : nat} (p : SetPart n k) (q : SetPart n k.+1)
    (b : Fin k.+1)
  : sp_new p <> sp_ins q b.
Proof. intro e. exact (inl_ne_inr _ _ (ap sp_split e)). Qed.

(** No partition is listed twice. *)
Theorem setparts_nodup (n k : nat) : list_nodup (setparts n k).
Proof.
  revert k. induction n as [| m IH]; intros [| j].
  - exact (fun h => h, tt).
  - exact tt.
  - exact tt.
  - refine (list_nodup_app _ _ _ (list_nodup_map sp_new sp_new_inj _ (IH j)) _).
    + intros x h1 h2.
      destruct (inlist_map' _ _ _ h1) as [p [e _]].
      destruct (inlist_concat_map sp_ins _ _ x h2) as [q [b [_ e']]].
      exact (sp_new_ne_ins p q b (e @ e'^)).
    + refine (list_nodup_concat_map sp_ins _ _ _ (IH j.+1%nat) _).
      * intros p q b c e. exact (sp_ins_inj p q b c e).
      * exact (nodup_fin_list j.+1%nat idmap (fun _ _ e => e)).
Qed.

(** * 3. The count *)

(** The Stirling numbers of the second kind, by the recurrence that
    counting [setparts] gives. *)
Fixpoint stirling2 (n k : nat) : nat
  := match n, k with
     | O, O => 1
     | O, S _ => 0
     | S _, O => 0
     | S m, S j => stirling2 m j + j.+1 * stirling2 m j.+1
     end.

(** The partitions of a 4-set: [B₄ = 1 + 7 + 6 + 1 = 15] (Hardy,
    section 4.4). *)
Example stirling2_bell_4
  : (stirling2 4 1 + stirling2 4 2 + stirling2 4 3 + stirling2 4 4 = 15)%nat
  := idpath.

(** Hardy's algorithm counts the partitions of [n] elements into [k]
    blocks by the Stirling numbers. *)
Theorem length_setparts (n k : nat) : length (setparts n k) = stirling2 n k.
Proof.
  revert k. induction n as [| m IH]; intros [| j]; try reflexivity.
  refine (length_app _ _ @ _).
  rewrite length_list_map, (length_concat_map_const _ j.+1%nat), IH, IH.
  - cbn. apply ap. apply nat_mul_comm.
  - intro p. rewrite length_list_map. apply length_fin_list.
Qed.

(** A partition has no more blocks than elements. *)
Lemma setpart_le {n k : nat} (p : SetPart n k) : (k <= n)%nat.
Proof.
  induction p as [| n k q IH | n k q IH b].
  - exact (leq_refl 0%nat).
  - exact (leq_succ IH).
  - exact (leq_succ_r IH).
Qed.

(** No block has more elements than the set. *)
Lemma length_sp_blocks_le {n k : nat} (p : SetPart n k) (b : Fin k)
  : (length (sp_blocks p b) <= n)%nat.
Proof.
  induction p as [| n k q IH | n k q IH c].
  - destruct b.
  - destruct b as [b | []]; cbn [sp_blocks].
    + rewrite length_list_map. exact (leq_succ_r (IH b)).
    + exact (leq_succ (leq_zero_l n)).
  - cbn [sp_blocks]. destruct (dec (b = c)) as [_ | _]; cbn [length].
    + rewrite length_list_map. exact (leq_succ (IH b)).
    + rewrite length_list_map. exact (leq_succ_r (IH b)).
Qed.

(** There is no partition into more blocks than elements. *)
Lemma setparts_nil_lt (n k : nat) (h : (n < k)%nat) : setparts n k = nil.
Proof.
  revert k h. induction n as [| m IH]; intros [| j] h.
  - destruct (not_lt_zero_r 0%nat h).
  - reflexivity.
  - destruct (not_lt_zero_r _ h).
  - change (list_map sp_new (setparts m j)
            ++ list_concat (list_map (fun p => list_map (sp_ins p) (fin_list j.+1 idmap))
                                     (setparts m j.+1)) = nil).
    rewrite (IH j (leq_pred' h)), (IH j.+1%nat (leq_succ_r (leq_pred' h))). reflexivity.
Qed.
