(** Labels: for [α : nat -> option J] with equality on the set [J]
    decided by [ExcludedMiddle], [label_mask α j k] is [1] when
    [α k = Some j] and [0] otherwise, and [label_list α N] lists the
    labels of [0, ..., N - 1], each once ([label_list_spec]). Summing
    [Σ_{k < N, α k = j} c k] over that list, as [Combinatorics/ListSum]'s
    [list_sum] of a [list_map], gives [Σ_{k < N} c k] ([label_sum]).
    Michor's re-indexing of a partition of unity by its cover
    (Differential/PartitionCover) rests on it. Example: the labels
    [0, 0] give the list [0].

    Original, for Michor, *Topics in Differential Geometry* (AMS
    Graduate Studies in Mathematics 93, 2008), author's PDF, the end of
    the proof of Theorem 1.5 (p. 5).

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum List CRingTactic.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Derived Order Inequalities.

Local Open Scope hierarchy_scope.

(** * The list of labels below [N] *)

Section Labels.

  Context {J : Type} `{IsHSet J}.

  (** [1] if [i = j], else [0]. *)
  Definition label_delta `{lem : ExcludedMiddle} (i j : J) : R
    := match LEM (i = j) _ with inl _ => 1 | inr _ => 0 end.

  Lemma label_delta_eq `{lem : ExcludedMiddle} (i : J) : label_delta i i = 1.
  Proof.
    unfold label_delta. destruct (LEM (i = i) _) as [_ | n]; [reflexivity | destruct (n idpath)].
  Qed.

  Lemma label_delta_neq `{lem : ExcludedMiddle} (i j : J) (n : i <> j) : label_delta i j = 0.
  Proof.
    unfold label_delta. destruct (LEM (i = j) _) as [p | _]; [destruct (n p) | reflexivity].
  Qed.

  (** [1] if the [k]th label is [j], else [0]. *)
  Definition label_mask `{lem : ExcludedMiddle} (a : nat -> option J) (j : J) (k : nat) : R
    := match a k with Some i => label_delta i j | None => 0 end.

  Lemma label_mask_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> option J) (j : J) (k : nat) : 0 ≤ label_mask a j k.
  Proof.
    unfold label_mask, label_delta. destruct (a k) as [i |]; [| exact (Rle_refl 0)].
    destruct (LEM (i = j) _); [exact (Rlt_le_incl _ _ Rlt_0_1) | exact (Rle_refl 0)].
  Qed.

  (** How often [i] occurs in [l]. *)
  Definition label_count `{lem : ExcludedMiddle}
      (l : list J) (i : J) : R := list_sum (list_map (label_delta i) l).

  Lemma label_count_not_in `{lem : ExcludedMiddle} `{ua : Univalence}
      (l : list J) (i : J) (n : ~ InList i l) : label_count l i = 0.
  Proof.
    induction l as [| j l IH]; [reflexivity |].
    change (label_delta i j + label_count l i = 0).
    rewrite (label_delta_neq i j (fun p => n (inl p^))), (IH (fun h => n (inr h))). cring_paths.
  Qed.

  (** The labels of [0, ..., N - 1], each once. *)
  Fixpoint label_list `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> option J) (N : nat) : list J
    := match N with
       | O => nil
       | S N => match a N with
                | Some i => match LEM (label_count (label_list a N) i = 0) _ with
                            | inl _ => cons i (label_list a N)
                            | inr _ => label_list a N
                            end
                | None => label_list a N
                end
       end.

  (** Every label counts [0] or [1] times, and a label below [N] once. *)
  Lemma label_list_spec `{lem : ExcludedMiddle} `{ua : Univalence} (a : nat -> option J) (N : nat)
    : ((forall i, (label_count (label_list a N) i = 0) + (label_count (label_list a N) i = 1))
       * (forall k, (k < N)%nat
            -> match a k with
               | Some i => label_count (label_list a N) i = 1
               | None => Unit
               end))%type.
  Proof.
    induction N as [| N [h01 hlt]].
    - exact (fun _ => inl idpath, fun k hk => Empty_rec (not_lt_zero_r _ hk)).
    - cbn [label_list]. split.
      + intro i. destruct (a N) as [i0 |]; [| exact (h01 i)].
        destruct (LEM (label_count (label_list a N) i0 = 0) _) as [z | nz]; [| exact (h01 i)].
        change ((label_delta i i0 + label_count (label_list a N) i = 0)
                + (label_delta i i0 + label_count (label_list a N) i = 1)).
        destruct (LEM (i = i0) _) as [p | np].
        * destruct p. rewrite label_delta_eq, z. right. cring_paths.
        * rewrite (label_delta_neq i i0 np).
          destruct (h01 i) as [q | q]; rewrite q; [left | right]; cring_paths.
      + intros k hk. destruct (leq_succ_dichotomy hk) as [p | p].
        * destruct (path_nat_succ _ _ p). destruct (a k) as [i0 |]; [| exact tt].
          destruct (LEM (label_count (label_list a k) i0 = 0) _) as [z | nz].
          -- change (label_delta i0 i0 + label_count (label_list a k) i0 = 1).
             rewrite label_delta_eq, z. cring_paths.
          -- destruct (h01 i0) as [q | q]; [destruct (nz q) | exact q].
        * pose proof (hlt k p) as hk'. revert hk'. destruct (a k) as [i |]; [| intros; exact tt].
          intro hk'. destruct (a N) as [i0 |]; [| exact hk'].
          destruct (LEM (label_count (label_list a N) i0 = 0) _) as [z | nz]; [| exact hk'].
          change (label_delta i i0 + label_count (label_list a N) i = 1).
          rewrite (label_delta_neq i i0); [rewrite hk'; cring_paths |].
          intro e. destruct e. destruct (R1_neq_R0 (hk'^ @ z)).
  Qed.

  (** Summing [Σ_{k < N, α k = j} c k] over a list [l] in which each
      label below [N] occurs once gives [Σ_{k < N} c k], when [c k = 0]
      for the unlabelled [k]. *)
  Lemma label_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> option J) (c : nat -> R) (l : list J) (N : nat)
    (hc : forall k, (k < N)%nat
            -> match a k with Some i => label_count l i = 1 | None => c k = 0 end)
    : list_sum (list_map (fun j => sum_range (fun k => label_mask a j k * c k) N) l) = sum_range c N.
  Proof.
    induction N as [| N IH]; [exact (list_sum_map_zero l) |].
    change (list_sum (list_map (fun j => sum_range (fun k => label_mask a j k * c k) N
                               + label_mask a j N * c N) l) = sum_range c N + c N).
    rewrite list_sum_map_plus, (IH (fun k hk => hc k (leq_succ_r hk))), list_sum_map_mult_r.
    pose proof (hc N (leq_refl _)) as h. unfold label_mask. revert h.
    destruct (a N) as [i |]; intro h.
    - change (sum_range c N + label_count l i * c N = sum_range c N + c N).
      rewrite h. cring_paths.
    - rewrite h, list_sum_map_zero. cring_paths.
  Qed.

End Labels.

(** The labels [0, 0] give the list [0]. *)
Example label_list_example `{lem : ExcludedMiddle} `{ua : Univalence}
  : label_list (fun _ => Some 0%nat) 2 = cons 0%nat nil.
Proof.
  cbn [label_list].
  destruct (LEM (label_count nil 0%nat = 0) _) as [_ | n]; [| destruct (n idpath)].
  destruct (LEM (label_count (cons 0%nat nil) 0%nat = 0) _) as [z | _]; [| reflexivity].
  change (label_delta 0%nat 0%nat + 0 = 0) in z. rewrite label_delta_eq in z.
  destruct (R1_neq_R0 ((Rplus_0_r 1)^ @ z)).
Qed.
