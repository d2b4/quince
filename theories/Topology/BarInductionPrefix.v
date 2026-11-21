(** Monotone bar induction implies decidable bar induction. Given a
    decidable bar [C] inside an inductive family [B], the lists with a
    prefix in [C] form a monotone bar, and [B] or having such a prefix
    is inductive. Monotone bar induction in its two-family form then
    gives [B nil] or a prefix of [nil] in [C], which is [C nil] and so
    [B nil].

    Re-proved from Coq-HoTT Misc.BarInduction
    ([decidablebarinduction'_monotone_bar_induction'] to
    [decidable_bar_induction_monotone_bar_induction]); contributors per
    Coq-HoTT's history. Differences: the search for a prefix in [C] is
    the kernel's [decidable_exists_bounded_nat], not
    Misc.BoundedSearch's [decidable_search]; the two theorems are
    [decidablebarinduction'_monotonebarinduction'] and
    [decidablebarinduction_monotonebarinduction], with the
    underscores of upstream's names dropped. Split from
    [Topology/BarInduction].

    Layer: Topology.

    Provenance: Coq-HoTT; module HoTT.Misc.BarInduction
    (decidablebarinduction'_monotone_bar_induction' to
    decidable_bar_induction_monotone_bar_induction); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 328 upstream lines; adapted.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory.
From Quince.Topology Require Import BarInduction.

Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Open Scope list_scope.

(** A prefix of [l] in [C] is searched for below [length l]. *)
Definition decidable_prefix {A : Type} (C : list A -> Type)
  (dC : forall l, Decidable (C l)) (l : list A)
  : Decidable {n : nat & (n <= length l) * C (take n l)}.
Proof.
  refine (decidable_iff _ (decidable_exists_bounded_nat (length l).+1
                             (fun n => C (take n l)) _)).
  split; intros [n [hn c]]; exists n; split.
  2, 4: exact c.
  - exact (leq_pred' hn).
  - exact (leq_succ hn).
Defined. (* data: a decision procedure *)

Example decidable_prefix_two
  : match decidable_prefix (fun l : list nat => length l = 2) _ [5, 6, 7] with
    | inl t => t.1 | inr _ => 0 end = 2
  := idpath.

(** Having a prefix in [C] is closed under extension. *)
Definition isbarmonotone_prefix {A : Type} (C : list A -> Type)
  : IsBarMonotone (fun l => {n : nat & (n <= length l) * C (take n l)}).
Proof.
  intros l1 l2 [n (cn1, cn2)].
  exists n; split.
  - rewrite length_app; exact _.
  - exact (take_app l1 l2 cn1 # cn2).
Defined. (* data: the prefix found *)

(** A prefix of [l ++ [a]] in [C] is a prefix of [l] or the whole list. *)
Definition prefix_snoc {A : Type} (C : list A -> Type) (l : list A) (a : A)
  (p : {n : nat & (n <= length (l ++ [a])) * C (take n (l ++ [a]))})
  : {n : nat & (n <= length l) * C (take n l)} + C (l ++ [a]).
Proof.
  destruct p as [n [hn hc]].
  destruct (equiv_leq_lt_or_eq hn) as [hn1 | hn2]; clear hn.
  - left.
    assert (hln : n <= length l).
    { rewrite length_app, nat_add_comm in hn1. cbn in hn1; unfold "<" in hn1.
      exact (leq_pred' hn1). }
    exists n; split.
    + exact hln.
    + exact ((take_app l [a] hln)^ # hc).
  - right.
    refine ((take_length_leq _ _ _) # hc).
    by destruct hn2^.
Defined. (* data: the prefix found *)

(** For [C] inside an inductive [B], [B] or a prefix in [C] is inductive. *)
Definition isbarinductive_or_prefix {A : Type} (B C : list A -> Type)
  (sub : forall l, C l -> B l) (dC : forall l, Decidable (C l)) (indB : IsBarInductive B)
  : IsBarInductive (fun l => B l + {n : nat & (n <= length l) * C (take n l)}).
Proof.
  intros l hl.
  destruct (decidable_prefix C dC l) as [t | f].
  1: exact (inr t).
  left; apply indB.
  intro a; destruct (hl a) as [b | p].
  1: exact b.
  destruct (prefix_snoc C l a p) as [t | c].
  - contradiction (f t).
  - exact (sub _ c).
Defined. (* data: [B l] is computed from [indB] *)

(** A bar [C] gives the bar of lists with a prefix in [C]. *)
Definition isbar_prefix {A : Type} (C : list A -> Type) (barC : IsBar C)
  : IsBar (fun l => {n : nat & (n <= length l) * C (take n l)}).
Proof.
  intro s.
  pose (n := (barC s).1).
  exists n; exists n.
  split.
  - by rewrite length_list_restrict.
  - rewrite take_length_leq.
    1: exact (barC s).2.
    by rewrite length_list_restrict.
Defined. (* data: the restriction found *)

Definition decidablebarinduction'_monotonebarinduction' (A : Type)
  (MBI : MonotoneBarInduction' A)
  : DecidableBarInduction' A.
Proof.
  intros B C sub dC indB barC.
  destruct (MBI _ _ (fun l pl => inr pl) (isbarmonotone_prefix C)
              (isbarinductive_or_prefix B C sub dC indB) (isbar_prefix C barC))
    as [b0 | [n [hn hc]]].
  - exact b0.
  - exact (sub _ (take_nil _ # hc)).
Defined. (* data: [B nil] is computed from the principle *)

Definition decidablebarinduction_monotonebarinduction (A : Type)
  (MBI : MonotoneBarInduction A)
  : DecidableBarInduction A
  := fun B dec ind bar =>
       (decidablebarinduction'_monotonebarinduction' A
          (monotonebarinduction'_monotonebarinduction A MBI))
       B B (fun _ => idmap) dec ind bar.
