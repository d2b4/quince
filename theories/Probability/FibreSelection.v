(** Selections of indices by label, for grouping an independent
    sequence. A labelling [c] of the indices by natural numbers gives,
    for each label [i], the selection of the indices labelled [i]
    ([fibre_sel]), and for a selection [s] of labels below [N], the
    selection of the indices whose label it selects ([label_sel]). The
    product over the selected labels of the products over their indices
    is the product over [label_sel] ([sel_prod_fibres]), by splitting a
    product over two disjoint selections ([sel_prod_union]).

    Original.

    Contents:
    1. Selections by label
    2. Products over labels

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Probability Require Import FiniteSelection.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Selections by label *)

(** The indices labelled [i]. *)
Definition fibre_sel (c : nat -> nat) (i : nat) : nat -> Bool
  := fun j => if dec (c j = i) then true else false.

(** The indices whose label is below [N] and selected by [s]. *)
Definition label_sel (c : nat -> nat) (s : nat -> Bool) (N : nat) : nat -> Bool
  := fun j => if dec (c j < N)%nat then s (c j) else false.

Example fibre_sel_at : fibre_sel (fun j => j) 2 2 = true := idpath.

Example label_sel_at : label_sel (fun j => j) (fun _ => true) 3 1 = true := idpath.

Lemma fibre_sel_true (c : nat -> nat) (i j : nat) (t : fibre_sel c i j = true) : c j = i.
Proof.
  unfold fibre_sel in t. destruct (dec (c j = i)) as [e | _]; [exact e | exact (Empty_rec (false_ne_true t))].
Qed.

Lemma fibre_sel_self (c : nat -> nat) (j : nat) : fibre_sel c (c j) j = true.
Proof. unfold fibre_sel. destruct (dec (c j = c j)) as [_ | ne]; [reflexivity | destruct (ne idpath)]. Qed.

(** * 2. Products over labels *)

(** A product over two disjoint selections splits. *)
Lemma sel_prod_union (q : nat -> R) (u v : nat -> Bool) (n : nat)
  (d : forall j, (j < n)%nat -> u j = true -> v j = true -> Empty)
  : sel_prod q (fun j => if u j then true else v j) n = sel_prod q u n * sel_prod q v n.
Proof.
  induction n as [| n IH].
  - cbn. cring_paths.
  - cbn [sel_prod]. rewrite (IH (fun j l => d j (leq_succ_r l))).
    pose proof (d n (leq_refl _)) as dn.
    destruct (u n), (v n).
    + destruct (dn idpath idpath).
    + cring_paths.
    + cring_paths.
    + cring_paths.
Qed.

(** The product over the labels of the products over their indices is
    the product over the indices of the selected labels. *)
Lemma sel_prod_fibres (q : nat -> R) (c : nat -> nat) (s : nat -> Bool) (n N : nat)
  : sel_prod (fun k => sel_prod q (fibre_sel c k) n) s N = sel_prod q (label_sel c s N) n.
Proof.
  induction N as [| N IH].
  - cbn [sel_prod]. symmetry. apply sel_prod_none. intros j _. unfold label_sel.
    destruct (dec (c j < 0)%nat) as [l | _]; [destruct (not_lt_zero_r _ l) | reflexivity].
  - cbn [sel_prod]. rewrite IH. recall (s N) as b eqn:e. rewrite e. destruct b.
    + rewrite <- sel_prod_union.
      * apply sel_prod_ext. intros j _. unfold label_sel, fibre_sel.
        destruct (dec (c j < N.+1)%nat) as [l | nl];
          destruct (dec (c j < N)%nat) as [l' | nl'];
          destruct (dec (c j = N)) as [p | np].
        all: first [ reflexivity | (destruct (s (c j)); reflexivity) | (rewrite p, e; reflexivity)
                   | destruct (nl (leq_succ_r l')) | (destruct p; destruct (nl (leq_refl _)))
                   | (destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [a | a];
                      [destruct (nl' a) | destruct (np a)]) ].
      * intros j _ t1 t2. pose proof (fibre_sel_true c N j t2) as p. unfold label_sel in t1.
        destruct (dec (c j < N)%nat) as [l | _]; [| exact (false_ne_true t1)].
        rewrite p in l. exact (lt_irrefl _ l).
    + rewrite Rmult_1_r. apply sel_prod_ext. intros j _. unfold label_sel.
      destruct (dec (c j < N.+1)%nat) as [l | nl]; destruct (dec (c j < N)%nat) as [l' | nl'].
      * reflexivity.
      * destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [a | a]; [destruct (nl' a) |].
        rewrite a. exact e^.
      * destruct (nl (leq_succ_r l')).
      * reflexivity.
Qed.

End Classical.
