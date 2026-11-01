(** Shattering and the Sauer-Shelah lemma for sets of patterns (see
    PatternCount). A set of patterns shatters a subset [B] of the
    points when every labelling of the points is matched on [B] by
    some pattern of the set; whether it does is decided by trying all
    patterns. Pajor's form of the Sauer-Shelah lemma: a set of patterns
    has at most as many members as there are subsets it shatters. So a
    set that shatters no subset of more than [d] of [m] points has at
    most [sum_{i <= d} C(m, i)] members.

    Original, following Shalev-Shwartz and Ben-David, Understanding
    Machine Learning (2014), authors' online copy: Definition 6.3
    (p. 69), read here for a set of patterns; the claim (6.3) and its
    proof by induction on the points, through the sets [Y0] and [Y1]
    (pp. 74-75); and the first bound of Lemma 6.10 (p. 74).

    Contents:
    1. Shattering
    2. Pajor's claim and the Sauer-Shelah bound

    Layer: Combinatorics.
    Dependencies: PatternCount, SubsetsBySize, FinSubsets,
    BinomialCoefficient, Hierarchy FinSets, FinSnoc, Operations,
    Notations, Monoid, RangeSum; HoTT Basics, Types, Truncations,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc Operations Notations Monoid
  RangeSum.
From Quince.Combinatorics Require Import FinSubsets BinomialCoefficient
  PatternCount SubsetsBySize.

(** The natural numbers as the carrier of the sums, as in
    [FinSubsets]. *)
#[local] Instance plus_nat_shattering : Plus nat := nat_add.
#[local] Instance zero_nat_shattering : Zero nat := O.

Local Open Scope nat_scope.

(** * 1. Shattering *)

Section Shattering.
  Context {m : nat}.

  (** [u] and [v] agree on the points of [B]. *)
  Definition agree_on (B u v : Fin m -> Bool) : Type
    := forall j, B j = true -> u j = v j.

  Definition agreeb (B u v : Fin m -> Bool) : Bool
    := negb (fin_any m (fun j => andb (B j) (xorb (u j) (v j)))).

  Lemma agreeb_agree_on (B u v : Fin m -> Bool) (h : agreeb B u v = true)
    : agree_on B u v.
  Proof.
    intros j hj.
    pose proof (fin_any_intro m (fun j => andb (B j) (xorb (u j) (v j))) j) as e.
    cbn beta in e. rewrite hj in e. unfold agreeb in h.
    destruct (u j), (v j); try reflexivity;
      rewrite (e idpath) in h; elim (false_ne_true h).
  Qed.

  Lemma agree_on_agreeb (B u v : Fin m -> Bool) (h : agree_on B u v)
    : agreeb B u v = true.
  Proof.
    unfold agreeb.
    remember (fin_any m (fun j => andb (B j) (xorb (u j) (v j)))) as t eqn:e.
    destruct t; [| reflexivity].
    destruct (fin_any_witness _ _ e) as [j k].
    destruct (andb_true_split _ _ k) as [k1 k2].
    rewrite (h j k1) in k2. destruct (v j); elim (false_ne_true k2).
  Qed.

  (** Definition 6.3, for a set [A] of patterns: every labelling [v]
      is matched on [B] by a member of [A]. *)
  Definition shatters (A : (Fin m -> Bool) -> Bool) (B : Fin m -> Bool) : Type
    := forall v : Fin m -> Bool,
       merely {u : Fin m -> Bool & ((A u = true) * agree_on B u v)%type}.

  Global Instance ishprop_shatters `{Funext} (A : (Fin m -> Bool) -> Bool)
    (B : Fin m -> Bool)
    : IsHProp (shatters A B)
    := _.

  Definition shattersb (A : (Fin m -> Bool) -> Bool) (B : Fin m -> Bool) : Bool
    := pattern_all m (fun v => pattern_any m (fun u => andb (A u) (agreeb B u v))).

  Lemma shattersb_shatters `{Funext} (A : (Fin m -> Bool) -> Bool)
    (B : Fin m -> Bool) (h : shattersb A B = true)
    : shatters A B.
  Proof.
    intros v.
    destruct (pattern_any_witness _ _ (pattern_all_elim _ _ h v)) as [u k].
    destruct (andb_true_split _ _ k) as [k1 k2].
    exact (tr (u; (k1, agreeb_agree_on _ _ _ k2))).
  Qed.

  Lemma shatters_shattersb `{Funext} (A : (Fin m -> Bool) -> Bool)
    (B : Fin m -> Bool) (h : shatters A B)
    : shattersb A B = true.
  Proof.
    apply pattern_all_intro. intros v.
    pose proof (h v) as t. strip_truncations. destruct t as [u [k1 k2]].
    apply (pattern_any_intro _ _ u).
    rewrite k1, (agree_on_agreeb _ _ _ k2). reflexivity.
  Qed.

  Global Instance decidable_shatters `{Funext} (A : (Fin m -> Bool) -> Bool)
    (B : Fin m -> Bool)
    : Decidable (shatters A B).
  Proof.
    remember (shattersb A B) as b eqn:e. destruct b.
    - exact (inl (shattersb_shatters A B e)).
    - right. intros s. exact (false_ne_true (e^ @ shatters_shattersb A B s)).
  Defined. (* data: the decision *)

  (** The number of subsets [A] shatters. *)
  Definition nshattered (A : (Fin m -> Bool) -> Bool) : nat
    := npatterns m (shattersb A).

End Shattering.

(** The threshold patterns on three points, [000], [001], [011] and
    [111], shatter the empty set and each single point, and no two
    points. *)
Definition thresholds3 (u : Fin 3 -> Bool) : Bool
  := andb (implb (u (inl (inl (inr tt)))) (u (inl (inr tt))))
          (implb (u (inl (inr tt))) (u (inr tt))).

Example nshattered_thresholds3
  : (npatterns 3 thresholds3, nshattered thresholds3) = (4, 4)
  := idpath.
(** * 2. Pajor's claim and the Sauer-Shelah bound *)

(** The sets [Y0] and [Y1] of the proof of Lemma 6.10 shatter, with the
    last point left out or added. *)
Lemma shatters_snoc_false {m : nat} (A : (Fin (S m) -> Bool) -> Bool)
  (B : Fin m -> Bool)
  (h : shatters (fun w => orb (A (fin_snoc w false)) (A (fin_snoc w true))) B)
  : shatters A (fin_snoc B false).
Proof.
  intros v. pose proof (h (fun j => v (inl j))) as t. strip_truncations.
  destruct t as [w [k1 k2]]. apply tr.
  destruct (orb_true_split _ _ k1) as [k | k];
    [exists (fin_snoc w false) | exists (fin_snoc w true)];
    refine (k, _); intros [j | []] hj;
    solve [exact (k2 j hj) | elim (false_ne_true hj)].
Qed.

Lemma shatters_snoc_true {m : nat} (A : (Fin (S m) -> Bool) -> Bool)
  (B : Fin m -> Bool)
  (h : shatters (fun w => andb (A (fin_snoc w false)) (A (fin_snoc w true))) B)
  : shatters A (fin_snoc B true).
Proof.
  intros v. pose proof (h (fun j => v (inl j))) as t. strip_truncations.
  destruct t as [w [k1 k2]]. destruct (andb_true_split _ _ k1) as [kf kt].
  apply tr. exists (fin_snoc w (v (inr tt))). refine (_, _).
  - destruct (v (inr tt)); assumption.
  - intros [j | []] hj; [exact (k2 j hj) | reflexivity].
Qed.

(** Claim (6.3) of the proof of Lemma 6.10: a set of patterns has at
    most as many members as there are subsets it shatters. *)
Theorem pajor `{Funext} (m : nat) (A : (Fin m -> Bool) -> Bool)
  : npatterns m A <= nshattered A.
Proof.
  induction m as [| m IH].
  - apply bool_nat_le. intros a. apply shatters_shattersb. intros v.
    exact (tr (_; (a, fun j => Empty_rec j))).
  - change (npatterns m (fun w => A (fin_snoc w false))
            + npatterns m (fun w => A (fin_snoc w true)) <= nshattered A).
    rewrite npatterns_or_and.
    refine (leq_trans (nat_add_monotone (IH _) (IH _)) _).
    apply nat_add_monotone; apply npatterns_le; intros B k;
      apply shatters_shattersb;
      [apply shatters_snoc_false | apply shatters_snoc_true];
      exact (shattersb_shatters _ _ k).
Qed.
(** The Sauer-Shelah bound of Lemma 6.10, for a set of patterns: if
    no subset of more than [d] points is shattered, there are at most
    [sum_{i <= d} C(m, i)] patterns. *)
Theorem sauer_shelah `{Funext} (m d : nat) (A : (Fin m -> Bool) -> Bool)
  (hd : forall B, shatters A B -> subset_size B <= d)
  : npatterns m A <= sum_range (nat_choose m) (S d).
Proof.
  rewrite <- count_size_le. refine (leq_trans (pajor m A) _).
  apply npatterns_le. intros B k. unfold size_le.
  destruct (dec _) as [_ | n]; [reflexivity |].
  elim (n (hd B (shattersb_shatters _ _ k))).
Qed.
