(** Bar induction. A family [B] on lists over [A] is a bar when every
    sequence [nat -> A] has a restriction in [B], a uniform bar when the
    lengths needed are bounded, inductive when [B] holds of a list as
    soon as it holds of each one-step extension, and monotone when it is
    closed under extension. Bar induction concludes [B nil] from an
    inductive bar, in a full, a monotone and a decidable form, each also
    stated for two families; monotone bar induction implies decidable
    bar induction, and decidable bar induction may be stated for
    families of propositions.

    Re-proved from Coq-HoTT Misc.BarInduction ([IsBar] to
    [decidable_bar_induction_monotone_bar_induction]); contributors per
    Coq-HoTT's history. Differences: [IsInductive], [IsMonotone] and
    [IsMonotoneSingleton] are [IsBarInductive], [IsBarMonotone] and
    [IsBarMonotoneSingleton]; the search for a prefix in [C] is the
    kernel's [decidable_exists_bounded_nat], not Misc.BoundedSearch's
    [decidable_search].

    Contents:
    1. Bars, inductive and monotone families
    2. The forms of bar induction
    3. Monotone bar induction implies decidable bar induction

    Layer: Topology.
    Dependencies: HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core,
    Hierarchy List.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListTheory.

Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Open Scope list_scope.

(** * 1. Bars, inductive and monotone families *)

(** Every sequence has a restriction in [B]. *)
Definition IsBar {A : Type} (B : list A -> Type) : Type
  := forall s : nat -> A, {n : nat & B (list_restrict s n)}.

(** A bar with a bound on the lengths of the restrictions needed. *)
Definition IsUniformBar {A : Type} (B : list A -> Type) : Type
  := {M : nat & forall s : nat -> A, {n : nat & (n <= M) * B (list_restrict s n)}}.

Example isbar_const_unit (A : Type) : IsBar (fun _ : list A => Unit)
  := fun _ => (0; tt).

Example isuniformbar_const_unit (A : Type) : IsUniformBar (fun _ : list A => Unit)
  := (0; fun _ => (0; (leq_refl 0, tt))).

(** [B] holds of a list when it holds of each one-step extension. *)
Definition IsBarInductive {A : Type} (B : list A -> Type) : Type
  := forall l : list A, (forall a : A, B (l ++ [a])) -> B l.

(** [B] is closed under extension. *)
Definition IsBarMonotone {A : Type} (B : list A -> Type) : Type
  := forall l1 l2 : list A, B l1 -> B (l1 ++ l2).

Example isbarmonotone_length_pos (A : Type)
  : IsBarMonotone (fun l : list A => 0 < length l).
Proof.
  intros l1 l2 h; rewrite length_app; exact _.
Defined. (* data: an inequality of [nat] *)

Definition IsBarMonotoneSingleton {A : Type} (B : list A -> Type) : Type
  := forall (l : list A) (a : A), B l -> B (l ++ [a]).

Definition isbarmonotone_isbarmonotonesingleton {A : Type} (B : list A -> Type)
  (mon : IsBarMonotoneSingleton B)
  : IsBarMonotone B.
Proof.
  intros l1 l2; induction l2 as [|a l2 IHl2] in l1 |- *.
  - by rewrite app_nil.
  - intro h.
    rewrite (app_assoc l1 [a] l2).
    apply IHl2, mon, h.
Defined. (* data: [B] need not be a family of propositions *)

(** * 2. The forms of bar induction *)

Definition DecidableBarInduction (A : Type) : Type
  := forall (B : list A -> Type) (dec : forall l, Decidable (B l))
       (ind : IsBarInductive B) (bar : IsBar B), B nil.

Definition MonotoneBarInduction (A : Type) : Type
  := forall (B : list A -> Type) (mon : IsBarMonotone B)
       (ind : IsBarInductive B) (bar : IsBar B), B nil.

Definition BarInduction (A : Type) : Type
  := forall (B : list A -> Type) (ind : IsBarInductive B) (bar : IsBar B), B nil.

(** The forms for two families: [B] inductive, and a bar [C] inside it. *)
Definition DecidableBarInduction' (A : Type) : Type
  := forall (B C : list A -> Type) (sub : forall l, C l -> B l)
       (dC : forall l, Decidable (C l)) (ind : IsBarInductive B) (bar : IsBar C),
       B nil.

Definition MonotoneBarInduction' (A : Type) : Type
  := forall (B C : list A -> Type) (sub : forall l, C l -> B l)
       (monC : IsBarMonotone C) (indB : IsBarInductive B) (barC : IsBar C),
       B nil.

Definition BarInduction' (A : Type) : Type
  := forall (B C : list A -> Type) (sub : forall l, C l -> B l)
       (indB : IsBarInductive B) (barC : IsBar C),
       B nil.

Definition barinduction'_barinduction (A : Type) (BI : BarInduction A)
  : BarInduction' A
  := fun B C sub indB barC => BI B indB (fun s => ((barC s).1; sub _ (barC s).2)).

Definition monotonebarinduction'_monotonebarinduction (A : Type)
  (MBI : MonotoneBarInduction A)
  : MonotoneBarInduction' A.
Proof.
  intros B C sub monC indB barC.
  pose (P := fun v => forall w, B (v ++ w)).
  apply (MBI P).
  - intros u v H w.
    by rewrite <- app_assoc.
  - intros l1 H [|a l2].
    + apply indB.
      intro a.
      specialize (H a nil).
      by rewrite app_nil in *.
    + specialize (H a l2).
      by rewrite <- app_assoc in H.
  - intro s.
    exists (barC s).1.
    intro w.
    apply sub, monC, barC.
Defined. (* data: [B nil] is computed from the principle *)

(** Decidable bar induction for families of propositions, which is a
    proposition, and gives the general form. *)
Definition HPropDecidableBarInduction (A : Type) : Type
  := forall (B : list A -> Type) (prop : forall l, IsHProp (B l))
       (dec : forall l, Decidable (B l)) (ind : IsBarInductive B) (bar : IsBar B),
       B nil.

Definition ishprop_hpropdecidablebarinduction `{Funext} (A : Type)
  : IsHProp (HPropDecidableBarInduction A)
  := _.

Definition decidablebarinduction_hpropdecidablebarinduction (A : Type)
  (pDBI : HPropDecidableBarInduction A)
  : DecidableBarInduction A.
Proof.
  intros P dP iP bP.
  apply merely_inhabited_iff_inhabited_stable.
  rapply (pDBI (fun l => merely (P l))).
  - intros l q.
    refine (tr (iP _ _)).
    intro a; apply merely_inhabited_iff_inhabited_stable, (q a).
  - intros s.
    exists (bP s).1.
    exact (tr (bP s).2).
Defined. (* data: [B nil] is computed from the principle *)

(** * 3. Monotone bar induction implies decidable bar induction *)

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
