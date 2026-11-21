(** Bar induction. A family [B] on lists over [A] is a bar when every
    sequence [nat -> A] has a restriction in [B], a uniform bar when the
    lengths needed are bounded, inductive when [B] holds of a list as
    soon as it holds of each one-step extension, and monotone when it is
    closed under extension. Bar induction concludes [B nil] from an
    inductive bar, in a full, a monotone and a decidable form, each also
    stated for two families, and decidable bar induction may be stated
    for families of propositions. [Topology/BarInductionPrefix] shows
    that monotone bar induction implies decidable bar induction.

    Re-proved from Coq-HoTT Misc.BarInduction ([IsBar] to
    [decidablebarinduction_hpropdecidablebarinduction]); contributors per
    Coq-HoTT's history. Differences: [IsInductive], [IsMonotone] and
    [IsMonotoneSingleton] are [IsBarInductive], [IsBarMonotone] and
    [IsBarMonotoneSingleton].

    Contents:
    1. Bars, inductive and monotone families
    2. The forms of bar induction

    Layer: Topology.

    Provenance: Coq-HoTT; module HoTT.Misc.BarInduction (IsBar to
    decidablebarinduction_hpropdecidablebarinduction); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 328 upstream lines; adapted.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Truncations.Core Spaces.Nat.Core.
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
