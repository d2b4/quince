(** The axiom of choice for sets, as a proposition: for a relation
    [R] between sets [X] and [Y] with each [x] merely related to some
    [y], there merely is a function choosing one. Quince states it as
    the type [AxiomOfChoice], a proposition under Funext, and takes it
    as a hypothesis where needed; it adds no axiom. Under excluded
    middle the well-ordering theorem implies it: if [Y] merely injects
    into an ordinal, the [y] related to [x] whose image is least is
    unique, and unique choice picks it.

    Re-proved from Coq-HoTT Sets.AC ([Choice_type], [WO_AC]); Dominik
    Kirst. Coq-HoTT's class [Choice] and its [Axiom AC] are not ported:
    [AxiomOfChoice] is [Choice_type], used as a hypothesis. Its
    [InjectsInto X A] is the kernel's, from Spaces.Card, and its
    unique choice the kernel's [iota], from HIT.unique_choice.

    Contents:
    1. The axiom of choice, a proposition
    2. Well-ordering implies choice

    Layer: OrderTheory.
    Dependencies: Ordinal, OrdinalTrichotomy, WellFounded, Hierarchy
    Operations, Notations, Orders; HoTT Basics, Types,
    Universes.TruncType, Truncations.Core, ExcludedMiddle,
    HIT.unique_choice, Spaces.Card.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Universes.TruncType Truncations.Core
  ExcludedMiddle HIT.unique_choice Spaces.Card.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.OrderTheory Require Import WellFounded Ordinal OrdinalTrichotomy.
Local Open Scope hierarchy_scope.

(** * 1. The axiom of choice, a proposition *)

(** Every total relation between sets merely contains a function. *)
Definition AxiomOfChoice : Type
  := forall (X Y : HSet) (R : X -> Y -> HProp),
     (forall x, merely {y : Y & R x y}) -> merely {f : X -> Y & forall x, R x (f x)}.

Global Instance ishprop_axiomofchoice `{Funext} : IsHProp AxiomOfChoice.
Proof. unfold AxiomOfChoice. exact _. Qed.

(** Under choice, a total relation from [Bool] to [nat] merely
    contains a function. *)
Example choice_bool_nat (ac : AxiomOfChoice) (R : Bool -> nat -> HProp)
  (h : forall b, merely {n : nat & R b n})
  : merely {f : Bool -> nat & forall b, R b (f b)}
  := ac (Build_HSet Bool) (Build_HSet nat) R h.

(** * 2. Well-ordering implies choice *)

Theorem wellordering_choice `{ExcludedMiddle}
  : (forall X : HSet, merely {A : Ordinal & InjectsInto X A}) -> AxiomOfChoice.
Proof.
  intros wo X Y R hR.
  refine (Trunc_rec _ (wo Y)). intros [A hA].
  refine (Trunc_rec _ hA). intros [f hf].
  (* [y] is related to [x] and its image is least among those. *)
  pose (Q x y := merely (R x y * forall y', R x y'
                   -> merely ((f y < f y') + (f y = f y')))%type).
  assert (hQ : forall x, hunique (Q x)).
  { intros x. split.
    - pose (P a := Build_HProp (merely {y : Y & (f y = a) * R x y})%type).
      refine (Trunc_rec _ (ordinal_has_minimal_solutions P _)).
      + intros [a [Pa ha]]. revert Pa. apply Trunc_rec. intros [y [e Ry]].
        apply tr. exists y. apply tr. split; [exact Ry|].
        intros y' Ry'. destruct e. apply ha. exact (tr (y'; (idpath, Ry'))).
      + refine (Trunc_rec _ (hR x)). intros [y Ry].
        exact (tr (f y; tr (y; (idpath, Ry)))).
    - intros y y' hy hy'.
      revert hy. apply Trunc_rec. intros [Ry hy].
      revert hy'. apply Trunc_rec. intros [Ry' hy'].
      apply hf.
      refine (Trunc_rec _ (hy y' Ry')). intros [l | e]; [|exact e].
      refine (Trunc_rec _ (hy' y Ry)). intros [l' | e']; [|exact e'^].
      destruct (irreflexivity lt (f y) (transitivity l l')). }
  apply tr. exists (fun x => (iota (Q x) _ (hQ x)).1).
  intros x. destruct (iota (Q x) _ (hQ x)) as [y hy]. cbn.
  revert hy. apply Trunc_rec. intros [Ry _]. exact Ry.
Qed.
