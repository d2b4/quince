(** Semialgebras of sets. A family [C] of subsets of [X] is a
    semialgebra when its membership is a proposition, it holds the meet
    of two members, and the complement of a member is a finite disjoint
    union of members ([IsSetSemialgebra]). A finite disjoint union is
    written, as in Measure/SetSemiring, as a disjoint sequence of
    members, here one that is [⊥] from some index on
    ([IsFiniteSplit]). Meeting the pieces of [V]'s complement with [U]
    splits [U \ V] into finitely many disjoint members
    ([semialgebra_diff]), so a semialgebra holding [⊥] is a semiring of
    sets ([issetsemiring_semialgebra]). An algebra of sets is a
    semialgebra, a complement being one piece
    ([issetsemialgebra_algebra]).

    Original, following Durrett, *Probability: Theory and Examples*
    (5th edition, version of 11 January 2019), section 1.1, p. 3, read
    in the extracted text: a semialgebra is closed under intersection,
    and the complement of a member is a finite disjoint union of
    members. Durrett asks nothing of membership; here it is a
    proposition, as Measure/SetSemiring asks.

    Contents:
    1. Semialgebras of sets
    2. A semialgebra holding [⊥] is a semiring
    3. Algebras of sets

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Subsets.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure SetAlgebra SetSemiring.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Semialgebras of sets *)

(** [D] splits [U \ V] into disjoint members of [C], all [⊥] from [N] on. *)
Definition IsFiniteSplit {X : Type} (C : (X -> HProp) -> Type) (U V : X -> HProp)
  (N : nat) (D : nat -> X -> HProp) : Type
  := (IsSemiringSplit C U V D * (forall n, (N <= n)%nat -> D n = ⊥))%type.

Class IsSetSemialgebra {X : Type} (C : (X -> HProp) -> Type) := {
  setsemialg_hprop :: forall U : X -> HProp, IsHProp (C U) ;
  setsemialg_meet : forall U V : X -> HProp, C U -> C V -> C (U ⊓ V) ;
  setsemialg_compl : forall U : X -> HProp, C U
                     -> merely {N : nat & {D : nat -> X -> HProp & IsFiniteSplit C ⊤ U N D}} }.

(** * 2. A semialgebra holding [⊥] is a semiring *)

Section Semialgebra.

  Context {X : Type} (C : (X -> HProp) -> Type) `{!IsSetSemialgebra C}.

  Theorem semialgebra_diff (U V : X -> HProp) (sU : C U) (sV : C V)
    : merely {N : nat & {D : nat -> X -> HProp & IsFiniteSplit C U V N D}}.
  Proof.
    pose proof (setsemialg_compl V sV) as w. strip_truncations.
    destruct w as [N [D [[[sD dD] eD] zD]]].
    refine (tr (N; (fun n => U ⊓ D n; (((fun n => setsemialg_meet U (D n) sU (sD n)), _, _), _)))).
    - exact (fun m n x u v => dD m n x (snd u) (snd v)).
    - intro x. split.
      + intro w. strip_truncations. destruct w as [n [u d]].
        exact (u, snd (fst (eD x) (tr (n; d)))).
      + intros [u nv]. pose proof (snd (eD x) (tt, nv)) as w. strip_truncations.
        exact (tr (w.1; (u, w.2))).
    - intros n l. rewrite (zD n l). apply path_subset; [intros x w; exact (snd w) | intros x []].
  Qed.

  Definition issetsemiring_semialgebra (b : C ⊥) : IsSetSemiring C.
  Proof.
    snapply Build_IsSetSemiring.
    - exact _.
    - exact b.
    - exact setsemialg_meet.
    - intros U V sU sV. pose proof (semialgebra_diff U V sU sV) as w. strip_truncations.
      exact (tr (w.2.1; fst w.2.2)).
  Qed.

End Semialgebra.

(** * 3. Algebras of sets *)

Global Instance issetsemialgebra_algebra {X : Type}
  (A : (X -> HProp) -> Type) `{!IsSetAlgebra A}
  : IsSetSemialgebra A.
Proof.
  snapply Build_IsSetSemialgebra.
  - exact _.
  - exact (setalg_meet A).
  - intros U aU. refine (tr (2%nat; (seq_two (complement U) ⊥; ((_, _, _), _)))).
    + exact (setalg_seq_two A _ _ (setalg_compl A U aU) setalg_bot).
    + exact (disjoint_seq_two _ _ (fun x _ b => b)).
    + intro x. split.
      * intro w. strip_truncations. destruct w as [[| [| n]] w]; [exact (tt, w) | destruct w | destruct w].
      * intro w. exact (tr (0%nat; snd w)).
    + intros [| [| n]] l; [destruct (not_lt_zero_r _ l) | destruct (not_lt_zero_r _ (leq_pred' l)) |].
      reflexivity.
Qed.

(** Every algebra holds [⊥], so it is a semiring through the semialgebra. *)
Example issetsemiring_semialgebra_algebra {X : Type}
  (A : (X -> HProp) -> Type) `{!IsSetAlgebra A}
  : IsSetSemiring A
  := issetsemiring_semialgebra A setalg_bot.

End Classical.
