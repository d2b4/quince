(** Actions of ∞-groups and automorphism ∞-groups. An action of an
    ∞-group [G] is a type family over its classifying space; the type
    acted on is the fibre over the base point, and an element of [G], a
    loop, acts on it by transport. The automorphism ∞-group of a type
    [X] has as classifying space the types merely equal to [X], pointed
    at [X]; under [Univalence] its elements are the self-equivalences of
    [X].

    Re-proved from Coq-HoTT Algebra.ooAction ([ooAction],
    [action_space]) and Algebra.Aut ([Aut]); the modules name no
    author. The action of an element by transport, its laws and the
    elements of [Aut X] as equivalences are added.

    Contents:
    1. Actions
    2. Automorphism ∞-groups

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.ooAction, Algebra.Aut; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 27 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import BAut.
From Quince.Algebra Require Import OoGroup.

(** * 1. Actions *)

Definition ooAction (G : ooGroup) : Type := classifying_space G -> Type.

Definition action_space {G : ooGroup} (X : ooAction G) : Type := X (point (classifying_space G)).

Coercion action_space : ooAction >-> Sortclass.

(** An element of [G] acts on the type acted on by transport. *)
Definition ooaction_act {G : ooGroup} (X : ooAction G) (g : G) (x : X) : X := transport X g x.

Section ActLaws.

  Context {G : ooGroup} (X : ooAction G).

  Lemma ooaction_act_1 (x : X) : ooaction_act X 1 x = x.
  Proof. reflexivity. Qed.

  Lemma ooaction_act_pp (g h : G) (x : X)
    : ooaction_act X (g @ h) x = ooaction_act X h (ooaction_act X g x).
  Proof. exact (transport_pp X g h x). Qed.

  Global Instance isequiv_ooaction_act (g : G) : IsEquiv (ooaction_act X g)
    := isequiv_transport X g.

End ActLaws.

(** The trivial action on a type [A]. *)
Definition trivial_ooaction (G : ooGroup) (A : Type) : ooAction G := fun _ => A.

Example trivial_ooaction_act (G : ooGroup) (A : Type) (g : G) (a : A)
  : ooaction_act (trivial_ooaction G A) g a = a
  := transport_const g a.

(** * 2. Automorphism ∞-groups *)

(** Its classifying space is connected: every type merely equal to [X]
    is merely equal to the base point. *)
Definition Aut (X : Type) : ooGroup.
Proof.
  snapply (Build_ooGroup (pBAut X)).
  refine (@conn_pointed_type (-1) (BAut X) (X; tr idpath) _).
  apply BuildIsSurjection. intros [Z p].
  strip_truncations. apply tr. exists tt.
  apply path_sigma_hprop. exact p^.
Defined. (* data: an ∞-group, whose classifying space is computed with *)

Example aut_point (X : Type) : (point (classifying_space (Aut X))).1 = X := idpath.

(** The elements of [Aut X] are the self-equivalences of [X]. *)
Definition equiv_aut `{Univalence} (X : Type) : Aut X <~> (X <~> X)
  := (path_baut (point (pBAut X)) (point (pBAut X)))^-1.

(** The tautological action of [Aut X] on [X]. *)
Definition aut_ooaction (X : Type) : ooAction (Aut X) := fun Z : BAut X => Z.1.

Example aut_ooaction_space (X : Type) : action_space (aut_ooaction X) = X := idpath.
