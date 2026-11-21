(** Pullback squares of sets. The canonical pullback of [f : I -> K]
    and [g : J -> K] is [{(i, j) | f i = g j}] ([set_pb]); a commuting
    square [f ∘ k = g ∘ h] is a pullback ([IsSetPullback]) when its gap
    map ([set_gap]) into it is an equivalence, which an inverse over the
    two projections gives when [K] is a set ([issetpullback_build]).
    Swapping the components is an equivalence ([set_pb_flip]), so the
    transposed square of a pullback is one ([issetpullback_flip]).

    Original, for the pullback squares of Hyland, Johnstone and Pitts,
    "Tripos theory", Math. Proc. Camb. Phil. Soc. 88 (1980), 205-232,
    Definition 1.2 (ii) (d), p. 207, where "any pullback square" of sets
    is meant up to isomorphism.

    Contents:
    1. Pullback squares
    2. Examples

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.

(** * 1. Pullback squares *)

Section Pullbacks.

  Context {I J K Q : Type} (f : I -> K) (g : J -> K).

  (** The canonical pullback [{(i, j) | f i = g j}]. *)
  Definition set_pb : Type := {w : I * J & f (fst w) = g (snd w)}.

  (** The gap map of a commuting square [f ∘ k = g ∘ h]. *)
  Definition set_gap (k : Q -> I) (h : Q -> J) (c : forall q, f (k q) = g (h q)) : Q -> set_pb
    := fun q => ((k q, h q); c q).

  Definition IsSetPullback (k : Q -> I) (h : Q -> J) : Type
    := {c : forall q, f (k q) = g (h q) & IsEquiv (set_gap k h c)}.

End Pullbacks.

(** A square into a set is a pullback when the gap map has an inverse
    over the two projections. *)
Lemma issetpullback_build {I J K Q : Type} `{IsHSet K} {f : I -> K} {g : J -> K}
  {k : Q -> I} {h : Q -> J} (c : forall q, f (k q) = g (h q)) (u : set_pb f g -> Q)
  (uk : forall w, k (u w) = fst w.1) (uh : forall w, h (u w) = snd w.1)
  (ur : forall q, u (set_gap f g k h c q) = q)
  : IsSetPullback f g k h.
Proof.
  exists c. snapply (isequiv_adjointify _ u).
  - intro w. apply path_sigma_hprop. exact (path_prod' (uk w) (uh w)).
  - exact ur.
Qed.

Definition set_pb_flip {I J K : Type} (f : I -> K) (g : J -> K) : set_pb f g -> set_pb g f
  := fun w => ((snd w.1, fst w.1); w.2^).

Lemma isequiv_set_pb_flip {I J K : Type} (f : I -> K) (g : J -> K) : IsEquiv (set_pb_flip f g).
Proof.
  snapply (isequiv_adjointify _ (set_pb_flip g f)).
  - intros [w p]. exact (ap (exist _ w) (inv_V p)).
  - intros [w p]. exact (ap (exist _ w) (inv_V p)).
Qed.

(** The transposed square of a pullback is a pullback. *)
Lemma issetpullback_flip {I J K Q : Type} {f : I -> K} {g : J -> K} {k : Q -> I} {h : Q -> J}
  : IsSetPullback f g k h -> IsSetPullback g f h k.
Proof.
  intros [c e]. exists (fun q => (c q)^).
  exact (isequiv_compose (set_gap f g k h c) (set_pb_flip f g)
           (H := e) (H0 := isequiv_set_pb_flip f g)).
Qed.

(** * 2. Examples *)

Example set_gap_apply {I J K Q : Type} (f : I -> K) (g : J -> K) (k : Q -> I) (h : Q -> J)
  (c : forall q, f (k q) = g (h q)) (q : Q)
  : (set_gap f g k h c q).1 = (k q, h q) := idpath.

Example set_pb_flip_apply {I J K : Type} (f : I -> K) (g : J -> K) (w : set_pb f g)
  : (set_pb_flip f g w).1 = (snd w.1, fst w.1) := idpath.

(** A function and the identity: the square [f ∘ id = f ∘ id] over [f]
    and [id] is a pullback. *)
Example issetpullback_id {I K : Type} (f : I -> K)
  : IsSetPullback f (idmap : K -> K) idmap f.
Proof.
  exists (fun _ => idpath).
  snapply (isequiv_adjointify _ (fun w : set_pb f idmap => fst w.1)).
  - intros [[i j] p]. cbn in p. destruct p. reflexivity.
  - intro i. reflexivity.
Qed.
