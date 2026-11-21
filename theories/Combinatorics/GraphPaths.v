(** Graph paths: paths of edges in a directed graph.

    Translated from UniMath.Combinatorics.GraphPaths (Floris van Doorn, 2017)
    into the Coq-HoTT foundation.

    A graph has a vertex type V and an edge type E : V -> V -> Type.
    We define paths (finite sequences of composable edges), an induction
    principle, concatenation, reversal, and the symmetric closure of
    an edge relation. The concatenation of paths of fixed length,
    [gpaths_of_length_concat], is an original addition.

    Layer: Combinatorics (self-contained).

    Provenance: UniMath; module UniMath.Combinatorics.GraphPaths; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 79 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.

(** * Symmetric graphs *)

Definition IsSymmetric {V : Type} (E : V -> V -> Type) : Type :=
  forall u v, E u v <~> E v u.

(** * Paths of fixed length *)

Fixpoint gpaths_of_length {V : Type} (E : V -> V -> Type)
    (v w : V) (n : nat) {struct n} : Type :=
  match n with
  | O => v = w
  | S n' => { u : V & prod (E v u) (gpaths_of_length E u w n') }
  end.

(** Paths of lengths [m] and [n] join to one of length [m + n]. *)
Fixpoint gpaths_of_length_concat {V : Type} {E : V -> V -> Type} {u v w : V} {m n : nat}
  : gpaths_of_length E u v m -> gpaths_of_length E v w n -> gpaths_of_length E u w (m + n)
  := match m with
     | O => fun p q => transport (fun x => gpaths_of_length E x w n) p^ q
     | S m => fun p q => (p.1; (fst p.2, gpaths_of_length_concat (snd p.2) q))
     end.

Example gpaths_of_length_concat_edges {V : Type} {E : V -> V -> Type} {u v w : V}
  (e : E u v) (e' : E v w)
  : gpaths_of_length_concat (m := 1) (n := 1) (v; (e, idpath)) (w; (e', idpath))
    = (v; (e, (w; (e', idpath))))
  := idpath.

(** * Graph paths (existentially quantified length) *)

Definition gpaths {V : Type} (E : V -> V -> Type) (v w : V) : Type :=
  { n : nat & gpaths_of_length E v w n }.

Definition gnil {V : Type} {E : V -> V -> Type} (v : V)
  : gpaths E v v :=
  (O; idpath v).

Definition gcons {V : Type} {E : V -> V -> Type} {u v w : V}
    (e : E u v) (p : gpaths E v w) : gpaths E u w :=
  (S p.1; (v; pair e p.2)).

(** * Induction principle *)

Lemma gpaths_ind {V : Type} {E : V -> V -> Type} {w : V}
    (P : forall {u}, gpaths E u w -> Type)
    (Hnil : P (gnil w))
    (Hcons : forall {u v} (e : E u v) (p : gpaths E v w),
             P p -> P (gcons e p))
    {u : V} (p : gpaths E u w) : P p.
Proof.
  destruct p as [n p]. revert u p. induction n as [|n IH].
  - intros u p. destruct p. exact Hnil.
  - intros u p. destruct p as [v [e p]].
    apply (Hcons _ _ e (n; p)). apply IH.
Defined. (* computes: gfoldr, gconcat and greverse reduce through it *)

(** * Right fold *)

Definition gfoldr {V : Type} {E : V -> V -> Type} {w : V}
    {B : V -> Type} (f : forall u v, E u v -> B v -> B u)
    (b : B w) {u : V} (p : gpaths E u w) : B u.
Proof.
  revert u p. apply (@gpaths_ind V E w (fun u _ => B u)).
  - exact b.
  - intros u' v' e _ b'. exact (f u' v' e b').
Defined. (* data: its value is computed with *)

(** * Concatenation *)

Definition gconcat {V : Type} {E : V -> V -> Type} {u v w : V}
    (p : gpaths E u v) (q : gpaths E v w) : gpaths E u w :=
  gfoldr (fun u' v' e acc => gcons e acc) q p.

(** * Append a single edge *)

Definition gappend {V : Type} {E : V -> V -> Type} {u v w : V}
    (p : gpaths E u v) (e : E v w) : gpaths E u w :=
  gconcat p (gcons e (gnil w)).

(** * Reverse a path in a symmetric graph *)

Definition greverse {V : Type} {E : V -> V -> Type}
    (H : IsSymmetric E) {u v : V} (p : gpaths E u v)
  : gpaths E v u.
Proof.
  revert u p. apply gpaths_ind.
  - exact (gnil _).
  - intros u u' e _ q. exact (gappend q (H u u' e)).
Defined. (* data: its value is computed with *)

(** * Symmetric closure *)

Definition symmetric_closure {V : Type} (E : V -> V -> Type)
    (u v : V) : Type :=
  E u v + E v u.

Definition issymmetric_symmetric_closure {V : Type}
    (E : V -> V -> Type)
  : IsSymmetric (symmetric_closure E).
Proof.
  intros u v. apply equiv_sum_symm.
Defined. (* data: its value is computed with *)

(** Reverse a path in the symmetric closure. *)
Definition greverse_in_closure {V : Type} {E : V -> V -> Type}
    {u v : V} (p : gpaths (symmetric_closure E) u v)
  : gpaths (symmetric_closure E) v u :=
  greverse (issymmetric_symmetric_closure E) p.

(** Concatenation and reversal compute: two one-edge paths concatenate
    to the two-edge path, and reversing an edge of the symmetric closure
    takes it the other way. *)
Example gconcat_two_edges {V : Type} {E : V -> V -> Type} {u v w : V}
    (e : E u v) (e' : E v w)
  : gconcat (gcons e (gnil v)) (gcons e' (gnil w)) = gcons e (gcons e' (gnil w))
  := idpath.

Example greverse_in_closure_edge {V : Type} {E : V -> V -> Type} {u v : V} (e : E u v)
  : greverse_in_closure (gcons (inl e : symmetric_closure E u v) (gnil v))
    = gcons (inr e : symmetric_closure E v u) (gnil u)
  := idpath.
