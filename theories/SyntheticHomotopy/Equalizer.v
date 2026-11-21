(** The equalizer of two maps [f g : A -> B], the type of points of [A]
    with a path [f x = g x]. Maps [h : B -> B'] and [k : A -> A'] with
    homotopies [h o f == f' o k] and [h o g == g' o k] give a map of
    equalizers, an equivalence when [h] and [k] are.

    The kernel's [Coeq] is the dual construction.

    Adapted from Coq-HoTT (commit fd312335), module Limits.Equalizer
    (lines 1–32); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Limits.Equalizer; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 32 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.Sigma Types.Paths.

Local Open Scope path_scope.

(** Equalizers *)

Definition Equalizer {A B} (f g : A -> B)
  := {x : A & f x = g x}.

Definition functor_equalizer {A B A' B'} (f g : A -> B)
           (f' g' : A' -> B')
           (h : B -> B') (k : A -> A')
           (p : h o f == f' o k) (q : h o g == g' o k)
  : Equalizer f g -> Equalizer f' g'.
Proof.
  intros [x r].
  exists (k x).
  exact ((p x)^ @ (ap h r) @ (q x)).
Defined. (* data: a map; its values are computed with *)

Definition equiv_functor_equalizer {A B A' B'} (f g : A -> B)
           (f' g' : A' -> B')
           (h : B <~> B') (k : A <~> A')
           (p : h o f == f' o k) (q : h o g == g' o k)
  : Equalizer f g <~> Equalizer f' g'.
Proof.
  unfold Equalizer.
  srapply (equiv_functor_sigma' k).
  - intro a; cbn.
    refine (_ oE _).
    2: rapply (equiv_ap h).
    exact (equiv_concat_r (q a) _ oE equiv_concat_l (p a)^ _).
Defined. (* data: an equivalence; its map is computed with *)

(** The equalizer of the identity and the constant map at [O] on
    [nat] has [O] as a point, and the map of equalizers along
    identities keeps it. *)
Example functor_equalizer_zero
  : (functor_equalizer (idmap : nat -> nat) (fun _ => O) idmap (fun _ => O)
      idmap idmap (fun _ => 1) (fun _ => 1) (O; 1)).1 = O
  := idpath.

(** The map of equalizers acts on the point by [k] and on the path by [ap h] between [p] and [q]. *)
Example functor_equalizer_pr2 {A B A' B'} (f g : A -> B) (f' g' : A' -> B')
  (h : B -> B') (k : A -> A') (p : h o f == f' o k) (q : h o g == g' o k)
  (x : A) (r : f x = g x)
  : functor_equalizer f g f' g' h k p q (x; r) = (k x; (p x)^ @ ap h r @ q x)
  := idpath.
