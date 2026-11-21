(** Three shapes of diagrams of types. A span [B <- A -> C] is a diagram
    over [span_graph], with a vertex for [A] and one for each of [B] and
    [C]; a parallel pair [f, g : A -> B] is a diagram over
    [parallel_pair_graph], and a map [q] out of [B] with [q o g == q o f]
    is a cocone over it; a sequence [X 0 -> X 1 -> ...] is a diagram over
    Categories/Chain's [nat_graph], with an edge [n -> S n]. Two
    sequences are equivalent once each step extends an equivalence
    at [n] to one at [S n] commuting with the maps ([equiv_sequence]).

    Adapted from Coq-HoTT (commit fd312335), modules Diagrams.Span (35
    lines), Diagrams.ParallelPair (34) and Diagrams.Sequence (52); the
    Coq-HoTT contributors. The modules are outside the closed core of
    Coq-HoTT (docs/standards/kernel.md), so they are re-proved here,
    over Combinatorics/Graph's [PreGraph]. Upstream's [sequence_graph]
    is Categories/Chain's [nat_graph], and its [parallel_pair_graph] is
    Combinatorics/Graph's, the same graphs, so they are not defined
    again.

    Contents:
    1. Spans
    2. Parallel pairs
    3. Sequences

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Diagrams.Span; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 35 upstream lines; adapted.

    Provenance: Coq-HoTT; module HoTT.Diagrams.ParallelPair (parallel_pair,
    the cocone; parallel_pair_graph covered by Combinatorics/Graph's
    `parallel_pair_graph`); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    34 upstream lines; adapted.

    Provenance: Coq-HoTT; module HoTT.Diagrams.Sequence (Sequence,
    Build_Sequence, equiv_sequence; sequence_graph covered by
    Categories/Chain's `nat_graph`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 52 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Chain.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv Cocone.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * 1. Spans *)

(** The graph of a span: [inl tt] is the apex, with an edge to each of
    [inr true] and [inr false]. *)
Definition span_graph : PreGraph.
Proof.
  snapply (Build_PreGraph (Unit + Bool)).
  intros [i|i] [j|j].
  2: exact Unit.
  all: exact Empty.
Defined. (* data: a graph; its edges are computed with *)

(** The span [B <- A -> C] of [f] and [g]. *)
Definition span {A B C : Type} (f : A -> B) (g : A -> C) : Diagram span_graph.
Proof.
  snapply Build_Diagram.
  - intros [i|i].
    + exact A.
    + exact (if i then B else C).
  - intros [i|i] [j|j] u; cbn; try contradiction.
    destruct j.
    + exact f.
    + exact g.
Defined. (* data: a diagram; its functions are computed with *)

Example span_arr_false {A B C : Type} (f : A -> B) (g : A -> C) (a : A)
  : @arr _ (span f g) (inl tt) (inr false) tt a = g a
  := idpath.

(** * 2. Parallel pairs *)

(** The parallel pair of [f] and [g]. *)
Definition parallel_pair {A B : Type} (f g : A -> B)
  : Diagram parallel_pair_graph.
Proof.
  snapply Build_Diagram.
  1: intros []; [exact A | exact B].
  intros [] [] []; [exact f | exact g].
Defined. (* data: a diagram; its functions are computed with *)

Example parallel_pair_arr {A B : Type} (f g : A -> B) (a : A)
  : @arr _ (parallel_pair f g) true false false a = g a
  := idpath.

(** A map coequalizing a parallel pair is a cocone over it. *)
Definition Build_parallel_pair_cocone {A B Q : Type} {f g : B -> A}
  (q : A -> Q) (Hq : q o g == q o f)
  : Cocone (parallel_pair f g) Q.
Proof.
  snapply Build_Cocone.
  1: intros []; [exact (q o f) | exact q].
  intros [] [] []; [reflexivity | exact Hq].
Defined. (* data: a cocone; its legs are computed with *)

Example parallel_pair_cocone_legs {A B Q : Type} {f g : B -> A}
  (q : A -> Q) (Hq : q o g == q o f) (b : B)
  : Build_parallel_pair_cocone q Hq true b = q (f b)
  := idpath.

(** * 3. Sequences *)

(** A sequence is a diagram over [nat_graph]. *)
Definition Sequence := Diagram nat_graph.

(** The sequence of the maps [f n : X n -> X (S n)]. *)
Definition Build_Sequence (X : nat -> Type) (f : forall n, X n -> X (S n))
  : Sequence.
Proof.
  snapply Build_Diagram.
  1: exact X.
  intros ? ? p.
  destruct p.
  apply f.
Defined. (* data: a sequence; its maps are computed with *)

Example Build_Sequence_arr (X : nat -> Type) (f : forall n, X n -> X (S n))
  (n : nat) (x : X n)
  : Build_Sequence X f _f (idpath (S n)) x = f n x
  := idpath.

(** Two sequences are equivalent when each step extends an equivalence
    of the [n]-th types to one of the next, commuting with the maps. *)
Definition equiv_sequence (D1 D2 : Sequence)
  (H0 : (D1 0) <~> (D2 0))
  (Hn : forall n (e : (D1 n) <~> (D2 n)),
    {e' : (D1 (S n)) <~> (D2 (S n)) &
      (D2 _f (idpath (S n))) o e == e' o (D1 _f (idpath (S n)))})
  : D1 ~d~ D2.
Proof.
  snapply (Build_diagram_equiv (Build_DiagramMap _ _)); intro n; simpl.
  - apply equiv_fun.
    induction n.
    + exact H0.
    + exact (Hn n IHn).1.
  - intros m q; destruct q.
    induction n; simpl.
    + exact (Hn 0 H0).2.
    + simple refine (Hn (S n) _).2.
  - induction n; simpl.
    + apply H0.
    + apply (Hn n _ ).1.
Defined. (* data: an equivalence of sequences; its maps are computed with *)

Example equiv_sequence_0 (D1 D2 : Sequence) (H0 : (D1 0) <~> (D2 0)) Hn (x : D1 0)
  : equiv_sequence D1 D2 H0 Hn 0 x = H0 x
  := idpath.
