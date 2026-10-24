(** Ultrafilters. A filter [F] on [X] is an ultrafilter
    ([IsUltrafilter]) when it is prime: if it holds the join of two
    subsets, it merely holds one of them. A type has ultrafilters
    ([HasUltrafilters]) when every filter on it is coarser than an
    ultrafilter, the ultrafilter principle for that type; it is a
    hypothesis, a weak form of choice, and no instance is given here;
    Topology/PrimeUltrafilter derives it from the prime filter principle for the
    subsets of the type.

    The point filters are ultrafilters, and so is the image of an
    ultrafilter under any map. An ultrafilter that holds the join of a
    list of subsets merely holds one of them ([ultrafilter_list_join]),
    and under [ExcludedMiddle] it holds each subset or its complement
    ([ultrafilter_compl]), the usual definition.

    The prime form is the class's field because [complement P] is a
    subset only under [Funext], which a class should not take
    (docs/standards/hierarchy.md).

    Original over Filter and FilterConstructions; the definitions are
    the textbook ones, as on the nLab page "compact space" (revised
    2025-08-18), section "Compactness via convergence", which uses them.

    Contents:
    1. Ultrafilters and the ultrafilter principle
    2. Point filters and images
    3. Joins along a list
    4. Complements
    5. Examples

    Layer: Topology.
    Dependencies: Filter, FilterConstructions; Hierarchy List,
    Operations, Notations, HPropLattice, Subsets, LatticeHom; HoTT
    Basics, Types, Truncations, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations HPropLattice Subsets LatticeHom.
From Quince.Topology Require Import Filter FilterConstructions.

Local Open Scope hierarchy_scope.

(** * 1. Ultrafilters and the ultrafilter principle *)

Class IsUltrafilter {X : Type} (F : (X -> HProp) -> HProp) := {
  ultrafilter_filter :: IsFilter F ;
  ultrafilter_prime : forall P Q : X -> HProp, F (P ⊔ Q) -> F P ⊔ F Q }.

Class HasUltrafilters (X : Type) :=
  ultrafilter_above : forall F : (X -> HProp) -> HProp, IsFilter F
    -> merely {G : (X -> HProp) -> HProp & (IsUltrafilter G * filter_le G F)%type}.

(** * 2. Point filters and images *)

Global Instance isultrafilter_point {X : Type} (x : X) : IsUltrafilter (filter_point x).
Proof.
  split; [exact _ | intros P Q pq; exact pq].
Defined. (* computes: isultrafilter_point_prime *)

Global Instance isultrafilter_image {X Y : Type} (f : X -> Y) (F : (X -> HProp) -> HProp)
  `{!IsUltrafilter F}
  : IsUltrafilter (filter_image f F).
Proof.
  split; [exact _ |]. intros P Q pq. exact (ultrafilter_prime (preimage f P) (preimage f Q) pq).
Qed.

(** * 3. Joins along a list *)

(** [list_join] is Hierarchy/LatticeHom's, at [X -> HProp]. *)

Lemma list_join_intro {X A : Type} (V : A -> X -> HProp) (l : list A) (x : X) (a : A)
  (i : InList a l) (v : V a x)
  : list_join V l x.
Proof.
  induction l as [| b l IH]; [destruct i |].
  destruct i as [p | i].
  - destruct p. exact (tr (inl v)).
  - exact (tr (inr (IH i))).
Qed.

Lemma ultrafilter_list_join {X A : Type} (F : (X -> HProp) -> HProp) `{!IsUltrafilter F}
  (V : A -> X -> HProp) (l : list A) (h : F (list_join V l))
  : merely {a : A & (InList a l * F (V a))%type}.
Proof.
  induction l as [| b l IH].
  - destruct (filter_not_bot F h).
  - pose proof (ultrafilter_prime _ _ h) as p. strip_truncations. destruct p as [p | p].
    + exact (tr (b; (inl idpath, p))).
    + refine (Trunc_functor (-1) _ (IH p)). intros [a [i v]]. exact (a; (inr i, v)).
Qed.

(** * 4. Complements *)

Lemma ultrafilter_compl `{ExcludedMiddle} `{Funext} {X : Type} (F : (X -> HProp) -> HProp)
  `{!IsUltrafilter F} (P : X -> HProp)
  : F P ⊔ F (complement P).
Proof.
  apply ultrafilter_prime, filter_forall; [exact _ |]. intro x.
  destruct (LEM (P x) _) as [p | n]; [exact (tr (inl p)) | exact (tr (inr n))].
Qed.

(** * 5. Examples *)

Example isultrafilter_point_prime {X : Type} (x : X) (P Q : X -> HProp)
  (pq : filter_point x (P ⊔ Q))
  : @ultrafilter_prime X (filter_point x) _ P Q pq = pq
  := idpath.

Example list_join_cons {X A : Type} (V : A -> X -> HProp) (a : A) (l : list A)
  : list_join V (cons a l) = V a ⊔ list_join V l
  := idpath.
