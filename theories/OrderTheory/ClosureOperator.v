(** Closure and kernel operators on a partial order: [IsClosureOperator
    c] (monotone, inflationary, idempotent) and [IsKernelOperator k]
    (monotone, deflationary, idempotent); closed elements and their
    characterisations; for a Galois connection l ⊣ u, u ∘ l is a
    closure operator, l ∘ u a kernel operator, and the closed elements
    are the image of u; a closure operator, corestricted to its closed
    elements, is the lower half of a Galois connection whose upper half
    is the inclusion.

    Original. Statement list from Mathlib Order.Closure
    (ClosureOperator, LowerAdjoint.closed, closure_le_closed_iff_le,
    here [le_closure_iff], GaloisConnection.closureOperator,
    closed_eq_range_close, ClosureOperator.gi), nothing copied.
    Mathlib's own le_closure_iff (x ≤ c y iff c x ≤ c y) is not
    stated; ClosureOperator.gi is a Galois insertion, of which only
    the connection is proved here; kernel operators are not in
    Order.Closure.

    Contents:
    1. Closure and kernel operators, propositions under Funext
    2. Closed elements
    3. From a Galois connection
    4. The Galois connection of a closure operator; an example

    Layer: OrderTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders.
From Quince.OrderTheory Require Import GaloisConnection.
Local Open Scope hierarchy_scope.

(** * 1. Closure and kernel operators *)

Class IsClosureOperator {X : Type} `{Le X} (c : X -> X) := {
  closure_monotone : forall x y : X, x ≤ y -> c x ≤ c y ;
  closure_le : forall x : X, x ≤ c x ;
  closure_idem : forall x : X, c (c x) = c x }.

Class IsKernelOperator {X : Type} `{Le X} (k : X -> X) := {
  kernel_monotone : forall x y : X, x ≤ y -> k x ≤ k y ;
  kernel_le : forall x : X, k x ≤ x ;
  kernel_idem : forall x : X, k (k x) = k x }.

Global Instance ishprop_isclosureoperator `{Funext} {X : Type} `{Le X} `{!IsPartialOrder X}
  (c : X -> X)
  : IsHProp (IsClosureOperator c).
Proof.
  apply hprop_allpath. intros [m l i] [m' l' i'].
  destruct (path_ishprop m m'), (path_ishprop l l'), (path_ishprop i i').
  reflexivity.
Qed.

Global Instance ishprop_iskerneloperator `{Funext} {X : Type} `{Le X} `{!IsPartialOrder X}
  (k : X -> X)
  : IsHProp (IsKernelOperator k).
Proof.
  apply hprop_allpath. intros [m l i] [m' l' i'].
  destruct (path_ishprop m m'), (path_ishprop l l'), (path_ishprop i i').
  reflexivity.
Qed.

(** * 2. Closed elements *)

Section Closed.

  Context {X : Type} `{Le X} `{!IsPartialOrder X} (c : X -> X) `{!IsClosureOperator c}.

  Definition is_closed (x : X) : Type := c x = x.

  Definition closed_closure (x : X) : is_closed (c x) := closure_idem x.

  Lemma closed_of_le (x : X) (p : c x ≤ x) : is_closed x.
  Proof. exact (antisymmetry le _ _ p (closure_le x)). Qed.

  Definition le_of_closed (x : X) (e : is_closed x) : c x ≤ x
    := transport (fun w => c x ≤ w) e (reflexivity (c x)).

  (** The closure of x is the least closed element above x. *)
  Lemma closure_le_closed (x y : X) (p : x ≤ y) (e : is_closed y) : c x ≤ y.
  Proof. exact (transport (fun w => c x ≤ w) e (closure_monotone x y p)). Qed.

  Lemma le_closure_iff (x y : X) (e : is_closed y) : (x ≤ y) <-> (c x ≤ y).
  Proof.
    split.
    - intro p. exact (closure_le_closed x y p e).
    - intro p. exact (transitivity (closure_le x) p).
  Qed.

End Closed.

(** * 3. From a Galois connection *)

Section FromGaloisConnection.

  Context {X Y : Type} `{Le X} `{Le Y} `{!IsPartialOrder X} `{!IsPartialOrder Y}
    (l : X -> Y) (u : Y -> X) (gc : is_galois_connection l u).

  Global Instance isclosureoperator_gc : IsClosureOperator (u o l).
  Proof.
    constructor.
    - intros x y p. exact (gc_monotone_u l u gc _ _ (gc_monotone_l l u gc _ _ p)).
    - exact (gc_le_u_l l u gc).
    - intro x. exact (ap u (gc_l_u_l l u gc x)).
  Qed.

  Global Instance iskerneloperator_gc : IsKernelOperator (l o u).
  Proof.
    constructor.
    - intros x y p. exact (gc_monotone_l l u gc _ _ (gc_monotone_u l u gc _ _ p)).
    - exact (gc_l_u_le l u gc).
    - intro y. exact (ap l (gc_u_l_u l u gc y)).
  Qed.

  (** The closed elements of u ∘ l are the values of u. *)
  Lemma closed_gc_iff (x : X) : is_closed (u o l) x <-> merely { y : Y & u y = x }.
  Proof.
    split.
    - intro e. exact (tr (l x; e)).
    - apply Trunc_rec. intros [y e]. destruct e. exact (gc_u_l_u l u gc y).
  Qed.

End FromGaloisConnection.

(** * 4. The Galois connection of a closure operator *)

Section ClosureGaloisConnection.

  Context {X : Type} `{Le X} `{!IsPartialOrder X} (c : X -> X) `{!IsClosureOperator c}.

  (** The closed elements, ordered as in X. *)
  Definition Closed : Type := { x : X & is_closed c x }.

  #[local] Instance le_closed : Le Closed := fun a b => a.1 ≤ b.1.

  Definition closure_to_closed (x : X) : Closed := (c x; closed_closure c x).

  Definition is_galois_connection_closure : is_galois_connection closure_to_closed pr1
    := fun x a => (snd (le_closure_iff c x a.1 a.2), fst (le_closure_iff c x a.1 a.2)).

End ClosureGaloisConnection.

Section Example.

  #[local] Instance le_bool_example : Le Bool := fun a b => implb a b = true.

  (** The constant map to the top is a closure operator. *)
  Example isclosureoperator_top : IsClosureOperator (fun _ : Bool => true).
  Proof.
    constructor.
    - intros _ _ _. reflexivity.
    - intro x. exact implb_true.
    - intro x. reflexivity.
  Qed.

  Example closure_top_closed : is_closed (fun _ : Bool => true) true := idpath.

End Example.
