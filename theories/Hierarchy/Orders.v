(** Equivalence relations and orders as property classes: equivalence
    relations over an explicit relation; preorders, partial orders and
    total orders over the [Le] class; strict orders over [Lt].

    Re-proved from Coq-HoTT Classes.interfaces.orders (PartialOrder,
    TotalOrder, StrictOrder) and Classes.interfaces.canonical_names
    (EquivRel) onto the Quince tower, on the kernel's Reflexive,
    Symmetric, Transitive, Irreflexive and AntiSymmetric. Differences:
    every class asks for a mere relation, so each is a proposition;
    totality is merely (x ≤ y or y ≤ x) where upstream's TotalRelation
    is an untruncated sum; the carrier of a partial order is proved a
    set, not assumed one.

    Contents:
    1. The kernel's relation classes are propositions
    2. Equivalence relations [IsEquivRel]
    3. Preorders [IsPreOrder]
    4. Partial orders [IsPartialOrder], whose carriers are sets, and
       their construction from the kernel's [PreOrder]
    5. Total orders [IsTotalOrder]
    6. Strict orders [IsStrictOrder], which are asymmetric
    7. Examples on [Unit]

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.orders and
    canonical_names; commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 199
    upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet.
From Quince.Hierarchy Require Import Operations Notations.
Local Open Scope hierarchy_scope.

(** * 1. The kernel's relation classes are propositions *)

Section KernelClasses.

  Context `{Funext} {A : Type} (R : Relation A) `{forall x y, IsHProp (R x y)}.

  Global Instance ishprop_reflexive : IsHProp (Reflexive R).
  Proof. unfold Reflexive. exact _. Qed.

  Global Instance ishprop_symmetric : IsHProp (Symmetric R).
  Proof. unfold Symmetric. exact _. Qed.

  Global Instance ishprop_transitive : IsHProp (Transitive R).
  Proof. unfold Transitive. exact _. Qed.

  Global Instance ishprop_irreflexive : IsHProp (Irreflexive R).
  Proof. unfold Irreflexive, Reflexive, complement. exact _. Qed.

  Global Instance ishprop_antisymmetric `{IsHSet A} : IsHProp (AntiSymmetric R).
  Proof. unfold AntiSymmetric. exact _. Qed.

End KernelClasses.

(** * 2. Equivalence relations *)

Class IsEquivRel {A : Type} (R : Relation A) := {
  equivrel_mere :: forall x y : A, IsHProp (R x y) ;
  equivrel_reflexive :: Reflexive R ;
  equivrel_symmetric :: Symmetric R ;
  equivrel_transitive :: Transitive R }.

Global Instance ishprop_isequivrel `{Funext} {A : Type} (R : Relation A)
  : IsHProp (IsEquivRel R).
Proof.
  apply hprop_allpath. intros [m r s t] [m' r' s' t'].
  destruct (path_ishprop m m'), (path_ishprop r r'),
    (path_ishprop s s'), (path_ishprop t t').
  reflexivity.
Qed.

(** Paths on a set form an equivalence relation. [Defined]: instance
    search may reach [IsHProp (x = y)] through it, and two such proofs
    agree, as [Measure/ExtendedSup]'s and [Topology/LinearFunctional]'s
    examples need, only when it reduces to the kernel's. *)
Global Instance isequivrel_paths (A : Type) `{IsHSet A} : IsEquivRel (@paths A).
Proof. constructor; exact _. Defined. (* computes: an HProp of paths built through it is compared by conversion, as in kernel_hprop_at (Topology/LinearFunctional) *)

(** * 3. Preorders *)

Class IsPreOrder (A : Type) `{Le A} := {
  preorder_mere :: forall x y : A, IsHProp (x ≤ y) ;
  preorder_reflexive :: Reflexive (A := A) le ;
  preorder_transitive :: Transitive (A := A) le }.

Global Instance ishprop_ispreorder `{Funext} {A : Type} `{Le A}
  : IsHProp (IsPreOrder A).
Proof.
  apply hprop_allpath. intros [m r t] [m' r' t'].
  destruct (path_ishprop m m'), (path_ishprop r r'), (path_ishprop t t').
  reflexivity.
Qed.

(** The kernel's bundled form, for files that quantify over it.
    [Defined]: [OrderTheory/DCPOs] types a DCPO's completeness through
    it, so [make_dcpo] needs it to reduce to the preorder it is given. *)
Global Instance preorder_le {A : Type} `{IsPreOrder A} : PreOrder (A := A) le.
Proof. constructor; exact _. Defined. (* computes: see the comment above *)

(** * 4. Partial orders *)

Class IsPartialOrder (A : Type) `{Le A} := {
  partial_order_preorder :: IsPreOrder A ;
  partial_order_antisymmetric :: AntiSymmetric (A := A) le }.

(** The carrier of a partial order is a set: paths are equivalent to
    the mere relation x ≤ y and y ≤ x. *)
Global Instance ishset_ispartialorder {A : Type} `{IsPartialOrder A} : IsHSet A.
Proof.
  exact (@ishset_hrel_subpaths A (fun x y => (x ≤ y) * (y ≤ x))
    (fun x => (reflexivity x, reflexivity x)) _
    (fun x y pq => antisymmetry le x y (fst pq) (snd pq))).
Qed.

Global Instance ishprop_ispartialorder `{Funext} {A : Type} `{Le A}
  : IsHProp (IsPartialOrder A).
Proof.
  apply hprop_allpath. intros [p a] [p' a'].
  pose proof (@ishset_ispartialorder A _ (Build_IsPartialOrder A _ p a)).
  destruct (path_ishprop p p'), (path_ishprop a a').
  reflexivity.
Qed.

(** A partial order from the kernel's [PreOrder] over an explicit
    relation, antisymmetry and mereness: the form the bundled records of
    [OrderTheory] are built in. *)
(** [Defined]: [OrderTheory/DCPOs]' [make_dcpo] builds a DCPO through
    it, and needs it, with [preorder_le], to reduce to the preorder it
    is given. *)
Definition ispartialorder_of_laws {A : Type} (R : Relation A)
    (pre : PreOrder R) (mere : forall x y : A, IsHProp (R x y))
    (anti : forall x y : A, R x y -> R y x -> x = y)
  : @IsPartialOrder A R.
Proof.
  split.
  - split.
    + exact mere.
    + exact (@PreOrder_Reflexive A R pre).
    + exact (@PreOrder_Transitive A R pre).
  - exact anti.
Defined. (* computes: make_dcpo (OrderTheory/DCPOs) types its completeness through the preorder and mereness projected from it *)

(** * 5. Total orders *)

Class IsTotalOrder (A : Type) `{Le A} := {
  total_order_partial_order :: IsPartialOrder A ;
  le_total : forall x y : A, merely (sum (x ≤ y) (y ≤ x)) }.

Global Instance ishprop_istotalorder `{Funext} {A : Type} `{Le A}
  : IsHProp (IsTotalOrder A).
Proof.
  apply hprop_allpath. intros [p t] [p' t'].
  destruct (path_ishprop p p'), (path_ishprop t t').
  reflexivity.
Qed.

(** * 6. Strict orders *)

Class IsStrictOrder (A : Type) `{Lt A} := {
  strict_order_mere :: forall x y : A, IsHProp (x < y) ;
  strict_order_irreflexive :: Irreflexive (A := A) lt ;
  strict_order_transitive :: Transitive (A := A) lt }.

Global Instance ishprop_isstrictorder `{Funext} {A : Type} `{Lt A}
  : IsHProp (IsStrictOrder A).
Proof.
  apply hprop_allpath. intros [m i t] [m' i' t'].
  destruct (path_ishprop m m'), (path_ishprop i i'), (path_ishprop t t').
  reflexivity.
Qed.

Global Instance asymmetric_isstrictorder {A : Type} `{IsStrictOrder A}
  : Asymmetric (A := A) lt.
Proof.
  intros x y p q. exact (irreflexivity x (transitivity p q)).
Qed.

(** * 7. Examples on [Unit] *)

Section Examples.

  #[local] Instance le_unit : Le Unit := fun _ _ => Unit.
  #[local] Instance lt_unit : Lt Unit := fun _ _ => Empty.

  Example isequivrel_unit : IsEquivRel (fun _ _ : Unit => Unit).
  Proof.
    constructor.
    - exact _.
    - intro x. exact tt.
    - intros x y _. exact tt.
    - intros x y z _ _. exact tt.
  Qed.

  Example ispreorder_unit : IsPreOrder Unit.
  Proof.
    constructor.
    - exact _.
    - intro x. exact tt.
    - intros x y z _ _. exact tt.
  Qed.

  Example ispartialorder_unit : IsPartialOrder Unit.
  Proof.
    constructor.
    - exact ispreorder_unit.
    - intros [] [] _ _. reflexivity.
  Qed.

  Example istotalorder_unit : IsTotalOrder Unit.
  Proof.
    constructor.
    - exact ispartialorder_unit.
    - intros x y. exact (tr (inl tt)).
  Qed.

  Example isstrictorder_unit : IsStrictOrder Unit.
  Proof.
    constructor.
    - exact _.
    - intros x e. exact e.
    - intros x y z e. elim e.
  Qed.

  Example ishset_unit_of_order : IsHSet Unit
    := @ishset_ispartialorder Unit le_unit ispartialorder_unit.

End Examples.
