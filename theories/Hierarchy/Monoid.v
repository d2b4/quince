(** Semigroups, monoids and groups as property classes over an explicit
    operation, unit and inverse. A ring's carrier is a monoid twice,
    under addition and under multiplication, so these classes take the
    operation as an argument instead of reading it from an operation
    class; the ring classes in Ring.v pass [plus] and [mult].

    Re-proved from Coq-HoTT Classes.interfaces.abstract_algebra (the
    upper_classes section: IsSemiGroup through IsAbGroup) onto the
    Quince tower. Differences: the operation is an explicit argument
    where upstream has the SgOp, MonUnit and Inverse classes; the laws
    are stated directly, since the kernel has no Associative or
    LeftIdentity class; the derived lemmas are the ones Ring.v and
    Field.v use.

    Contents:
    1. Semigroups [IsSemiGroup], commutative semigroups
    2. Monoids [IsMonoid], commutative monoids; the unit is unique;
       left commutativity [commonoid_left_comm] and interchange
       [commonoid_interchange]
    3. Groups [IsGroup], abelian groups [IsAbGroup], the commutative
       monoid of an abelian group an instance; their lemmas
       (cancellation, inverses) are in Group.v
    4. Examples on [Bool]: disjunction, conjunction, exclusive or

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.abstract_algebra
    (`IsSemiGroup` through `IsAbGroup`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 463 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Notations.
Local Open Scope hierarchy_scope.

(** * 1. Semigroups *)

Class IsSemiGroup {A : Type} (op : A -> A -> A) := {
  sg_set :: IsHSet A ;
  sg_assoc : forall x y z : A, op x (op y z) = op (op x y) z }.

Class IsCommutativeSemiGroup {A : Type} (op : A -> A -> A) := {
  comsg_semigroup :: IsSemiGroup op ;
  comsg_comm : forall x y : A, op x y = op y x }.

Global Instance ishprop_issemigroup `{Funext} {A : Type} (op : A -> A -> A)
  : IsHProp (IsSemiGroup op).
Proof.
  apply hprop_allpath. intros [s a] [s' a'].
  destruct (path_ishprop s s'), (path_ishprop a a').
  reflexivity.
Qed.

Global Instance ishprop_iscommutativesemigroup `{Funext} {A : Type}
  (op : A -> A -> A)
  : IsHProp (IsCommutativeSemiGroup op).
Proof.
  apply hprop_allpath. intros [s c] [s' c'].
  destruct (path_ishprop s s'), (path_ishprop c c').
  reflexivity.
Qed.

(** * 2. Monoids *)

Class IsMonoid {A : Type} (op : A -> A -> A) (unit : A) := {
  monoid_semigroup :: IsSemiGroup op ;
  monoid_unit_l : forall x : A, op unit x = x ;
  monoid_unit_r : forall x : A, op x unit = x }.

Class IsCommutativeMonoid {A : Type} (op : A -> A -> A) (unit : A) := {
  commonoid_monoid :: IsMonoid op unit ;
  commonoid_comm : forall x y : A, op x y = op y x }.

Global Instance ishprop_ismonoid `{Funext} {A : Type} (op : A -> A -> A) (unit : A)
  : IsHProp (IsMonoid op unit).
Proof.
  apply hprop_allpath. intros [s l r] [s' l' r'].
  destruct (path_ishprop s s'), (path_ishprop l l'), (path_ishprop r r').
  reflexivity.
Qed.

Global Instance ishprop_iscommutativemonoid `{Funext} {A : Type}
  (op : A -> A -> A) (unit : A)
  : IsHProp (IsCommutativeMonoid op unit).
Proof.
  apply hprop_allpath. intros [m c] [m' c'].
  destruct (path_ishprop m m'), (path_ishprop c c').
  reflexivity.
Qed.

Definition iscommutativesemigroup_iscommutativemonoid {A : Type}
  {op : A -> A -> A} {unit : A} `{!IsCommutativeMonoid op unit}
  : IsCommutativeSemiGroup op
  := Build_IsCommutativeSemiGroup A op _ commonoid_comm.

Section MonoidLemmas.

  Context {A : Type} {op : A -> A -> A} {unit : A} `{!IsMonoid op unit}.

  (** A two-sided unit is unique. *)
  Lemma monoid_unit_unique (e : A)
      (l : forall x, op e x = x) (r : forall x, op x e = x)
    : e = unit.
  Proof.
    exact ((monoid_unit_r e)^ @ l unit).
  Qed.

End MonoidLemmas.

Section CommutativeMonoidLemmas.

  Context {A : Type} {op : A -> A -> A} {unit : A} `{!IsCommutativeMonoid op unit}.

  (** Left commutativity: the first two of three factors swap. *)
  Lemma commonoid_left_comm (x y z : A) : op x (op y z) = op y (op x z).
  Proof.
    exact (sg_assoc x y z @ ap (fun w => op w z) (commonoid_comm x y) @ (sg_assoc y x z)^).
  Qed.

  (** Interchange: the middle two of four factors swap. *)
  Lemma commonoid_interchange (a b c d : A) : op (op a b) (op c d) = op (op a c) (op b d).
  Proof.
    exact ((sg_assoc a b (op c d))^ @ ap (op a) (commonoid_left_comm b c d)
           @ sg_assoc a c (op b d)).
  Qed.

End CommutativeMonoidLemmas.

(** * 3. Groups *)

Class IsGroup {A : Type} (op : A -> A -> A) (unit : A) (inv : A -> A) := {
  group_monoid :: IsMonoid op unit ;
  group_inv_l : forall x : A, op (inv x) x = unit ;
  group_inv_r : forall x : A, op x (inv x) = unit }.

Class IsAbGroup {A : Type} (op : A -> A -> A) (unit : A) (inv : A -> A) := {
  abgroup_group :: IsGroup op unit inv ;
  abgroup_comm : forall x y : A, op x y = op y x }.

Global Instance ishprop_isgroup `{Funext} {A : Type}
  (op : A -> A -> A) (unit : A) (inv : A -> A)
  : IsHProp (IsGroup op unit inv).
Proof.
  apply hprop_allpath. intros [m l r] [m' l' r'].
  destruct (path_ishprop m m'), (path_ishprop l l'), (path_ishprop r r').
  reflexivity.
Qed.

Global Instance ishprop_isabgroup `{Funext} {A : Type}
  (op : A -> A -> A) (unit : A) (inv : A -> A)
  : IsHProp (IsAbGroup op unit inv).
Proof.
  apply hprop_allpath. intros [g c] [g' c'].
  destruct (path_ishprop g g'), (path_ishprop c c').
  reflexivity.
Qed.

(** The commutative monoid of an abelian group. It is an instance of
    low priority, so a file that sums in a group or module finds the
    monoid, and a structure that carries its own commutative monoid (a
    semiring's addition) is tried first. *)
Global Instance iscommutativemonoid_isabgroup {A : Type}
  {op : A -> A -> A} {unit : A} {inv : A -> A} `{!IsAbGroup op unit inv}
  : IsCommutativeMonoid op unit | 100
  := Build_IsCommutativeMonoid A op unit _ abgroup_comm.

(** * 4. Examples on [Bool] *)

(** Exclusive or, the addition of the two-element ring. *)
Definition xorb (a b : Bool) : Bool := if a then negb b else b.

Local Ltac bool_laws :=
  repeat (let b := fresh "b" in intro b; destruct b); reflexivity.

Example iscommutativemonoid_orb : IsCommutativeMonoid orb false.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * bool_laws.
    + bool_laws.
    + bool_laws.
  - bool_laws.
Qed.

Example iscommutativemonoid_andb : IsCommutativeMonoid andb true.
Proof.
  constructor.
  - constructor.
    + constructor.
      * exact _.
      * bool_laws.
    + bool_laws.
    + bool_laws.
  - bool_laws.
Qed.

(** The two-element group: every element is its own inverse. Used by
    Ring.v and Field.v, so a definition. *)
Definition isabgroup_xorb : IsAbGroup xorb false idmap.
Proof.
  constructor.
  - constructor.
    + constructor.
      * constructor.
        { exact _. }
        { bool_laws. }
      * bool_laws.
      * bool_laws.
    + bool_laws.
    + bool_laws.
  - bool_laws.
Qed.

Example xorb_true_true : xorb true true = false := idpath.
