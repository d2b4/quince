(** Semirings, rings, commutative rings and integral domains as
    property classes over the operation classes [Plus], [Mult], [Zero],
    [One] and [Neg], built from the monoid and group classes of
    Monoid.v applied to [plus] and [mult].

    Re-proved from Coq-HoTT Classes.interfaces.abstract_algebra (the
    upper_classes section: IsSemiCRing, IsRing, IsCRing,
    IsIntegralDomain) onto the Quince tower. Differences: the semiring
    is not commutative, with both distributive laws and both absorption
    laws, as in Mathlib, where upstream's IsSemiCRing has commutative
    multiplication and the left laws only; the ring is upstream's
    IsRing, which is not commutative either and has both distributive
    laws; the commutative ring is a ring with commutative multiplication
    rather than a second definition; an integral domain's zero-product
    law is Mathlib's, x * y = 0 -> merely (x = 0 or y = 0), where
    upstream's NoZeroDivisors is its negative form.

    Contents:
    1. Semirings [IsSemiRing]
    2. Rings [IsRing]; a ring is a semiring; negation lemmas
    3. Commutative rings [IsCommutativeRing]; interchange of products
    4. Integral domains [IsIntegralDomain]; cancellation
    5. Examples on [Bool]: the Boolean semiring, the two-element ring

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Classes.interfaces.abstract_algebra;
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 463 upstream lines;
    reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Group.
Local Open Scope hierarchy_scope.

(** * 1. Semirings *)

Class IsSemiRing (A : Type) `{Plus A, Mult A, Zero A, One A} := {
  semiring_plus_monoid :: IsCommutativeMonoid (A := A) plus zero ;
  semiring_mult_monoid :: IsMonoid (A := A) mult one ;
  semiring_distr_l : forall x y z : A, x * (y + z) = x * y + x * z ;
  semiring_distr_r : forall x y z : A, (x + y) * z = x * z + y * z ;
  semiring_absorb_l : forall x : A, 0 * x = 0 ;
  semiring_absorb_r : forall x : A, x * 0 = 0 }.

Global Instance ishprop_issemiring `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A}
  : IsHProp (IsSemiRing A).
Proof.
  apply hprop_allpath. intros [p m dl dr al ar] [p' m' dl' dr' al' ar'].
  destruct (path_ishprop p p'), (path_ishprop m m'),
    (path_ishprop dl dl'), (path_ishprop dr dr'),
    (path_ishprop al al'), (path_ishprop ar ar').
  reflexivity.
Qed.

(** * 2. Rings *)

Class IsRing (A : Type) `{Plus A, Mult A, Zero A, One A, Neg A} := {
  ring_plus_group :: IsAbGroup (A := A) plus zero neg ;
  ring_mult_monoid :: IsMonoid (A := A) mult one ;
  ring_distr_l : forall x y z : A, x * (y + z) = x * y + x * z ;
  ring_distr_r : forall x y z : A, (x + y) * z = x * z + y * z }.

Global Instance ishprop_isring `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A}
  : IsHProp (IsRing A).
Proof.
  apply hprop_allpath. intros [g m dl dr] [g' m' dl' dr'].
  destruct (path_ishprop g g'), (path_ishprop m m'),
    (path_ishprop dl dl'), (path_ishprop dr dr').
  reflexivity.
Qed.

Section RingLemmas.

  Context {A : Type} `{IsRing A}.

  (** Zero absorbs, by cancellation in the additive group. *)
  Lemma ring_mult_0_l (x : A) : 0 * x = 0.
  Proof.
    apply (group_cancel_l (op := plus) (0 * x)).
    refine ((ring_distr_r 0 0 x)^ @ _ @ (monoid_unit_r (0 * x))^).
    exact (ap (fun w => w * x) (monoid_unit_l 0)).
  Qed.

  Lemma ring_mult_0_r (x : A) : x * 0 = 0.
  Proof.
    apply (group_cancel_l (op := plus) (x * 0)).
    refine ((ring_distr_l x 0 0)^ @ _ @ (monoid_unit_r (x * 0))^).
    exact (ap (mult x) (monoid_unit_l 0)).
  Qed.

  Definition issemiring_isring : IsSemiRing A
    := Build_IsSemiRing A _ _ _ _ iscommutativemonoid_isabgroup _
         ring_distr_l ring_distr_r ring_mult_0_l ring_mult_0_r.

  Lemma ring_neg_mult_l (x y : A) : (- x) * y = - (x * y).
  Proof.
    apply (group_inv_unique (op := plus)).
    refine ((ring_distr_r x (- x) y)^ @ _).
    refine (ap (fun w => w * y) (group_inv_r x) @ _).
    exact (ring_mult_0_l y).
  Qed.

  Lemma ring_neg_mult_r (x y : A) : x * (- y) = - (x * y).
  Proof.
    apply (group_inv_unique (op := plus)).
    refine ((ring_distr_l x y (- y))^ @ _).
    refine (ap (mult x) (group_inv_r y) @ _).
    exact (ring_mult_0_r x).
  Qed.

  Definition ring_neg_neg (x : A) : - (- x) = x := group_inv_inv (op := plus) x.

End RingLemmas.

(** * 3. Commutative rings *)

Class IsCommutativeRing (A : Type) `{Plus A, Mult A, Zero A, One A, Neg A} := {
  cring_ring :: IsRing A ;
  cring_mult_comm : forall x y : A, x * y = y * x }.

Global Instance ishprop_iscommutativering `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A}
  : IsHProp (IsCommutativeRing A).
Proof.
  apply hprop_allpath. intros [r c] [r' c'].
  destruct (path_ishprop r r'), (path_ishprop c c').
  reflexivity.
Qed.

Definition iscommutativemonoid_mult_iscommutativering {A : Type}
  `{IsCommutativeRing A}
  : IsCommutativeMonoid (A := A) mult one
  := Build_IsCommutativeMonoid A mult one _ cring_mult_comm.

(** Interchange for the product of a commutative ring. *)
Lemma cring_mult_interchange {A : Type} `{IsCommutativeRing A} (a b c d : A)
  : (a * b) * (c * d) = (a * c) * (b * d).
Proof.
  exact (commonoid_interchange (IsCommutativeMonoid0 := iscommutativemonoid_mult_iscommutativering)
           a b c d).
Qed.

(** * 4. Integral domains *)

Class IsIntegralDomain (A : Type) `{Plus A, Mult A, Zero A, One A, Neg A} := {
  intdom_cring :: IsCommutativeRing A ;
  intdom_nontrivial : (1 : A) <> 0 ;
  intdom_zero_product : forall x y : A, x * y = 0 -> merely ((x = 0) + (y = 0)) }.

Global Instance ishprop_isintegraldomain `{Funext} {A : Type}
  `{Plus A, Mult A, Zero A, One A, Neg A}
  : IsHProp (IsIntegralDomain A).
Proof.
  apply hprop_allpath. intros [r n z] [r' n' z'].
  destruct (path_ishprop r r'), (path_ishprop n n'), (path_ishprop z z').
  reflexivity.
Qed.

Section IntegralDomainLemmas.

  Context {A : Type} `{IsIntegralDomain A}.

  (** Multiplication by a nonzero element is injective: the difference
      of the two factors is a zero divisor's partner, so it is zero. *)
  Lemma intdom_mult_cancel_l (x a b : A) (nx : x <> 0) (e : x * a = x * b) : a = b.
  Proof.
    assert (h : x * (a - b) = 0).
    { refine (ring_distr_l x a (- b) @ _).
      refine (ap011 plus e (ring_neg_mult_r x b) @ _).
      exact (group_inv_r (op := plus) (x * b)). }
    refine (Trunc_rec _ (intdom_zero_product x (a - b) h)).
    intros [ex | eab].
    - elim (nx ex).
    - exact (group_cancel_r (op := plus) (- b) a b (eab @ (group_inv_r (op := plus) b)^)).
  Qed.

  Lemma intdom_mult_cancel_r (x a b : A) (nx : x <> 0) (e : a * x = b * x) : a = b.
  Proof.
    apply (intdom_mult_cancel_l x a b nx).
    exact (cring_mult_comm x a @ e @ cring_mult_comm b x).
  Qed.

  (** The zero-product law with one factor known nonzero. *)
  Lemma intdom_zero_product_l (x y : A) (nx : x <> 0) (p : x * y = 0) : y = 0.
  Proof.
    refine (Trunc_rec _ (intdom_zero_product x y p)).
    intros [ex | ey]; [elim (nx ex) | exact ey].
  Qed.

  Lemma intdom_zero_product_r (x y : A) (ny : y <> 0) (p : x * y = 0) : x = 0.
  Proof.
    refine (Trunc_rec _ (intdom_zero_product x y p)).
    intros [ex | ey]; [exact ex | elim (ny ey)].
  Qed.

End IntegralDomainLemmas.

(** * 5. Examples on [Bool] *)

Local Ltac bool_laws :=
  repeat (let b := fresh "b" in intro b; destruct b); reflexivity.

(** The Boolean semiring: disjunction and conjunction. *)
Section BooleanSemiring.

  #[local] Instance plus_bool_or : Plus Bool := orb.
  #[local] Instance mult_bool_and : Mult Bool := andb.
  #[local] Instance zero_bool_false : Zero Bool := false.
  #[local] Instance one_bool_true : One Bool := true.

  Example issemiring_bool_or_and : IsSemiRing Bool.
  Proof.
    constructor.
    - exact iscommutativemonoid_orb.
    - exact (commonoid_monoid (IsCommutativeMonoid := iscommutativemonoid_andb)).
    - bool_laws.
    - bool_laws.
    - bool_laws.
    - bool_laws.
  Qed.

End BooleanSemiring.

(** The two-element ring: exclusive or and conjunction. Used by
    Field.v, so the instances are named definitions. *)
Definition plus_bool_xor : Plus Bool := xorb.
Definition mult_bool_and' : Mult Bool := andb.
Definition zero_bool : Zero Bool := false.
Definition one_bool : One Bool := true.
Definition neg_bool : Neg Bool := idmap.

Definition iscommutativering_bool
  : @IsCommutativeRing Bool plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool.
Proof.
  constructor.
  - constructor.
    + exact isabgroup_xorb.
    + exact (commonoid_monoid (IsCommutativeMonoid := iscommutativemonoid_andb)).
    + bool_laws.
    + bool_laws.
  - bool_laws.
Qed.

Definition isintegraldomain_bool
  : @IsIntegralDomain Bool plus_bool_xor mult_bool_and' zero_bool one_bool neg_bool.
Proof.
  constructor.
  - exact iscommutativering_bool.
  - exact true_ne_false.
  - intros [|] [|] p.
    + elim (true_ne_false p).
    + exact (tr (inr idpath)).
    + exact (tr (inl idpath)).
    + exact (tr (inl idpath)).
Qed.

Example bool_ring_neg_one : (@neg Bool neg_bool) true = true := idpath.
