(** Idempotent elements of a ring. An element [e] is idempotent when
    [e * e = e]; in a ring on a set this is a proposition. Zero and one
    are idempotent, so is [1 - e] when [e] is, and so is [e] in the
    opposite ring; every positive power of an idempotent is itself, and
    a ring homomorphism carries idempotents to idempotents. Two
    elements are orthogonal when both their products vanish; this is
    symmetric, holds in the opposite ring too, the sum of orthogonal
    idempotents is idempotent, and an idempotent is orthogonal to its
    complement [1 - e].

    Re-proved from Coq-HoTT Algebra.Rings.Idempotent (the module names
    no author) onto the Quince tower: classes over the operation
    classes rather than bundled rings, and orthogonality is the two
    equations alone, with the idempotence of the elements a hypothesis
    of each lemma rather than a parameter of the class.

    Contents:
    1. Idempotent elements
    2. Orthogonal elements
    3. Examples

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.Rings.Idempotent; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 128 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Power.
From Quince.Algebra Require Import RingOpposite RingHom ProductRing.

Local Open Scope hierarchy_scope.

(** * 1. Idempotent elements *)

Class IsIdempotent {A : Type} `{Mult A} (e : A) := idempotent : e * e = e.

Global Instance ishprop_isidempotent {A : Type} `{Mult A} `{IsHSet A} (e : A)
  : IsHProp (IsIdempotent e).
Proof. unfold IsIdempotent. exact _. Qed.

Section Idempotent.

  Context {A : Type} `{IsRing A}.

  Global Instance isidempotent_zero : IsIdempotent (0 : A) := ring_mult_0_r 0.

  Global Instance isidempotent_one : IsIdempotent (1 : A) := monoid_unit_r (op := mult) 1.

  (** [e * (1 - e) = 0] and [(1 - e) * e = 0]. *)
  Lemma idempotent_mult_complement_r (e : A) `{!IsIdempotent e} : e * (1 - e) = 0.
  Proof.
    refine (ring_distr_l _ _ _ @ ap011 plus (monoid_unit_r (op := mult) e) (ring_neg_mult_r e e) @ _).
    refine (ap (fun w => e + - w) idempotent @ _). exact (group_inv_r (op := plus) e).
  Qed.

  Lemma idempotent_mult_complement_l (e : A) `{!IsIdempotent e} : (1 - e) * e = 0.
  Proof.
    refine (ring_distr_r _ _ _ @ ap011 plus (monoid_unit_l (op := mult) e) (ring_neg_mult_l e e) @ _).
    refine (ap (fun w => e + - w) idempotent @ _). exact (group_inv_r (op := plus) e).
  Qed.

  Global Instance isidempotent_complement (e : A) `{!IsIdempotent e} : IsIdempotent (1 - e).
  Proof.
    unfold IsIdempotent.
    refine (ring_distr_r _ _ _ @ _).
    refine (ap011 plus (monoid_unit_l (op := mult) (1 - e)) _ @ _).
    { exact (ring_neg_mult_l _ _ @ ap neg (idempotent_mult_complement_r e) @ group_inv_unit (op := plus)). }
    exact (monoid_unit_r (op := plus) _).
  Qed.

  Global Instance isidempotent_op (e : A) `{i : !IsIdempotent e} : @IsIdempotent A mult_op e
    := i.

  (** Every positive power of an idempotent is itself. *)
  Lemma npow_idempotent (e : A) `{!IsIdempotent e} (n : nat) : npow e (S n) = e.
  Proof.
    induction n as [| n IH].
    - exact (monoid_unit_r (op := mult) e).
    - exact (ap (mult e) IH @ idempotent).
  Qed.

End Idempotent.

Global Instance isidempotent_ringhom {A B : Type} `{Plus A, Mult A, One A} `{Plus B, Mult B, One B}
  (f : A -> B) `{!IsRingHom f} (e : A) `{!IsIdempotent e} : IsIdempotent (f e).
Proof. exact ((ringhom_mult f e e)^ @ ap f idempotent). Qed.

(** * 2. Orthogonal elements *)

Class IsOrthogonal {A : Type} `{Mult A, Zero A} (e f : A) := {
  orthogonal_l : e * f = 0 ;
  orthogonal_r : f * e = 0 }.

Arguments orthogonal_l {A _ _} e f {_}.
Arguments orthogonal_r {A _ _} e f {_}.

Definition issig_isorthogonal {A : Type} `{Mult A, Zero A} (e f : A)
  : _ <~> IsOrthogonal e f := ltac:(issig).

Global Instance ishprop_isorthogonal {A : Type} `{Mult A, Zero A} `{IsHSet A} (e f : A)
  : IsHProp (IsOrthogonal e f).
Proof. exact (istrunc_equiv_istrunc _ (issig_isorthogonal e f)). Qed.

Definition isorthogonal_swap {A : Type} `{Mult A, Zero A} (e f : A) `{!IsOrthogonal e f}
  : IsOrthogonal f e
  := {| orthogonal_l := orthogonal_r e f ; orthogonal_r := orthogonal_l e f |}.

Global Instance isorthogonal_op {A : Type} `{Mult A, Zero A} (e f : A) `{!IsOrthogonal e f}
  : @IsOrthogonal A mult_op _ e f
  := @Build_IsOrthogonal A mult_op _ e f (orthogonal_r e f) (orthogonal_l e f).

Section Orthogonal.

  Context {A : Type} `{IsRing A}.

  (** The sum of orthogonal idempotents is idempotent. *)
  Global Instance isidempotent_plus_orthogonal (e f : A) `{!IsIdempotent e, !IsIdempotent f}
    `{!IsOrthogonal e f} : IsIdempotent (e + f).
  Proof.
    unfold IsIdempotent.
    refine (ring_distr_l _ _ _ @ ap011 plus (ring_distr_r _ _ _) (ring_distr_r _ _ _) @ _).
    rewrite (idempotent (e := e)), (idempotent (e := f)), (orthogonal_l e f), (orthogonal_r e f).
    exact (ap011 plus (monoid_unit_r (op := plus) e) (monoid_unit_l (op := plus) f)).
  Qed.

  (** An idempotent is orthogonal to its complement. *)
  Global Instance isorthogonal_complement (e : A) `{!IsIdempotent e} : IsOrthogonal e (1 - e)
    := {| orthogonal_l := idempotent_mult_complement_r e ;
          orthogonal_r := idempotent_mult_complement_l e |}.

End Orthogonal.

(** * 3. Examples *)

(** In the ring [Bool] of [Hierarchy/AlgebraStructures], whose
    multiplication is [andb], every element is idempotent. *)
Example isidempotent_bool_true : @IsIdempotent Bool andb true := idpath.

(** In a product ring, [(1, 0)] and [(0, 1)] are orthogonal. *)
Example isorthogonal_prod {A B : Type} `{IsRing A} `{IsRing B}
  : IsOrthogonal (A := prod A B) (1, 0) (0, 1).
Proof.
  constructor; apply path_prod; cbn.
  - exact (ring_mult_0_r 1).
  - exact (ring_mult_0_l 1).
  - exact (ring_mult_0_l 1).
  - exact (ring_mult_0_r 1).
Qed.
