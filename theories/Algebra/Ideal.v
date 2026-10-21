(** Ideals. In a ring, a left ideal is an additive subgroup closed under
    multiplication on the left by any element, a right ideal one closed
    on the right, and a (two-sided) ideal one closed on both sides; in a
    commutative ring the notions agree. The zero ideal, the whole ring,
    intersections and sums [I + J = {i + j}] are ideals, and a left
    ideal containing one is the whole ring. The kernel of a ring
    homomorphism is an ideal, and so is the preimage of an ideal. The
    multiples of an integer form an ideal of the integers.

    Re-proved from Coq-HoTT Algebra.Rings.Ideal ([IsLeftIdeal],
    [IsRightIdeal], [IsIdeal], [ideal_zero], [ideal_unit],
    [ideal_intersection], [ideal_sum], [ideal_kernel]; the module names
    no author) onto the Quince tower: ideals as predicates with
    instances over the operation classes, sums by mere existence of a
    decomposition, and the preimage and the commutative case added.

    Contents:
    1. Left, right and two-sided ideals
    2. The zero and unit ideals, intersections and sums
    3. Kernels and preimages
    4. The multiples of an integer

    Layer: Algebra.
    Dependencies: GroupHom, Subgroup, KernelImage, AbHom, Cyclic,
    RingHom; Numbers Int; Hierarchy Operations, Notations, Monoid, Ring;
    HoTT Basics, Types, Truncations, Spaces.Int.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import GroupHom Subgroup KernelImage AbHom Cyclic RingHom.

Local Open Scope hierarchy_scope.

(** * 1. Left, right and two-sided ideals *)

Class IsLeftIdeal {A : Type} `{Plus A, Mult A, Zero A, Neg A} (I : A -> Type) := {
  leftideal_subgroup :: IsSubgroup (A := A) plus zero neg I ;
  leftideal_mult : forall r x : A, I x -> I (r * x) }.

Class IsRightIdeal {A : Type} `{Plus A, Mult A, Zero A, Neg A} (I : A -> Type) := {
  rightideal_subgroup :: IsSubgroup (A := A) plus zero neg I ;
  rightideal_mult : forall x r : A, I x -> I (x * r) }.

Class IsIdeal {A : Type} `{Plus A, Mult A, Zero A, Neg A} (I : A -> Type) := {
  ideal_subgroup :: IsSubgroup (A := A) plus zero neg I ;
  ideal_mult_l : forall r x : A, I x -> I (r * x) ;
  ideal_mult_r : forall x r : A, I x -> I (x * r) }.

Arguments leftideal_mult {A _ _ _ _} I {_} r x _.
Arguments rightideal_mult {A _ _ _ _} I {_} x r _.
Arguments ideal_mult_l {A _ _ _ _} I {_} r x _.
Arguments ideal_mult_r {A _ _ _ _} I {_} x r _.

Global Instance isleftideal_ideal {A : Type} `{Plus A, Mult A, Zero A, Neg A} (I : A -> Type)
  `{!IsIdeal I} : IsLeftIdeal I := Build_IsLeftIdeal _ _ _ _ _ I _ (ideal_mult_l I).

Global Instance isrightideal_ideal {A : Type} `{Plus A, Mult A, Zero A, Neg A} (I : A -> Type)
  `{!IsIdeal I} : IsRightIdeal I := Build_IsRightIdeal _ _ _ _ _ I _ (ideal_mult_r I).

(** Not an instance: with [isleftideal_ideal] it would loop. *)
Definition isideal_comm {A : Type} `{IsCommutativeRing A} (I : A -> Type) `{!IsLeftIdeal I}
  : IsIdeal I.
Proof.
  refine (Build_IsIdeal _ _ _ _ _ I _ (leftideal_mult I) _).
  intros x r p. exact (transport I (cring_mult_comm r x) (leftideal_mult I r x p)).
Qed.

Section Ideals.

  Context {A : Type} `{IsRing A}.

  Lemma leftideal_one_whole (I : A -> Type) `{!IsLeftIdeal I} : I 1 -> forall x, I x.
  Proof. intros p x. exact (transport I (monoid_unit_r x) (leftideal_mult I x 1 p)). Qed.

  (** * 2. The zero and unit ideals, intersections and sums *)

  Global Instance isideal_zero : IsIdeal (fun x : A => x = 0).
  Proof.
    refine (Build_IsIdeal _ _ _ _ _ _ issubgroup_trivial _ _).
    - intros r x p. exact (ap (mult r) p @ ring_mult_0_r r).
    - intros x r p. exact (ap (fun w => w * r) p @ ring_mult_0_l r).
  Qed.

  Global Instance isideal_whole : IsIdeal (fun _ : A => Unit)
    := Build_IsIdeal _ _ _ _ _ _ issubgroup_whole (fun _ _ _ => tt) (fun _ _ _ => tt).

  Global Instance isideal_intersection (I J : A -> Type) `{!IsIdeal I} `{!IsIdeal J}
    : IsIdeal (fun x => prod (I x) (J x)).
  Proof.
    refine (Build_IsIdeal _ _ _ _ _ _ (issubgroup_intersection I J) _ _).
    - intros r x [p q]. exact (ideal_mult_l I r x p, ideal_mult_l J r x q).
    - intros x r [p q]. exact (ideal_mult_r I x r p, ideal_mult_r J x r q).
  Qed.

  Definition ideal_sum (I J : A -> Type) (x : A) : Type
    := merely {i : A & {j : A & prod (prod (I i) (J j)) (i + j = x)}}.

  Lemma ideal_sum_in_l (I J : A -> Type) `{!IsIdeal J} (x : A) : I x -> ideal_sum I J x.
  Proof. intro p. exact (tr (x; 0; (p, subgroup_unit J, monoid_unit_r x))). Qed.

  Global Instance isideal_sum (I J : A -> Type) `{!IsIdeal I} `{!IsIdeal J}
    : IsIdeal (ideal_sum I J).
  Proof.
    snrefine (Build_IsIdeal _ _ _ _ _ _ _ _ _).
    - apply issubgroup_criterion; [exact _ | exact (tr (0; 0; (subgroup_unit I, subgroup_unit J,
        monoid_unit_l 0))) |].
      intros x y px py. strip_truncations.
      destruct px as [i [j [[pi pj] p]]], py as [i' [j' [[pi' pj'] p']]].
      refine (tr (i - i'; j - j'; (subgroup_op_inv I _ _ pi pi', subgroup_op_inv J _ _ pj pj', _))).
      rewrite <- p, <- p', (ab_inv_op (op := plus) i' j'). exact (ab_interchange _ _ _ _).
    - intros r x px. strip_truncations. destruct px as [i [j [[pi pj] p]]].
      exact (tr (r * i; r * j; (ideal_mult_l I r i pi, ideal_mult_l J r j pj,
                                 (ring_distr_l r i j)^ @ ap (mult r) p))).
    - intros x r px. strip_truncations. destruct px as [i [j [[pi pj] p]]].
      exact (tr (i * r; j * r; (ideal_mult_r I i r pi, ideal_mult_r J j r pj,
                                 (ring_distr_r i j r)^ @ ap (fun w => w * r) p))).
  Qed.

  (** * 3. Kernels and preimages *)

  Context {B : Type} `{IsRing B} (f : A -> B) `{!IsRingHom f}.

  Global Instance isideal_kernel : IsIdeal (kernel (eB := 0) f).
  Proof.
    refine (Build_IsIdeal _ _ _ _ _ _
              (issubgroup_kernel (eA := 0) (invA := neg) (invB := neg) f) _ _).
    - intros r x p. unfold kernel in *.
      exact (ringhom_mult f r x @ ap (mult (f r)) p @ ring_mult_0_r _).
    - intros x r p. unfold kernel in *.
      exact (ringhom_mult f x r @ ap (fun w => w * f r) p @ ring_mult_0_l _).
  Qed.

  Global Instance isideal_preimage (J : B -> Type) `{!IsIdeal J} : IsIdeal (fun x => J (f x)).
  Proof.
    refine (Build_IsIdeal _ _ _ _ _ _
              (issubgroup_preimage (e := 0) (inv := neg) (eB := 0) (invB := neg) f J) _ _).
    - intros r x p. exact (transport J (ringhom_mult f r x)^ (ideal_mult_l J _ _ p)).
    - intros x r p. exact (transport J (ringhom_mult f x r)^ (ideal_mult_r J _ _ p)).
  Qed.

End Ideals.

(** * 4. The multiples of an integer *)

Global Instance isleftideal_multiples (n : Int) : IsLeftIdeal (A := Int) (multiples n).
Proof.
  refine (Build_IsLeftIdeal _ _ _ _ _ _ (issubgroup_multiples n) _).
  intros r x p. unfold multiples, image in *. strip_truncations. destruct p as [k p].
  refine (tr (r * k; _ @ ap (mult r) p)). change (n * (r * k) = r * (n * k)).
  refine (sg_assoc (op := mult) _ _ _ @ _ @ (sg_assoc (op := mult) _ _ _)^).
  exact (ap (fun w => w * k) (cring_mult_comm n r)).
Defined. (* data: an instance whose fields are computed with *)

Global Instance isideal_multiples (n : Int) : IsIdeal (A := Int) (multiples n)
  := isideal_comm (multiples n).

Example multiples_ideal_mult (n r : Int) : multiples n (r * n) := ideal_mult_l _ r n (multiples_self n).
