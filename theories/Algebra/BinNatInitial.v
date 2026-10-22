(** The binary naturals are the initial semiring: [of_binnat] maps
    them into every semiring, preserving 0, 1, + and *, and every map
    preserving 0, 1 and + is it. It is [of_nat] after [nat_of_binnat],
    and [nat_of_binnat] and [binnat_of_nat] are ring homomorphisms, so
    the equivalence with [nat] is one of semirings.

    Re-proved from Coq-HoTT Classes.implementations.binary_naturals
    (section naturals: [binnat_naturals_to_semiring], [f_suc], [f_nat],
    [binnat_to_sr_morphism], [binnat_toR_unique], [binary_preserving])
    onto the Quince tower. Differences: the targets are all semirings,
    not only commutative ones; the map is defined through addition
    alone, [1 + (f n + f n)] and [1 + (1 + (f n + f n))], so that it
    agrees with [of_nat] after [nat_of_binnat] by induction with no
    rearranging, where upstream multiplies by [2] and needs [f_suc];
    initiality is stated as uniqueness among maps preserving 0, 1 and
    +, as Numbers/Nat states it for [nat], since Quince has no
    [NaturalsToSemiRing] class; the homomorphisms are [IsRingHom] of
    Algebra/RingHom.

    Contents:
    1. The map [of_binnat] into a semiring
    2. It is [of_nat] after [nat_of_binnat], and preserves the operations
    3. Uniqueness, and the equivalence with [nat] as semirings

    Layer: Algebra.
    Dependencies: RingHom; Numbers BinNat, BinNatSemiRing, Nat; Hierarchy Operations,
    Notations, Monoid, Ring, OrderedRing; HoTT Basics, Types,
    Spaces.Nat.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring OrderedRing.
From Quince.Algebra Require Import RingHom.
From Quince.Numbers Require Import Nat BinNat BinNatSemiRing.
Local Open Scope hierarchy_scope.

(** * 1. The map into a semiring *)

Fixpoint of_binnat {A : Type} `{Plus A, Zero A, One A} (n : binnat) : A :=
  match n with
  | bzero => 0
  | double1 n' => 1 + (of_binnat n' + of_binnat n')
  | double2 n' => 1 + (1 + (of_binnat n' + of_binnat n'))
  end.

Example of_binnat_nat : of_binnat (A := nat) (binnat_of_nat 10) = 10 := idpath.

(** * 2. It is [of_nat] after [nat_of_binnat] *)

Lemma nat_double_plus (n : nat) : nat_double n = (n + n)%nat.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - exact (ap (fun k => S (S k)) IH @ ap S (nat_add_succ_r n n)^).
Qed.

Section OfBinNat.

  Context {A : Type} `{IsSemiRing A}.

  Lemma of_binnat_of_nat (n : binnat) : of_binnat (A := A) n = of_nat (nat_of_binnat n).
  Proof.
    induction n as [| n IH | n IH].
    - reflexivity.
    - cbn. rewrite nat_double_plus, (of_nat_add (A := A)), IH. reflexivity.
    - cbn. rewrite nat_double_plus, (of_nat_add (A := A)), IH. reflexivity.
  Qed.

  Lemma of_binnat_one : of_binnat (A := A) 1 = 1.
  Proof. exact (of_binnat_of_nat one @ of_nat_one). Qed.

  Lemma of_binnat_plus (m n : binnat)
    : of_binnat (A := A) (m + n) = of_binnat m + of_binnat n.
  Proof.
    rewrite !of_binnat_of_nat, nat_of_binnat_plus. exact (of_nat_add _ _).
  Qed.

  Lemma of_binnat_mult (m n : binnat)
    : of_binnat (A := A) (m * n) = of_binnat m * of_binnat n.
  Proof.
    rewrite !of_binnat_of_nat, nat_of_binnat_mult. exact (of_nat_mul _ _).
  Qed.

  Global Instance isringhom_of_binnat : IsRingHom (A := binnat) (of_binnat (A := A))
    := {| ringhom_plus := of_binnat_plus ;
          ringhom_mult := of_binnat_mult ;
          ringhom_one := of_binnat_one |}.

  (** * 3. Uniqueness *)

  (** Any map preserving zero, one and addition is [of_binnat]: after
      [binnat_of_nat] it preserves them out of [nat], so it is
      [of_nat] there. *)
  Theorem of_binnat_unique (f : binnat -> A) (f0 : f 0 = 0) (f1 : f 1 = 1)
      (fadd : forall m n, f (m + n) = f m + f n)
    : forall n, f n = of_binnat n.
  Proof.
    intro n.
    refine (ap f (binnat_of_nat_of_binnat n)^ @ _).
    refine (_ @ (of_binnat_of_nat n)^).
    refine (of_nat_unique_hom (fun k => f (binnat_of_nat k)) f0 f1 _ _).
    intros k l. exact (ap f (binnat_of_nat_plus k l) @ fadd _ _).
  Qed.

  Corollary of_binnat_unique_hom (f : binnat -> A) `{!IsRingHom f} (f0 : f 0 = 0)
    : forall n, f n = of_binnat n.
  Proof.
    exact (of_binnat_unique f f0 (ringhom_one f) (ringhom_plus f)).
  Qed.

End OfBinNat.

Global Instance isringhom_nat_of_binnat : IsRingHom nat_of_binnat
  := {| ringhom_plus := nat_of_binnat_plus ;
        ringhom_mult := nat_of_binnat_mult ;
        ringhom_one := idpath |}.

Global Instance isringhom_binnat_of_nat : IsRingHom binnat_of_nat
  := {| ringhom_plus := binnat_of_nat_plus ;
        ringhom_mult := binnat_of_nat_mult ;
        ringhom_one := idpath |}.

(** Into [binnat] itself the map is the identity, and into [nat] it is
    [nat_of_binnat]. *)
Corollary of_binnat_binnat (n : binnat) : of_binnat (A := binnat) n = n.
Proof. exact (of_binnat_unique idmap idpath idpath (fun _ _ => idpath) n)^. Qed.

Corollary of_binnat_nat_of_binnat (n : binnat) : of_binnat (A := nat) n = nat_of_binnat n.
Proof. exact (of_binnat_unique_hom nat_of_binnat idpath n)^. Qed.

Example of_binnat_binnat_example
  : of_binnat (A := binnat) (binnat_of_nat 6) = binnat_of_nat 6 := idpath.
