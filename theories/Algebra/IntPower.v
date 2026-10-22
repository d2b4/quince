(** Integer powers. In a group, left multiplication by [g] is an
    equivalence, and the kernel's [int_iter] iterates it: [g ^ z] is the
    [z]-th iterate applied to the unit. Iterating [z] times from [x]
    gives [g ^ z · x], so [g ^ (m + n) = g ^ m · g ^ n] and [z ↦ g ^ z]
    is a homomorphism from the integers; it is the only one sending [1]
    to [g], the integers being free on one generator. In an abelian
    group [(g h) ^ z = g ^ z h ^ z]; a sum of [n] copies of [a] is
    [a ^ n], by [FiniteSum]'s [sum_fin_const_npow] since at a natural
    number the power is [npow], and homomorphisms preserve finite sums.

    Re-proved from Coq-HoTT Algebra.AbGroups.Z ([grp_pow_homo]),
    Algebra.Groups.Group ([grp_pow], [grp_pow_add]) and
    Algebra.AbGroups.FiniteSum ([ab_sum_const]) onto the Quince tower,
    with the kernel's [int_iter], [int_iter_add] (Spaces.Int) imported.

    Contents:
    1. Powers and their addition law
    2. The universal property of the integers
    3. Powers in an abelian group; finite sums

    Layer: Algebra.
    Dependencies: GroupHom, AbHom; Numbers Int; Combinatorics ListSum,
    FiniteSum; Hierarchy Operations, Notations, Monoid, Power; HoTT Basics, Types,
    Spaces.Nat, Spaces.Int, Spaces.Finite.Fin.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int Spaces.Finite.Fin.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Power.
From Quince.Numbers Require Import Int.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import GroupHom AbHom.

(** * 1. Powers and their addition law *)

Section Power.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Global Instance isequiv_lmul (g : A) : IsEquiv (op g).
  Proof.
    srapply (isequiv_adjointify (op g) (op (inv g))).
    - intro x. exact (sg_assoc _ _ _ @ ap (fun w => op w x) (group_inv_r g) @ monoid_unit_l x).
    - intro x. exact (sg_assoc _ _ _ @ ap (fun w => op w x) (group_inv_l g) @ monoid_unit_l x).
  Defined. (* data: an instance whose fields are computed with *)

  Definition pow (g : A) (z : Int) : A := int_iter (op g) z e.

  Example pow_zero (g : A) : pow g 0%int = e := idpath.

  Lemma pow_one (g : A) : pow g 1%int = g.
  Proof. exact (monoid_unit_r g). Qed.

  Lemma int_iter_lmul (g : A) (z : Int) (x : A) : int_iter (op g) z x = op (pow g z) x.
  Proof.
    revert z. srapply Int_ind.
    - exact (monoid_unit_l x)^.
    - intros n IH. cbn beta in *. unfold pow. rewrite !int_iter_succ_l, IH. exact (sg_assoc _ _ _).
    - intros n IH. cbn beta in *. unfold pow. rewrite !int_iter_pred_l, IH. exact (sg_assoc _ _ _).
  Qed.

  Theorem pow_add (g : A) (m n : Int) : pow g (m + n)%int = op (pow g m) (pow g n).
  Proof. exact (int_iter_add (op g) m n e @ int_iter_lmul g m _). Qed.

  Global Instance isgrouphom_pow (g : A) : IsGroupHom (A := Int) plus op (pow g)
    := Build_IsGroupHom _ _ plus op (pow g) (pow_add g).

  Lemma pow_succ (g : A) (z : Int) : pow g (int_succ z) = op g (pow g z).
  Proof. exact (int_iter_succ_l (op g) z e). Qed.

  Lemma pow_pred (g : A) (z : Int) : pow g (int_pred z) = op (inv g) (pow g z).
  Proof. exact (int_iter_pred_l (op g) z e). Qed.

  (** At a natural number the power is [Hierarchy/Power]'s [npow]. *)
  Lemma pow_nat (g : A) (n : nat) : pow g n = @npow A op e g n.
  Proof.
    induction n as [| n IH].
    - reflexivity.
    - rewrite <- int_nat_succ, pow_succ, IH. reflexivity.
  Qed.

  (** * 2. The universal property of the integers *)

  Theorem pow_unique (g : A) (h : Int -> A) `{!IsGroupHom (A := Int) plus op h} (h1 : h 1%int = g)
    : forall z, h z = pow g z.
  Proof.
    srapply Int_ind.
    - exact (grouphom_unit h).
    - intros n IH. cbn beta in *. rewrite pow_succ, <- IH, <- h1.
      refine (ap h (int_add_succ_l 0%int n)^ @ _). exact (grouphom_op h 1%int n).
    - intros n IH. cbn beta in *. rewrite pow_pred, <- IH, <- h1.
      refine (ap h (int_add_pred_l 0%int (- n)%int)^ @ _). refine (grouphom_op h (-1)%int _ @ _).
      exact (ap (fun w => op w _) (grouphom_inv h 1%int)).
  Qed.

End Power.

(** * 3. Powers in an abelian group; finite sums *)

Section Abelian.

  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsAbGroup op e inv}.

  Theorem pow_op (g h : A) (z : Int) : pow (op g h) z = op (pow g z) (pow h z).
  Proof.
    revert z. srapply Int_ind.
    - exact (monoid_unit_l e)^.
    - intros n IH. cbn beta in *. rewrite !pow_succ, IH. exact (abgroup_interchange _ _ _ _).
    - intros n IH. cbn beta in *. rewrite !pow_pred, IH, (group_inv_op g h), (abgroup_comm (inv h)).
      exact (abgroup_interchange _ _ _ _).
  Qed.

  #[local] Instance plus_ab_power : Plus A := op.
  #[local] Instance zero_ab_power : Zero A := e.

  #[local] Instance iscommutativemonoid_ab_power : IsCommutativeMonoid (A := A) plus zero
    := iscommutativemonoid_isabgroup.

  Lemma sum_fin_const_pow (n : nat) (a : A) : sum_fin n (fun _ => a) = pow a n.
  Proof. exact (sum_fin_const_npow n a @ (pow_nat a n)^). Qed.

  Context {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsAbGroup opB eB invB}.

  #[local] Instance plus_ab_power_B : Plus B := opB.
  #[local] Instance zero_ab_power_B : Zero B := eB.

  Lemma grouphom_sum_fin (f : A -> B) `{!IsGroupHom op opB f} (n : nat) (u : Fin n -> A)
    : f (sum_fin n u) = sum_fin n (fun k => f (u k)).
  Proof.
    induction n as [| n IH].
    - exact (grouphom_unit f).
    - exact (grouphom_op f _ _ @ ap (fun w => opB w _) (IH _)).
  Qed.

End Abelian.
