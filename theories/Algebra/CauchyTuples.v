(** The [p]-tuples of a group whose product is the unit, for McKay's
    proof of Cauchy's theorem. Tuples are indexed by the residues
    [0, ..., p - 1], and rotating a tuple by [k] places reads it from
    the place [k]. If [t₀ t₁ ⋯ t_{p-1} = e] then [t₁ ⋯ t_{p-1} t₀ = e],
    so rotation keeps the product the unit. The tuples of product [e]
    are [|A|^(p-1)] in number: multiplying the first entry by [a] is an
    equivalence from the tuples of product [e] to those of product [a].
    CauchyRotation.v counts their rotation classes.

    Original. The statement shapes are Mathlib's [vectorsProdEqOne],
    [VectorsProdEqOne.card] and [VectorsProdEqOne.rotate]
    (GroupTheory.Perm.Cycle.Type); nothing is copied. Tuples are
    functions on the kernel's [FinNat p] rather than lists.

    Contents:
    1. Residues
    2. Products of a sequence
    3. Tuples and rotation
    4. The number of tuples of product [e]

    Layer: Algebra.
    Dependencies: NormalSubgroup; Combinatorics ClassCount; Hierarchy Operations,
    Notations, Monoid, Power; HoTT Basics, Types, Truncations,
    Colimits.Quotient, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Colimits.Quotient
  Spaces.Nat.Core Spaces.Finite.Fin Spaces.Finite.FinNat Spaces.Finite.Finite.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Power.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import NormalSubgroup.

Local Open Scope nat_scope.

(** * 1. Residues *)

Lemma nat_mod_add_mod_l (a b p : nat) (hp : 0 < p) : (a mod p + b) mod p = (a + b) mod p.
Proof.
  symmetry. srapply (nat_mod_unique _ p (a / p + (a mod p + b) / p)).
  refine (ap (fun m => m + _) (nat_dist_l _ _ _) @ (nat_add_assoc _ _ _)^ @ _).
  refine (ap (fun m => p * (a / p) + m) (nat_div_mod_spec _ _)^ @ _).
  exact (nat_add_assoc _ _ _ @ ap (fun m => m + b) (nat_div_mod_spec _ _)^).
Qed.

Lemma nat_mod_add_mod_r (a b p : nat) (hp : 0 < p) : (a + b mod p) mod p = (a + b) mod p.
Proof.
  refine (ap (fun m => m mod p) (nat_add_comm _ _) @ nat_mod_add_mod_l b a p hp @ _).
  exact (ap (fun m => m mod p) (nat_add_comm _ _)).
Qed.

Example nat_mod_add_mod_7_5 : (7 mod 5 + 4) mod 5 = (7 + 4) mod 5 := idpath.

Lemma nat_add_one_r (n : nat) : n + 1 = S n.
Proof. exact (nat_add_succ_r n 0 @ ap S (nat_add_zero_r n)). Qed.

Section Tuples.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  (** * 2. Products of a sequence *)

  (** [seqprod f m] is [f 0 · f 1 ⋯ f (m - 1)]. *)
  Fixpoint seqprod (f : nat -> A) (m : nat) : A :=
    match m with
    | O => e
    | S m => op (f 0) (seqprod (fun i => f (S i)) m)
    end.

  Example seqprod_two (f : nat -> A) : seqprod f 2 = op (f 0) (op (f 1) e) := idpath.

  Lemma seqprod_ext (m : nat) (f g : nat -> A) (h : forall i, i < m -> f i = g i)
    : seqprod f m = seqprod g m.
  Proof.
    revert f g h. induction m as [|m IH]; intros f g h.
    - reflexivity.
    - exact (ap011 op (h 0 _) (IH _ _ (fun i l => h (S i) (leq_succ l)))).
  Qed.

  Lemma seqprod_snoc (f : nat -> A) (m : nat) : seqprod f (S m) = op (seqprod f m) (f m).
  Proof.
    revert f. induction m as [|m IH]; intro f.
    - cbn. group_paths op e inv.
    - change (op (f 0) (seqprod (fun i => f (S i)) (S m))
              = op (op (f 0) (seqprod (fun i => f (S i)) m)) (f (S m))).
      refine (ap (op (f 0)) (IH _) @ _). exact (sg_assoc _ _ _).
  Qed.

  Lemma seqprod_const (g : A) (m : nat) : seqprod (fun _ => g) m = @npow A op e g m.
  Proof. induction m as [|m IH]. - reflexivity. - exact (ap (op g) IH). Qed.

  (** * 3. Tuples and rotation *)

  (** Tuples of length [p = S m]. *)
  Context (m : nat).
  Local Notation p := (S m).

  Definition res (i : nat) : FinNat p := (i mod p; nat_mod_lt_r i p _).

  Lemma res_finnat (i : FinNat p) : res i.1 = i.
  Proof. apply path_sigma_hprop. exact (nat_mod_lt _ _ i.2). Qed.

  Lemma res_add_l (a b : nat) : res ((res a).1 + b) = res (a + b).
  Proof. apply path_sigma_hprop. exact (nat_mod_add_mod_l a b p _). Qed.

  Lemma res_add_r (a b : nat) : res (a + (res b).1) = res (a + b).
  Proof. apply path_sigma_hprop. exact (nat_mod_add_mod_r a b p _). Qed.

  Lemma res_p : res p = res 0.
  Proof. apply path_sigma_hprop. exact (nat_mod_cancel p @ (nat_mod_zero_l p)^). Qed.

  Definition Tuple : Type := FinNat p -> A.

  Definition tprod (t : Tuple) : A := seqprod (fun i => t (res i)) p.

  (** Rotating by [k] reads the tuple from the place [k]. *)
  Definition rot (k : nat) (t : Tuple) : Tuple := fun i => t (res (i.1 + k)).

  Example rot_at (k : nat) (t : Tuple) (i : FinNat p) : rot k t i = t (res (i.1 + k)) := idpath.

  Context `{Funext}.

  Lemma rot_zero (t : Tuple) : rot 0 t = t.
  Proof.
    apply path_forall. intro i. unfold rot.
    exact (ap t (ap res (nat_add_zero_r _) @ res_finnat i)).
  Qed.

  Lemma rot_rot (k l : nat) (t : Tuple) : rot k (rot l t) = rot (k + l) t.
  Proof.
    apply path_forall. intro i. unfold rot.
    exact (ap t (res_add_l _ _ @ ap res (nat_add_assoc _ _ _)^)).
  Qed.

  Lemma rot_comm (k l : nat) (t : Tuple) : rot k (rot l t) = rot l (rot k t).
  Proof. exact (rot_rot k l t @ ap (fun n => rot n t) (nat_add_comm k l) @ (rot_rot l k t)^). Qed.

  Lemma rot_mod (k : nat) (t : Tuple) : rot (res k).1 t = rot k t.
  Proof. apply path_forall. intro i. exact (ap t (res_add_r _ _)). Qed.

  Lemma rot_p (t : Tuple) : rot p t = t.
  Proof.
    refine ((rot_mod p t)^ @ _ @ rot_zero t).
    exact (ap (fun k => rot k t) (ap pr1 (res_p @ res_finnat (zero_finnat m)))).
  Qed.

  Lemma rot_mul_p (q : nat) (t : Tuple) : rot (q * p) t = t.
  Proof.
    induction q as [|q IH].
    - exact (rot_zero t).
    - exact ((rot_rot p (q * p) t)^ @ ap (rot p) IH @ rot_p t).
  Qed.

  (** Rotation keeps the product the unit. *)
  Lemma tprod_rot1 (t : Tuple) (c : tprod t = e) : tprod (rot 1 t) = e.
  Proof.
    set (f := fun i => t (res i)).
    assert (q : tprod (rot 1 t) = seqprod (fun i => f (S i)) p).
    { apply seqprod_ext. intros i _. unfold rot, f.
      exact (ap t (res_add_l _ _ @ ap res (nat_add_one_r i))). }
    assert (r : op (f 0) (seqprod (fun i => f (S i)) p) = op e (f 0)).
    { refine (seqprod_snoc f p @ ap011 op c _).
      exact (ap t res_p). }
    refine (q @ _ @ ap (op (inv (f 0))) r @ _); group_paths op e inv.
  Qed.

  Lemma tprod_rot (k : nat) (t : Tuple) (c : tprod t = e) : tprod (rot k t) = e.
  Proof.
    induction k as [|k IH].
    - exact (ap tprod (rot_zero t) @ c).
    - exact (ap tprod (rot_rot 1 k t)^ @ tprod_rot1 _ IH).
  Qed.

  (** The tuples of product [e]. *)
  Definition unit_tuples : Type := {t : Tuple & tprod t = e}.

  Definition rot_tuple (k : nat) (u : unit_tuples) : unit_tuples
    := (rot k u.1; tprod_rot k u.1 u.2).

  Example rot_tuple_1 (k : nat) (u : unit_tuples) : (rot_tuple k u).1 = rot k u.1 := idpath.

  (** * 4. The number of tuples of product [e] *)

  (** Multiply the first entry by [b]. *)
  Definition upd (b : A) (t : Tuple) : Tuple
    := fun i => if dec (i.1 = 0) then op b (t i) else t i.

  Lemma tprod_upd (b : A) (t : Tuple) : tprod (upd b t) = op b (tprod t).
  Proof.
    unfold tprod. cbn.
    refine (ap011 op _ (seqprod_ext _ _ _ _) @ (sg_assoc _ _ _)^).
    - unfold upd. destruct (dec ((res 0).1 = 0)) as [_|n].
      + reflexivity.
      + exact (Empty_rec (n (nat_mod_zero_l p))).
    - intros i l. unfold upd. destruct (dec ((res (S i)).1 = 0)) as [z|_].
      + exact (Empty_rec (neq_nat_zero_succ i ((nat_mod_lt _ _ (leq_succ l))^ @ z)^)).
      + reflexivity.
  Qed.

  Lemma upd_upd (b c : A) (t : Tuple) : upd b (upd c t) = upd (op b c) t.
  Proof.
    apply path_forall. intro i. unfold upd.
    destruct (dec (i.1 = 0)); [exact (sg_assoc _ _ _) | reflexivity].
  Qed.

  Lemma upd_unit (t : Tuple) : upd e t = t.
  Proof.
    apply path_forall. intro i. unfold upd.
    destruct (dec (i.1 = 0)); [exact (monoid_unit_l _) | reflexivity].
  Qed.

  (** The tuples of product [e] and those of product [a] correspond. *)
  Definition equiv_unit_tuples (a : A) : unit_tuples <~> {t : Tuple & tprod t = a}.
  Proof.
    srapply equiv_adjointify.
    - intros [t c]. exact (upd a t; tprod_upd a t @ ap (op a) c @ monoid_unit_r a).
    - intros [t c]. exact (upd (inv a) t; tprod_upd _ t @ ap (op (inv a)) c @ group_inv_l a).
    - intros [t c]. apply path_sigma_hprop. cbn.
      exact (upd_upd _ _ t @ ap (fun b => upd b t) (group_inv_r a) @ upd_unit t).
    - intros [t c]. apply path_sigma_hprop. cbn.
      exact (upd_upd _ _ t @ ap (fun b => upd b t) (group_inv_l a) @ upd_unit t).
  Defined. (* data: the equivalence is applied *)

  Context `{Finite A}.

  Global Instance finite_finnat_tuple : Finite (FinNat p) := finite_equiv' _ (equiv_fin_finnat p) _.

  Lemma fcard_finnat_tuple : fcard (FinNat p) = p.
  Proof. exact (fcard_equiv' (equiv_fin_finnat p))^. Qed.

  Theorem fcard_unit_tuples : fcard unit_tuples = nat_pow (fcard A) m.
  Proof.
    assert (c : fcard A * fcard unit_tuples = fcard A * nat_pow (fcard A) m).
    { refine ((finadd_const A _)^ @ _ @ ap (nat_pow (fcard A)) fcard_finnat_tuple).
      refine (_ @ fcard_arrow (FinNat p) A).
      refine (_ @ (fcard_domain tprod)^).
      apply finadd_ext. intro a. exact (fcard_equiv' (equiv_unit_tuples a)). }
    refine ((nat_div_mul_cancel_l _ _ (fcard_pos e))^ @ _ @ nat_div_mul_cancel_l _ _ (fcard_pos e)).
    exact (ap (fun n => n / fcard A) c).
  Qed.

End Tuples.
