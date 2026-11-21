(** The rotation classes of the [p]-tuples of product [e], for McKay's
    proof of Cauchy's theorem. Two tuples are related when one is a
    rotation of the other. The tuples that rotation by one place fixes
    are the solitary ones; for a prime [p] every other tuple has [p]
    distinct rotations, since a period [d] with [0 < d < p] and the
    period [p] give the period [1] by Bézout. So [p] divides the number
    of tuples of product [e] exactly when it divides the number of
    fixed ones.

    Original. The statement shapes are Mathlib's
    [Equiv.Perm.card_fixedPoints_modEq] and the rotation step of
    [exists_prime_orderOf_dvd_card] (GroupTheory.Perm.Cycle.Type);
    nothing is copied. The tuples are CauchyTuples.v's. Of
    [card_fixedPoints_modEq], for any [f] with [f^(pⁿ) = id], this is
    the case of rotation by one place ([n = 1]), and only the residue
    [0]: [p] divides one count exactly when it divides the other, not
    the congruence. The counting is under Univalence.

    Contents:
    1. The rotation relation
    2. Periods
    3. Counting the classes

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import FinNat Operations Notations Monoid.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import CauchyTuples.

Local Open Scope nat_scope.

Section RotationClasses.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (m : nat) `{Univalence} `{Finite A}.
  Local Notation p := (S m).
  Local Notation Tuple := (Tuple (A := A) m).
  Local Notation unit_tuples := (unit_tuples (op := op) (e := e) m).
  Local Notation rot := (rot (A := A) m).
  Local Notation rot_tuple := (rot_tuple (op := op) (e := e) (inv := inv) m).
  Local Notation res := (res m).
  Local Notation rot_zero := (rot_zero (A := A) m).
  Local Notation rot_rot := (rot_rot (A := A) m).
  Local Notation rot_comm := (rot_comm (A := A) m).
  Local Notation rot_mod := (rot_mod (A := A) m).
  Local Notation rot_p := (rot_p (A := A) m).
  Local Notation rot_mul_p := (rot_mul_p (A := A) m).

  (** * 1. The rotation relation *)

  (** [v] is a rotation of [u]. *)
  Definition rot_rel (u v : unit_tuples) : Type := merely {k : FinNat p & rot k.1 u.1 = v.1}.

  Global Instance is_mere_relation_rot_rel : is_mere_relation unit_tuples rot_rel
    := fun u v => _.

  Global Instance reflexive_rot_rel : Reflexive rot_rel
    := fun u => tr (zero_finnat m; rot_zero u.1).

  Global Instance symmetric_rot_rel : Symmetric rot_rel.
  Proof.
    intros u v r. strip_truncations. destruct r as [k q].
    refine (tr (res (p - k.1); rot_mod _ _ @ ap (rot (p - k.1)) q^ @ _)).
    refine (rot_rot _ _ u.1 @ _ @ rot_p u.1).
    exact (ap (fun n => rot n u.1) (nat_add_sub_l_cancel (leq_succ_l k.2))).
  Qed.

  Global Instance transitive_rot_rel : Transitive rot_rel.
  Proof.
    intros u v w r r'. strip_truncations. destruct r as [k q], r' as [l q'].
    exact (tr (res (l.1 + k.1); rot_mod _ _ @ (rot_rot l.1 k.1 u.1)^ @ ap (rot l.1) q @ q')).
  Qed.

  Global Instance decidable_rot_rel (u v : unit_tuples) : Decidable (rot_rel u v)
    := decidable_merely_finite _.

  Lemma rot_fixed_all (t : Tuple) (f : rot 1 t = t) (k : nat) : rot k t = t.
  Proof.
    induction k as [|k IH].
    - exact (rot_zero t).
    - exact ((rot_rot 1 k t)^ @ ap (rot 1) IH @ f).
  Qed.

  Lemma solitary_iff_rot (u : unit_tuples) : solitary rot_rel u <-> rot 1 u.1 = u.1.
  Proof.
    split.
    - intro s. exact (ap pr1 (s (rot_tuple 1 u) (tr (res 1; rot_mod 1 u.1))))^.
    - intros f v r. strip_truncations. destruct r as [k q].
      apply path_sigma_hprop. exact ((rot_fixed_all _ f k.1)^ @ q).
  Qed.

  (** * 2. Periods *)

  Context (hp : IsPrime p).

  (** A period [d] with [0 < d < p] gives the period [1]. *)
  Lemma rot_period (t : Tuple) (d : nat) (l0 : 0 < d) (l1 : d < p) (q : rot d t = t)
    : rot 1 t = t.
  Proof.
    assert (g : nat_gcd d p = 1).
    { refine (nat_gcd_comm _ _ @ snd (nat_coprime_iff_not_divides (p; hp) d) _).
      intro x. exact (lt_irrefl _ (lt_lt_leq_trans l1 (leq_divides _ _ l0 x))). }
    destruct (nat_bezout_pos_l d p l0) as [a [b c]]. rewrite g in c.
    assert (ad : rot (a * d) t = t).
    { clear c. induction a as [|a IH].
      - exact (rot_zero t).
      - exact ((rot_rot d (a * d) t)^ @ ap (rot d) IH @ q). }
    refine (ap (rot 1) (rot_mul_p b t)^ @ rot_rot 1 (b * p) t @ _).
    exact (ap (fun n => rot n t) c^ @ ad).
  Qed.

  Lemma rot_inj_lt (t : Tuple) (n : rot 1 t <> t) (i j : FinNat p) (l : i.1 < j.1)
    (q : rot i.1 t = rot j.1 t) : Empty.
  Proof.
    apply n. srapply (rot_period t (j.1 - i.1)).
    - exact (equiv_lt_lt_sub _ _ l).
    - exact (lt_leq_lt_trans (leq_sub_l _ _) j.2).
    - assert (w : rot (j.1 - i.1) (rot i.1 t) = rot i.1 t).
      { refine (rot_rot _ _ t @ _ @ q^).
        exact (ap (fun k => rot k t) (nat_add_sub_l_cancel (leq_succ_l l))). }
      assert (b : rot (p - i.1) (rot i.1 t) = t).
      { refine (rot_rot _ _ t @ _ @ rot_p t).
        exact (ap (fun k => rot k t) (nat_add_sub_l_cancel (leq_succ_l i.2))). }
      exact (ap (rot (j.1 - i.1)) b^ @ rot_comm _ _ _ @ ap (rot (p - i.1)) w @ b).
  Qed.

  Lemma rot_inj (t : Tuple) (n : rot 1 t <> t) (i j : FinNat p) (q : rot i.1 t = rot j.1 t)
    : i = j.
  Proof.
    destruct (nat_trichotomy i.1 j.1) as [[l|r]|g].
    - exact (Empty_rec (rot_inj_lt t n i j l q)).
    - exact (path_sigma_hprop _ _ r).
    - exact (Empty_rec (rot_inj_lt t n j i g q^)).
  Qed.

  (** * 3. Counting the classes *)

  (** A class of more than one tuple has exactly [p]. *)
  Theorem rot_class_card (z : Quotient rot_rel)
    : class_card rot_rel z <> 1 -> (p | class_card rot_rel z).
  Proof.
    revert z. srapply Quotient_ind_hprop. intros u c.
    destruct (dec (rot 1 u.1 = u.1)) as [f|n].
    - exact (Empty_rec (c (fst (solitary_class_card rot_rel u) (snd (solitary_iff_rot u) f)))).
    - assert (k : class_card rot_rel (class_of rot_rel u) = p).
      { refine (_ @ fcard_finnat_tuple m). symmetry. apply fcard_equiv'.
        refine (Build_Equiv (FinNat p) {v : unit_tuples & rot_rel u v}
                  (fun k => (rot_tuple k.1 u; tr (k; idpath))) _).
        apply isequiv_surj_emb.
        - apply BuildIsSurjection. intros [v r]. strip_truncations. destruct r as [k q].
          apply tr. exists k. apply path_sigma_hprop. exact (path_sigma_hprop (rot_tuple k.1 u) v q).
        - apply isembedding_isinj_hset. intros i j q.
          exact (rot_inj u.1 n i j (ap pr1 (ap pr1 q))). }
      rewrite k. exact (nat_divides_refl p).
  Qed.

  (** [p] divides the number of tuples of product [e] exactly when it
      divides the number of solitary ones. *)
  Definition divides_rot_solitary := divides_solitary_iff rot_rel p rot_class_card.
End RotationClasses.

(** Rotating the constant tuple of [true] gives it back. *)
Example rot_const_bool (k : nat) : rot 2 k (fun _ => true) = (fun _ => true) := idpath.
