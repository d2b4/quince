(** Cauchy's theorem: if a prime [p] divides the order of a finite
    group [A], then [A] has an element [g ≠ e] with [gᵖ = e], so an
    element of order [p]. McKay's proof: the [p]-tuples of product [e]
    number [|A|^(p-1)], a multiple of [p]; their rotation classes have
    one tuple or [p] tuples, so [p] divides the number of tuples that
    rotation fixes. Those are the constant tuples [(g, ..., g)] with
    [gᵖ = e]; one is [(e, ..., e)], so there are at least [p] of them,
    and one has [g ≠ e].

    Original. The statement shape is Mathlib's
    [exists_prime_orderOf_dvd_card] (GroupTheory.Perm.Cycle.Type), and
    the proof follows the plan of its proof; nothing is copied.

    Contents:
    1. Constant tuples
    2. Cauchy's theorem

    Layer: Algebra.
    Dependencies: CauchyTuples, CauchyRotation; Combinatorics ClassCount; Hierarchy
    Operations, Notations, Monoid, Power; HoTT Basics, Types,
    Truncations, Spaces.Nat, Spaces.Finite.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core
  Spaces.Finite.FinNat Spaces.Finite.Finite.
From Quince.Combinatorics Require Import NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Power.
From Quince.Combinatorics Require Import ClassCount.
From Quince.Algebra Require Import CauchyTuples CauchyRotation.

Local Open Scope nat_scope.

Section Cauchy.
  Context `{Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{Finite A}.

  Local Notation pow := (@npow A op e).

  (** * 1. Constant tuples *)

  Section Constant.
    Context (m : nat).
    Local Notation p := (S m).
    Local Notation unit_tuples := (unit_tuples (op := op) (e := e) m).
    Local Notation rot_rel := (rot_rel (op := op) (e := e) m).

    (** A tuple that rotation fixes is constant. *)
    Lemma const_of_rot (t : Tuple (A := A) m) (f : rot m 1 t = t) (i : FinNat p)
      : t i = t (res m 0).
    Proof.
      assert (c : forall k, t (res m k) = t (res m 0)).
      { induction k as [|k IH].
        - reflexivity.
        - refine (_ @ ap10 f (res m k) @ IH).
          exact (ap t (ap (res m) (nat_add_one_r k)^ @ (res_add_l m k 1)^)). }
      exact (ap t (res_finnat m i)^ @ c i.1).
    Qed.

    Definition solitary_to_root (u : {u : unit_tuples & solitary rot_rel u})
      : {g : A & pow g p = e}.
    Proof.
      exists (u.1.1 (res m 0)).
      refine ((seqprod_const _ p)^ @ _ @ u.1.2).
      apply seqprod_ext. intros i _.
      exact (const_of_rot u.1.1 (fst (solitary_iff_rot m u.1) u.2) (res m i))^.
    Defined. (* data: the root is computed with *)

    Definition root_to_solitary (g : {g : A & pow g p = e})
      : {u : unit_tuples & solitary rot_rel u}.
    Proof.
      pose (u := ((fun _ => g.1); seqprod_const g.1 p @ g.2) : unit_tuples).
      exact (u; snd (solitary_iff_rot m u) idpath).
    Defined. (* data: the tuple is computed with *)

    Example root_to_solitary_at (g : {g : A & pow g p = e}) (i : FinNat p)
      : (root_to_solitary g).1.1 i = g.1 := idpath.

    (** The tuples rotation fixes are the [p]-th roots of [e]. *)
    Definition equiv_solitary_root
      : {u : unit_tuples & solitary rot_rel u} <~> {g : A & pow g p = e}.
    Proof.
      srapply (equiv_adjointify solitary_to_root root_to_solitary).
      - intro g. by apply path_sigma_hprop.
      - intros [[t c] s]. apply path_sigma_hprop. apply path_sigma_hprop. cbn.
        apply path_forall. intro i.
        exact (const_of_rot t (fst (solitary_iff_rot m (t; c)) s) i)^.
    Defined. (* data: the equivalence is applied *)
  End Constant.

  (** * 2. Cauchy's theorem *)

  Theorem cauchy (p : nat) (hp : IsPrime p) (d : (p | fcard A))
    : merely {g : A & ((g <> e) * (pow g p = e))%type}.
  Proof.
    destruct p as [|m]. 1: exact (Empty_rec (not_isprime_zero hp)).
    (* [p] divides the number of tuples of product [e], [|A|^(p-1)]. *)
    assert (dt : (S m | fcard (unit_tuples (op := op) (e := e) m))).
    { rewrite (fcard_unit_tuples (inv := inv) m).
      destruct m as [|m]. 1: exact (Empty_rec (not_isprime_one hp)).
      exact (nat_divides_mul_l _ d). }
    (* So [p] divides the number of roots of [e]. *)
    pose proof (fcard_equiv' (equiv_solitary_root m)) as q.
    pose proof (fst (divides_rot_solitary (inv := inv) m hp) dt) as ds.
    assert (dr : (S m | fcard {g : A & pow g (S m) = e})).
    { refine (transport (fun n => (S m | n)) (_ @ q) ds).
      exact (ap (fun fY => @fcard _ fY) (path_ishprop _ _)). }
    assert (l : 1 < fcard {g : A & pow g (S m) = e}).
    { refine (lt_lt_leq_trans (gt_one_isprime (n := S m)) _).
      exact (leq_divides _ _ (fcard_pos (e; npow_one_l (A := A) _)) dr). }
    pose proof (merely_other (e; npow_one_l (A := A) (S m)) l) as oth.
    strip_truncations. destruct oth as [[g c] n]. apply tr.
    refine (g; (_, c)). intro r. apply n. exact (path_sigma_hprop (g; c) (e; npow_one_l (A := A) (S m)) r).
  Qed.
End Cauchy.

(** In [Bool] under [xorb], [true] has order [2]. *)
Example npow_xorb_true : @npow Bool xorb false true 2 = false := idpath.
