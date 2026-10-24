(** The reflective core of [linarith]: hypotheses as pairs of linear
    terms, their translation to constraints and its soundness, the
    hypotheses as a chain of implications into [Empty], the lemma
    [linarith_sound] that reduces such a chain to a Boolean check, the
    linearity of every term and a Fourier-Motzkin refutation over [Q],
    the negation of a goal [a < b] or [a ≤ b] by trichotomy, and an
    equality as two inequalities. The reification and the tactic are
    Linarith.v.

    Original. The design follows Rocq Stdlib's Lra (rocq-stdlib 9.1.0)
    in outline: reflection over a syntax, a check computed in Gallina,
    no plugin.

    Contents:
    1. Hypotheses as pairs of linear terms; the check
    2. Soundness
    3. Negating the goal; equalities

    Layer: Numbers.
    Dependencies: Rationals, OfQ, LinearForm, LinearTerm,
    LinearConstraint, FourierMotzkin, Hierarchy Operations, Notations,
    Orders, Monoid, Ring, Field, OrderedRing, OrderedField,
    OrderedSquares, HoTT Basics, Types, Hierarchy List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Lattice Orders Monoid
  Ring Field.
From Quince.Hierarchy Require Import OrderedRing OrderedField OrderedSquares.
From Quince.Numbers Require Import Rationals OfQ LinearForm LinearTerm LinearConstraint.
From Quince.Numbers Require Import FourierMotzkin.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Hypotheses *)

(** [lhs < rhs] when strict, [lhs ≤ rhs] otherwise. *)
Record LinHyp := Build_LinHyp { hyp_lhs : LinTerm ; hyp_rhs : LinTerm ; hyp_strict : Bool }.

Definition hyp_linearb (h : LinHyp) : Bool
  := andb (lin_linearb (hyp_lhs h)) (lin_linearb (hyp_rhs h)).

Definition hyp_to_cst (h : LinHyp) : Constraint
  := Build_Constraint (lin_normalise (lin_sub (hyp_rhs h) (hyp_lhs h))) (hyp_strict h).

Fixpoint hyps_linearb (hs : list LinHyp) : Bool :=
  match hs with
  | nil => true
  | h :: hs' => andb (hyp_linearb h) (hyps_linearb hs')
  end.

Definition linarith_check (hs : list LinHyp) : Bool
  := andb (hyps_linearb hs) (fm_refute (list_map hyp_to_cst hs)).

(** The environment of a list of atoms. *)
Fixpoint env_nth {F : Type} `{Zero F} (l : list F) (n : nat) : F :=
  match l, n with
  | nil, _ => 0
  | x :: _, O => x
  | _ :: l', S n => env_nth l' n
  end.

(** * 2. Soundness *)

Section Soundness.

  Context {F : Type} `{IsOrderedField F}.

  Definition hyp_holds (env : nat -> F) (h : LinHyp) : Type
    := if hyp_strict h then lin_den env (hyp_lhs h) < lin_den env (hyp_rhs h)
       else lin_den env (hyp_lhs h) ≤ lin_den env (hyp_rhs h).

  Lemma hyp_to_cst_sound (env : nat -> F) (h : LinHyp)
    (l : hyp_linearb h = true) (k : hyp_holds env h) : cst_holds env (hyp_to_cst h).
  Proof.
    destruct h as [a b [|]]; unfold hyp_holds, hyp_to_cst, cst_holds, hyp_linearb in *;
      cbn [hyp_lhs hyp_rhs hyp_strict cst_form cst_strict] in *;
      destruct (andb_true _ _ l) as [la lb];
      rewrite (lin_normalise_sound env (lin_sub b a) (ap011 andb lb la)); cbn [lin_den].
    - exact (sub_pos_of_lt _ _ k).
    - exact (sub_nonneg_of_le _ _ k).
  Qed.

  Lemma for_all_hyp_to_cst (env : nat -> F) (hs : list LinHyp)
    (l : hyps_linearb hs = true) (k : for_all (hyp_holds env) hs)
    : for_all (cst_holds env) (list_map hyp_to_cst hs).
  Proof.
    induction hs as [| h hs IH]; cbn in *.
    - exact tt.
    - destruct (andb_true _ _ l) as [lh lhs].
      exact (hyp_to_cst_sound env h lh (fst k), IH lhs (snd k)).
  Qed.

  (** The hypotheses as a chain of implications into [Empty]. *)
  Fixpoint hyps_arrow (env : nat -> F) (hs : list LinHyp) : Type :=
    match hs with
    | nil => Empty
    | h :: hs' => hyp_holds env h -> hyps_arrow env hs'
    end.

  Lemma hyps_arrow_of (env : nat -> F) (hs : list LinHyp)
    (k : for_all (hyp_holds env) hs -> Empty) : hyps_arrow env hs.
  Proof.
    induction hs as [| h hs IH]; cbn.
    - exact (k tt).
    - intro p. apply IH. intro r. exact (k (p, r)).
  Qed.

  Theorem linarith_sound (env : nat -> F) (hs : list LinHyp)
    (e : linarith_check hs = true) : hyps_arrow env hs.
  Proof.
    apply hyps_arrow_of. intro k. destruct (andb_true _ _ e) as [l r].
    exact (fm_refute_sound env _ r (for_all_hyp_to_cst env hs l k)).
  Qed.

  (** * 3. Negating the goal; equalities *)

  Lemma linarith_lt (a b : F) (k : b ≤ a -> Empty) : a < b.
  Proof.
    destruct (ordered_field_trichotomy a b) as [[l | e] | g].
    - exact l.
    - destruct e. exact (Empty_rec (k (reflexivity a))).
    - exact (Empty_rec (k (strict_ordered_ring_lt_le _ _ g))).
  Qed.

  Lemma linarith_le (a b : F) (k : b < a -> Empty) : a ≤ b.
  Proof.
    destruct (ordered_field_trichotomy a b) as [[l | e] | g].
    - exact (strict_ordered_ring_lt_le _ _ l).
    - destruct e. exact (reflexivity a).
    - exact (Empty_rec (k g)).
  Qed.

  (** An equality hypothesis is read as two non-strict inequalities,
      and an equality goal is proved as two. *)
  Lemma linarith_eq_le (a b : F) (p : a = b) : a ≤ b.
  Proof. destruct p. exact (reflexivity a). Qed.

  Lemma linarith_eq (a b : F) (h1 : a ≤ b) (h2 : b ≤ a) : a = b.
  Proof. exact (antisymmetry le a b h1 h2). Qed.

End Soundness.
