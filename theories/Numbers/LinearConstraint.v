(** Linear constraints: a linear form with a flag, read as [0 < f] when
    strict and [0 ≤ f] otherwise; when one holds in an ordered field
    under an environment; the positive combination of two constraints,
    which holds when both do; and a Boolean test that a constraint is
    constant and false, which then holds under no environment.

    Original. The certificate idea is Rocq Stdlib micromega/Fourier and
    RingMicromega's [checker] (rocq-stdlib 9.1.0): a contradiction is a
    positive combination of hypotheses that is a false constant; here
    the combinations are formed one pair at a time.

    Contents:
    1. Constraints, coefficients, combination, the contradiction test
    2. When a constraint holds; combination is sound
    3. The contradiction test is sound
    4. Examples

    Layer: Numbers.
    Dependencies: Int, Rationals, RationalsRing, RationalsField,
    RationalsOrder, RationalsOrderedField, OfQ, OfQOrder, LinearForm,
    Hierarchy Operations, Notations, Orders, Monoid, Ring, Field,
    OrderedRing, OrderedField, HoTT Basics, Types, Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid Ring Field.
From Quince.Hierarchy Require Import OrderedRing OrderedField.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField.
From Quince.Numbers Require Import RationalsOrder RationalsOrderedField OfQ OfQOrder.
From Quince.Numbers Require Import LinearForm.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Constraints *)

Record Constraint := Build_Constraint { cst_form : LinForm ; cst_strict : Bool }.

(** [a f + b g], strict when either is. *)
Definition cst_combine (a b : Q) (c d : Constraint) : Constraint
  := Build_Constraint (lf_add (lf_scale a (cst_form c)) (lf_scale b (cst_form d)))
       (orb (cst_strict c) (cst_strict d)).

(** The k-th coefficient; a missing one is zero. *)
Fixpoint coefs_nth (cs : list Q) (k : nat) : Q :=
  match cs, k with
  | nil, _ => 0
  | c :: _, O => c
  | _ :: cs', S k => coefs_nth cs' k
  end.

Definition cst_coef (k : nat) (c : Constraint) : Q := coefs_nth (lf_coefs (cst_form c)) k.

Fixpoint coefs_zerob (cs : list Q) : Bool :=
  match cs with
  | nil => true
  | c :: cs' => andb (Q_eqb c 0) (coefs_zerob cs')
  end.

(** A constant constraint that is false: [0 < k] with [k ≤ 0], or
    [0 ≤ k] with [k < 0]. *)
Definition cst_contra (c : Constraint) : Bool
  := andb (coefs_zerob (lf_coefs (cst_form c)))
       (if cst_strict c then Q_leb (lf_const (cst_form c)) 0
        else Q_ltb (lf_const (cst_form c)) 0).

Lemma andb_true (a b : Bool) (e : andb a b = true) : (a = true) * (b = true).
Proof.
  destruct a, b; try exact (idpath, idpath);
    exact (Empty_rec (false_ne_true e)).
Qed.

(** * 2. When a constraint holds *)

Section Holds.

  Context {F : Type} `{IsOrderedField F}.

  Definition cst_holds (env : nat -> F) (c : Constraint) : Type
    := if cst_strict c then 0 < lf_den env (cst_form c) else 0 ≤ lf_den env (cst_form c).

  Lemma of_Q_pos (a : Q) (p : 0 < a) : 0 < of_Q (F := F) a.
  Proof. exact (transport (fun w => w < _) of_Q_zero (of_Q_lt 0 a p)). Qed.

  Lemma cst_holds_combine (env : nat -> F) (a b : Q) (c d : Constraint)
    (pa : 0 < a) (pb : 0 < b) (hc : cst_holds env c) (hd : cst_holds env d)
    : cst_holds env (cst_combine a b c d).
  Proof.
    destruct c as [fc [|]], d as [fd [|]];
      unfold cst_holds, cst_combine in *; cbn [cst_form cst_strict orb] in *;
      rewrite lf_den_add, !lf_den_scale;
      pose proof (of_Q_pos a pa) as qa; pose proof (of_Q_pos b pb) as qb.
    - exact (plus_pos_nonneg _ _ (strict_ordered_ring_mult_pos _ _ qa hc)
               (mult_pos_nonneg _ _ qb (strict_ordered_ring_lt_le _ _ hd))).
    - exact (plus_pos_nonneg _ _ (strict_ordered_ring_mult_pos _ _ qa hc)
               (mult_pos_nonneg _ _ qb hd)).
    - exact (plus_nonneg_pos _ _ (mult_pos_nonneg _ _ qa hc)
               (strict_ordered_ring_mult_pos _ _ qb hd)).
    - exact (ordered_ring_plus_nonneg _ _ (mult_pos_nonneg _ _ qa hc)
               (mult_pos_nonneg _ _ qb hd)).
  Qed.

  (** * 3. The contradiction test *)

  Lemma coefs_den_zero (env : nat -> F) (cs : list Q) (z : coefs_zerob cs = true)
    : coefs_den env cs = 0.
  Proof.
    revert env. induction cs as [| c cs IH]; intro env; cbn in *.
    - reflexivity.
    - destruct (andb_true _ _ z) as [e z'].
      rewrite (Q_paths_of_eqb c 0 e), of_Q_zero, ring_mult_0_l, (IH z').
      exact (monoid_unit_l (op := plus) 0).
  Qed.

  Lemma cst_contra_sound (env : nat -> F) (c : Constraint)
    (k : cst_contra c = true) (h : cst_holds env c) : Empty.
  Proof.
    destruct c as [[k0 cs] [|]]; unfold cst_contra, cst_holds, lf_den in *;
      cbn [cst_form cst_strict lf_const lf_coefs] in *;
      destruct (andb_true _ _ k) as [z t];
      rewrite (coefs_den_zero env cs z), (monoid_unit_r (op := plus)) in h.
    - pose proof (of_Q_le (F := F) k0 0 t) as l. rewrite of_Q_zero in l.
      exact (strict_ordered_ring_lt_not_le _ _ h l).
    - pose proof (of_Q_lt (F := F) k0 0 t) as l. rewrite of_Q_zero in l.
      exact (strict_ordered_ring_lt_not_le _ _ l h).
  Qed.

End Holds.

(** * 4. Examples *)

Example cst_coef_var : Q_eqb (cst_coef 1 (Build_Constraint (lf_var 1) true)) 1 = true
  := idpath.

(** [0 ≤ -1] is a contradiction; [0 ≤ 0] is not. *)
Example cst_contra_neg_one : cst_contra (Build_Constraint (lf_constant (neg 1)) false) = true
  := idpath.
Example cst_contra_zero : cst_contra (Build_Constraint (lf_constant 0) false) = false
  := idpath.
