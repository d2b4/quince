(** The check of [linarith] with products distributed over sums. The
    monomials of a list of hypotheses are numbered in a table, and each
    hypothesis, expanded by LinarithPoly.v, becomes a linear one over
    the monomials, a monomial read as one variable whose value is its
    product; LinarithSound.v's check then refutes those.
    [linarith_poly_sound] reduces the chain of hypotheses to that check,
    as [linarith_sound] does for linear terms.

    Original.

    Contents:
    1. Hypotheses over the table of monomials; the check
    2. Soundness
    3. Examples

    Layer: Numbers.
    Dependencies: Monomial, LinarithPoly, Rationals, RationalsField,
    LinearForm, LinearTerm, LinarithSound, Hierarchy Operations,
    Notations, Monoid, Ring, Field, OrderedRing; Hierarchy List; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Lattice Monoid Ring
  Field OrderedRing.
From Quince.Numbers Require Import Monomial Rationals RationalsField LinearForm LinearTerm.
From Quince.Numbers Require Import LinarithSound LinarithPoly.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Hypotheses over the table of monomials; the check *)

Fixpoint mono_index (tbl : list (list nat)) (m : list nat) : option nat :=
  match tbl with
  | nil => None
  | m' :: tbl' =>
      if mono_eqb m' m then Some O
      else match mono_index tbl' m with Some k => Some (S k) | None => None end
  end.

(** A monomial is a variable, numbered by the table, and the empty
    monomial a constant. *)
Definition mono_to_lin (tbl : list (list nat)) (u : Q * list nat) : LinTerm :=
  match snd u with
  | nil => lin_const (fst u)
  | _ :: _ =>
      match mono_index tbl (snd u) with
      | Some k => lin_scale (fst u) (lin_var k)
      | None => lin_const (fst u)
      end
  end.

Fixpoint poly_to_lin (tbl : list (list nat)) (p : Poly) : LinTerm :=
  match p with
  | nil => lin_zero
  | u :: p' => lin_add (mono_to_lin tbl u) (poly_to_lin tbl p')
  end.

Fixpoint poly_foundb (tbl : list (list nat)) (p : Poly) : Bool :=
  match p with
  | nil => true
  | (_, nil) :: p' => poly_foundb tbl p'
  | (_, m) :: p' =>
      match mono_index tbl m with Some _ => poly_foundb tbl p' | None => false end
  end.

Definition table_add (tbl : list (list nat)) (p : Poly) : list (list nat)
  := fold_left (fun tbl u =>
       match snd u with
       | nil => tbl
       | _ :: _ => match mono_index tbl (snd u) with Some _ => tbl | None => tbl ++ [snd u] end
       end) p tbl.

Definition poly_table (hs : list LinHyp) : list (list nat)
  := fold_left (fun tbl h => table_add (table_add tbl (poly_of (hyp_lhs h))) (poly_of (hyp_rhs h)))
       hs nil.

Definition hyp_poly (tbl : list (list nat)) (h : LinHyp) : LinHyp
  := Build_LinHyp (poly_to_lin tbl (poly_of (hyp_lhs h))) (poly_to_lin tbl (poly_of (hyp_rhs h)))
       (hyp_strict h).

Definition hyp_polyb (tbl : list (list nat)) (h : LinHyp) : Bool
  := andb (andb (poly_okb (hyp_lhs h)) (poly_okb (hyp_rhs h)))
       (andb (poly_foundb tbl (poly_of (hyp_lhs h))) (poly_foundb tbl (poly_of (hyp_rhs h)))).

Fixpoint hyps_polyb (tbl : list (list nat)) (hs : list LinHyp) : Bool :=
  match hs with
  | nil => true
  | h :: hs' => andb (hyp_polyb tbl h) (hyps_polyb tbl hs')
  end.

Definition linarith_poly_check (hs : list LinHyp) : Bool
  := let tbl := poly_table hs in
     andb (hyps_polyb tbl hs) (linarith_check (list_map (hyp_poly tbl) hs)).

(** * 2. Soundness *)

Section Soundness.

  Context {F : Type} `{IsOrderedField F} (env : nat -> F).

  (** The table's environment: the i-th monomial's product. *)
  Definition mono_env (tbl : list (list nat)) : nat -> F := env_nth (list_map (mono_den env) tbl).

  Lemma mono_index_sound (tbl : list (list nat)) (m : list nat) (k : nat)
    (e : mono_index tbl m = Some k) : mono_env tbl k = mono_den env m.
  Proof.
    unfold mono_env. revert k e. induction tbl as [| m' tbl IH]; intros k e; cbn in e.
    - exact (Empty_rec (transport (fun w => match w with None => Unit | Some _ => Empty end) e tt)).
    - remember (mono_eqb m' m) as b eqn:q; destruct b.
      + destruct (ap (fun w => match w with Some j => j | None => O end) e).
        exact (ap (mono_den env) (mono_eqb_eq m' m q)).
      + remember (mono_index tbl m) as w eqn:r; destruct w as [j |].
        * destruct (ap (fun w => match w with Some j => j | None => O end) e).
          exact (IH j idpath).
        * exact (Empty_rec (transport (fun w => match w with None => Unit | Some _ => Empty end) e tt)).
  Qed.

  Lemma poly_to_lin_sound (tbl : list (list nat)) (p : Poly) (f : poly_foundb tbl p = true)
    : lin_den (mono_env tbl) (poly_to_lin tbl p) = poly_den env p.
  Proof.
    induction p as [| [q [| i m]] p IH]; cbn [poly_to_lin poly_den lin_den poly_foundb] in *.
    - reflexivity.
    - exact (ap011 plus (monoid_unit_r (op := mult) _)^ (IH f)).
    - unfold mono_to_lin; cbn [fst snd].
      remember (mono_index tbl (i :: m)) as w eqn:e; destruct w as [k |].
      + cbn [lin_den]. exact (ap011 plus (ap (mult _) (mono_index_sound tbl _ k e)) (IH f)).
      + exact (Empty_rec (false_ne_true f)).
  Qed.

  Lemma hyp_poly_holds (tbl : list (list nat)) (h : LinHyp) (b : hyp_polyb tbl h = true)
    (k : hyp_holds env h) : hyp_holds (mono_env tbl) (hyp_poly tbl h).
  Proof.
    destruct h as [x y s]; unfold hyp_polyb, hyp_poly, hyp_holds in *;
      cbn [hyp_lhs hyp_rhs hyp_strict] in *.
    destruct (andb_true _ _ b) as [ok f]. destruct (andb_true _ _ ok) as [ox oy].
    destruct (andb_true _ _ f) as [fx fy].
    rewrite (poly_to_lin_sound tbl _ fx), (poly_to_lin_sound tbl _ fy), (poly_of_sound env x ox),
      (poly_of_sound env y oy).
    exact k.
  Qed.

  Lemma for_all_hyp_poly (tbl : list (list nat)) (hs : list LinHyp)
    (b : hyps_polyb tbl hs = true) (k : for_all (hyp_holds env) hs)
    : for_all (hyp_holds (mono_env tbl)) (list_map (hyp_poly tbl) hs).
  Proof.
    induction hs as [| h hs IH]; cbn in *.
    - exact tt.
    - destruct (andb_true _ _ b) as [bh bs].
      exact (hyp_poly_holds tbl h bh (fst k), IH bs (snd k)).
  Qed.

End Soundness.

Lemma hyps_arrow_for_all {F : Type} `{IsOrderedField F} (env : nat -> F) (hs : list LinHyp)
  (a : hyps_arrow env hs) (k : for_all (hyp_holds env) hs) : Empty.
Proof.
  induction hs as [| h hs IH]; cbn in *.
  - exact a.
  - exact (IH (a (fst k)) (snd k)).
Qed.

Theorem linarith_poly_sound {F : Type} `{IsOrderedField F} (env : nat -> F) (hs : list LinHyp)
  (e : linarith_poly_check hs = true) : hyps_arrow env hs.
Proof.
  unfold linarith_poly_check in e. destruct (andb_true _ _ e) as [b c].
  apply hyps_arrow_of. intro k.
  exact (hyps_arrow_for_all _ _ (linarith_sound (mono_env env (poly_table hs)) _ c)
           (for_all_hyp_poly env _ hs b k)).
Qed.

(** * 3. Examples *)

(** [x₀ x₁ < 0] and [0 ≤ x₁ x₀] share one monomial, which the table
    numbers [0], and are refuted together. *)
Definition hyps_comm : list LinHyp
  := Build_LinHyp (lin_mult (lin_var 0) (lin_var 1)) lin_zero true
     :: Build_LinHyp lin_zero (lin_mult (lin_var 1) (lin_var 0)) false :: nil.

Example poly_table_comm : poly_table hyps_comm = ((0 :: 1 :: nil) :: nil)%nat := idpath.

Example mono_index_comm : mono_index (poly_table hyps_comm) (0 :: 1 :: nil)%nat = Some 0%nat
  := idpath.

Example linarith_poly_check_comm : linarith_poly_check hyps_comm = true := idpath.

(** The linear check alone reads the two products as two atoms and
    does not refute them. *)
Example linarith_check_comm : linarith_check hyps_comm = false := idpath.
