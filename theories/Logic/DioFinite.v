(** Diophantine relations on finitely many parameters. A valuation of
    [n] parameters extends by zero to all of [nat] ([vext]), through
    the partial inverse [fin_of_nat_opt] of [fin_to_nat]. A polynomial
    with unknowns [Fin m] becomes one over [Fin (m + n)]
    ([up_to_dp]), its parameters from [n] on read as [0]. So a single
    equation restricted to [n] parameters is [IsDiophantine]
    ([ds_isdiophantine]), and so is every relation on [Fin n -> nat]
    that is Diophantine as a relation on [nat -> nat]
    ([drel_isdiophantine]).

    Original, following Larchey-Wendling and Forster, "Hilbert's
    tenth problem in Coq (extended version)", LMCS 18:1 (2022),
    section 4, Proposition 4.5 and the paragraph after it, p. 35:13.
    The source renames the unknowns that occur into [Fin n]; here they
    are in [Fin m] from the start ([DioSingle]), and it is the
    parameters that are cut down to [Fin n].

    Contents:
    1. Extending a finite valuation
    2. Polynomials over [Fin (m + n)]
    3. [Drel] gives [IsDiophantine]

    Layer: Logic.
    Dependencies: Logic DioSingle, DioFun, DioLogic, Diophantine;
    Combinatorics NatDivides; Hierarchy
    Fin, FinBlocks; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinBlocks.
From Quince.Combinatorics Require Import NatDivides.
From Quince.Logic Require Import DioLogic DioFun Diophantine DioSingle.

Local Open Scope nat_scope.

(** * 1. Extending a finite valuation *)

Lemma fin_to_nat_lt {n : nat} (i : Fin n) : fin_to_nat i < n.
Proof.
  induction n as [|n IH]; [destruct i |].
  destruct i as [i | []]; cbn.
  - exact (leq_succ_r (IH i)).
  - exact (leq_refl _).
Qed.

(** [j] as an element of [Fin n], when [j < n]. *)
Fixpoint fin_of_nat_opt (n j : nat) : Fin n + Unit
  := match n return Fin n + Unit with
     | 0 => inr tt
     | S n' => if dec_paths j n' then inl (inr tt) else functor_sum inl idmap (fin_of_nat_opt n' j)
     end.

Example fin_of_nat_opt_three : (fin_of_nat_opt 3 0, fin_of_nat_opt 3 3)
  = (inl (inl (inl (inr tt))), inr tt) := idpath.

Lemma fin_of_nat_opt_to_nat {n : nat} (i : Fin n) : fin_of_nat_opt n (fin_to_nat i) = inl i.
Proof.
  induction n as [|n IH]; [destruct i |].
  change (fin_of_nat_opt n.+1 (fin_to_nat i)) with (if dec_paths (fin_to_nat i) n
    then inl (inr tt)
    else functor_sum inl idmap (fin_of_nat_opt n (fin_to_nat i)) : Fin n.+1 + Unit).
  destruct i as [i | []].
  - destruct (dec_paths (fin_to_nat (inl i : Fin n.+1)) n) as [e | _].
    + exact (Empty_rec (lt_irrefl n (transport (fun k => k < n) e (fin_to_nat_lt i)))).
    + change (functor_sum inl idmap (fin_of_nat_opt n (fin_to_nat i))
              = inl (inl i) :> (Fin n.+1 + Unit)).
      rewrite IH. reflexivity.
  - change (fin_to_nat (inr tt : Fin n.+1)) with n.
    destruct (dec_paths n n) as [_ | c]; [reflexivity | exact (Empty_rec (c idpath))].
Qed.

Definition vext {n : nat} (v : Fin n -> nat) : nat -> nat
  := fun j => match fin_of_nat_opt n j with inl i => v i | inr _ => 0 end.

Example vext_two : (vext (n := 2) (fun i => fin_to_nat i + 5) 1, vext (n := 2) (fun _ => 5) 2)
  = (6, 0) := idpath.

Lemma vext_fin {n : nat} (v : Fin n -> nat) (i : Fin n) : vext v (fin_to_nat i) = v i.
Proof.
  unfold vext. rewrite fin_of_nat_opt_to_nat. reflexivity.
Qed.

(** * 2. Polynomials over [Fin (m + n)] *)

Fixpoint up_to_dp {m : nat} (n : nat) (p : upoly m) : dpoly (m + n)
  := match p with
     | up_cst k => dp_cst k
     | up_unk i => dp_var (fin_l m n i)
     | up_par j => match fin_of_nat_opt n j with
                   | inl i => dp_var (fin_r m n i)
                   | inr _ => dp_cst 0
                   end
     | up_add p q => dp_add (up_to_dp n p) (up_to_dp n q)
     | up_mul p q => dp_mul (up_to_dp n p) (up_to_dp n q)
     end.

Example up_to_dp_par : up_to_dp (m := 0) 1 (up_add (up_par 0) (up_par 1))
  = dp_add (dp_var (fin_r 0 1 (inr tt))) (dp_cst 0) := idpath.

Lemma dp_eval_up_to_dp {m n : nat} (p : upoly m) (w : Fin m -> nat) (v : Fin n -> nat)
  : dp_eval (up_to_dp n p) (fin_app m n w v) = up_eval p w (vext v).
Proof.
  induction p as [k | i | j | p IHp q IHq | p IHp q IHq]; cbn.
  - reflexivity.
  - exact (fin_app_l m n w v i).
  - unfold vext. destruct (fin_of_nat_opt n j) as [i | []];
      [exact (fin_app_r m n w v i) | reflexivity].
  - exact (ap011 nat_add IHp IHq).
  - exact (ap011 nat_mul IHp IHq).
Qed.

(** * 3. [Drel] gives [IsDiophantine] *)

Definition isdiophantine_equiv {n : nat} {R S : (Fin n -> nat) -> Type}
  (e : forall v, S v <-> R v) (h : IsDiophantine R)
  : IsDiophantine S
  := (h.1; (h.2.1; (h.2.2.1; fun v => iff_compose (e v) (h.2.2.2 v)))).

Example isdiophantine_equiv_formula {n : nat} {R : (Fin n -> nat) -> Type}
  (h : IsDiophantine R)
  : (isdiophantine_equiv (fun v => (idmap, idmap)) h).1 = h.1 := idpath.

(** Proposition 4.5: a single equation over [n] parameters. *)
Theorem ds_isdiophantine (n : nat) (E : dsingle)
  : IsDiophantine (fun v : Fin n -> nat => ds_sem E (vext v)).
Proof.
  exists E.1, (up_to_dp n (fst E.2)), (up_to_dp n (snd E.2)). intro v.
  split; apply Trunc_functor; intros [w e]; exists w.
  - exact (dp_eval_up_to_dp _ w v @ e @ (dp_eval_up_to_dp _ w v)^).
  - exact ((dp_eval_up_to_dp _ w v)^ @ e @ dp_eval_up_to_dp _ w v).
Defined. (* data: the polynomials are read off *)

Theorem drel_isdiophantine `{Funext} {n : nat} (R : (Fin n -> nat) -> Type)
  (h : Drel (fun ν => R (fun i => ν (fin_to_nat i))))
  : IsDiophantine R.
Proof.
  destruct (drel_single h) as [E hE].
  refine (isdiophantine_equiv _ (ds_isdiophantine n E)). intro v.
  refine (iff_compose _ (hE (vext v))).
  exact (equiv_transport R (path_forall _ _ (fun i => (vext_fin v i)^))).
Defined. (* data: the polynomials are read off *)

(** The first of two parameters does not divide the second. *)
Example isdiophantine_ndivides `{Funext}
  : IsDiophantine (fun v : Fin 2 -> nat => ~ NatDivides (v (inl (inr tt))) (v (inr tt)))
  := drel_isdiophantine _ (drel_ndivides (dfun_var 0) (dfun_var 1)).
