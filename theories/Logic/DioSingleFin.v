(** The unknowns of a single equation over ℕ-indexed unknowns
    ([DioSingleList]'s [nsingle]) renamed into [Fin n], one more than
    the largest that occurs ([ns_fin]), with the same solvability at
    every valuation of the parameters (Proposition 4.5,
    [ns_fin_spec]); with Corollary 4.4 this gives [DioSingle]'s finite
    form ([drel_single_elem]).

    Written here, following Larchey-Wendling and Forster, "Hilbert's
    tenth problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 4, Proposition 4.5, p. 35:13. The source's
    polynomials take the types of unknowns and parameters as
    arguments; here the parameters stay ℕ, where the source allows any
    type. The size kept by Proposition 4.5 is not proved.

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import Truncations.Core.
From HoTT Require Import Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin.
From Quince.Hierarchy Require Import FinNat.
From Quince.Logic Require Import DioLogic.
From Quince.Logic Require Import DioSingle.
From Quince.Logic Require Import DioFinite.
From Quince.Logic Require Import DioSingleList.

Local Open Scope nat_scope.

(** One more than the largest unknown that occurs. *)
Fixpoint np_ubound (p : npoly) : nat
  := match p with
     | np_cst _ | np_par _ => 0
     | np_unk u => S u
     | np_add p q | np_mul p q => nat_max (np_ubound p) (np_ubound q)
     end.

Example np_ubound_example : np_ubound (np_add (np_unk 3) (np_mul (np_unk 1) (np_par 7))) = 4
  := idpath.

Lemma np_eval_bound (p : npoly) (φ φ' ν : nat -> nat)
  (h : forall x, x < np_ubound p -> φ x = φ' x)
  : np_eval p φ ν = np_eval p φ' ν.
Proof.
  induction p as [k | u | j | p IHp q IHq | p IHp q IHq]; cbn in *.
  1, 3: reflexivity.
  1: exact (h u (leq_refl _)).
  all: refine (ap011 _ (IHp _) (IHq _)); intros x hx; apply h;
    [exact (lt_lt_leq_trans hx (leq_nat_max_l _ _))
    | exact (lt_lt_leq_trans hx (leq_nat_max_r _ _))].
Qed.

(** Unknowns below [n] go to [Fin n], the others to [0]. *)
Fixpoint np_fin (n : nat) (p : npoly) : upoly n
  := match p with
     | np_cst k => up_cst k
     | np_unk u => match fin_of_nat_opt n u with inl i => up_unk i | inr _ => up_cst 0 end
     | np_par j => up_par j
     | np_add p q => up_add (np_fin n p) (np_fin n q)
     | np_mul p q => up_mul (np_fin n p) (np_fin n q)
     end.

Example np_fin_example : np_fin 1 (np_add (np_unk 0) (np_unk 1))
  = up_add (up_unk (inr tt : Fin 1)) (up_cst 0) := idpath.

Lemma up_eval_np_fin (n : nat) (p : npoly) (w : Fin n -> nat) (ν : nat -> nat)
  : up_eval (np_fin n p) w ν = np_eval p (vext w) ν.
Proof.
  induction p as [k | u | j | p IHp q IHq | p IHp q IHq]; cbn.
  - reflexivity.
  - unfold vext. destruct (fin_of_nat_opt n u); reflexivity.
  - reflexivity.
  - exact (ap011 nat_add IHp IHq).
  - exact (ap011 nat_mul IHp IHq).
Qed.

(** Below [n], [vext] of a valuation read on [Fin n] gives it back. *)
Lemma vext_below (n : nat) (φ : nat -> nat) (x : nat) (hx : x < n)
  : vext (fun i : Fin n => φ (fin_to_nat i)) x = φ x.
Proof.
  assert (e : fin_to_nat (finnat_to_fin (x; hx)) = x)
    by exact (ap pr1 (path_finnat_to_fin_to_finnat (x; hx))).
  exact (ap (vext _) e^ @ vext_fin _ _ @ ap φ e).
Qed.

Definition ns_fin (E : nsingle) : dsingle
  := let n := nat_max (np_ubound (fst E)) (np_ubound (snd E)) in
     (n; (np_fin n (fst E), np_fin n (snd E))).

Example ns_fin_example : (ns_fin (np_unk 2, np_par 0)).1 = 3 := idpath.

(** Proposition 4.5. *)
Theorem ns_fin_spec (E : nsingle) (ν : nat -> nat)
  : hexists (fun φ => ns_sem E φ ν) <-> ds_sem (ns_fin E) ν.
Proof.
  destruct E as [p q]. unfold ns_fin, ds_sem, ns_sem; cbn.
  set (n := nat_max (np_ubound p) (np_ubound q)).
  split; apply Trunc_functor.
  - intros [φ e]. exists (fun i => φ (fin_to_nat i)). rewrite !up_eval_np_fin.
    refine (_ @ e @ _); apply np_eval_bound; intros x hx; [|symmetry]; apply vext_below.
    + exact (lt_lt_leq_trans hx (leq_nat_max_l _ _)).
    + exact (lt_lt_leq_trans hx (leq_nat_max_r _ _)).
  - intros [w e]. exists (vext w). rewrite !up_eval_np_fin in e. exact e.
Qed.

(** Corollary 4.4 and Proposition 4.5 together: [DioSingle]'s
    [drel_single], by the source's route through elementary
    constraints. *)
Theorem drel_single_elem {R : (nat -> nat) -> Type} (h : Drel R)
  : {E : dsingle & forall ν, R ν <-> ds_sem E ν}.
Proof.
  destruct (drel_nsingle h) as [E hE]. exists (ns_fin E). intro ν.
  exact (iff_compose (hE ν) (ns_fin_spec E ν)).
Defined. (* data: the equation is read off *)
