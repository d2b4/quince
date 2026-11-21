(** The problems of the H10 reduction chain, and the chain from Minsky
    machines to Hilbert's tenth problem. Each problem of Figure 1 from
    MM on is a predicate on its instances: a Minsky machine halting
    from registers given by a list ([mm_problem]), a regular FRACTRAN
    program halting from a state ([fr_problem]), a formula of
    Diophantine logic at a valuation ([dioform_problem]), a list of
    elementary constraints satisfiable at a valuation
    ([dioelem_problem]), one equation over ℕ-indexed unknowns and
    parameters solvable at a valuation ([diosingle_problem]), and
    [QPrimeH10]'s [h10], one equation with no parameters. Each link is
    a many-one reduction, and their composite reduces MM to H10
    ([mm_h10]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5: Figure 1, p. 35:3, and Theorem 7.4, p. 35:20, whose
    proof combines Theorems 6.3 and 7.3 and Corollary 4.4. Differences:
    Theorem 7.4's chain begins [Halt ⪯ PCP ⪯ MM], and those two links,
    over Turing machines and PCP, are not here; the chain here begins
    at MM. An MM instance is a program with a list of register values
    rather than a vector over its [n] registers: registers past the
    list hold [0] ([list_val]), and the number of registers is read
    off the program ([mm_bound]). Figure 1's FRACTRAN entry names its
    start [s] and then [x]; [fr_problem] uses one start.

    Contents:
    1. The problems of Figure 1
    2. The links
    3. Theorem 7.4 from MM on

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Fin FinBlocks.
From Quince.Combinatorics Require Import NatPrime.
From Quince.Logic Require Import SyntheticComputability Diophantine DioLogic DioFun
  DioElem DioElemNormal DioSingle DioSingleList DioSingleFin Fractran DioFractran Minsky
  MinskyFractran MinskyFractranHalt DioMinsky QPrimeH10.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The problems of Figure 1 *)

(** Register values from a list: [0] past its end. *)
Definition list_val (l : list nat) (i : nat) : nat
  := match nth l i with Some x => x | None => 0 end.

Example list_val_example : (list_val (3 :: 5 :: nil) 1, list_val (3 :: 5 :: nil) 7) = (5, 0)
  := idpath.

(** MM: does the machine, started at label [1], halt from the
    registers the list gives? *)
Definition mm_inst : Type := list mm_instr * list nat.

Definition mm_problem (I : mm_inst) : Type := mm_halts 1 (fst I) (1, list_val (snd I)).

(** The empty machine halts at once. *)
Example mm_problem_nil : mm_problem (nil, nil) := mm_halts_out 1 nil _ idpath.

(** FRACTRAN: does the regular program halt from the state? *)
Definition fr_inst : Type := {Q : list (nat * nat) & fr_regular Q} * nat.

Definition fr_problem (I : fr_inst) : Type := fr_halts (fst I).1 (snd I).

(** [[1/2]] halts from [4]. *)
Example fr_problem_example : fr_problem ((((1, 2) :: nil); (_, tt)), 4) := fr_halts_example.

(** DIO_FORM: does the formula hold at the valuation? *)
Definition dioform_inst : Type := dform * (nat -> nat).

Definition dioform_problem (I : dioform_inst) : Type := df_sem (fst I) (snd I).

Example dioform_problem_example : dioform_problem (df_cst 0 4, fun _ => 4) := idpath.

(** DIO_ELEM: are the constraints satisfiable together at the
    valuation? *)
Definition dioelem_inst : Type := list dcstr * (nat -> nat).

Definition dioelem_problem (I : dioelem_inst) : Type
  := hexists (fun φ => dcs_sem (fst I) φ (snd I)).

(** The empty list of constraints is satisfiable. *)
Example dioelem_problem_nil : dioelem_problem (nil, fun _ => 0) := tr ((fun _ => 0); tt).

(** DIO_SINGLE: has the equation a solution at the valuation? *)
Definition diosingle_inst : Type := nsingle * (nat -> nat).

Definition diosingle_problem (I : diosingle_inst) : Type
  := hexists (fun φ => ns_sem (fst I) φ (snd I)).

Example diosingle_problem_example
  : diosingle_problem ((np_add (np_unk 0) (np_unk 0), np_par 0), fun _ => 6)
  := tr ((fun _ => 3); idpath).

(** * 2. The links *)

(** Two reductions compose. *)
Definition reduction_compose {X Y Z : Type} {P : X -> Type} {Q : Y -> Type} {R : Z -> Type}
  (f : {r : X -> Y & reduction P Q r}) (g : {r : Y -> Z & reduction Q R r})
  : {r : X -> Z & reduction P R r}
  := (fun x => g.1 (f.1 x); fun x => iff_compose (f.2 x) (g.2 (f.1 x))).

Example reduction_compose_example
  : (reduction_compose (P := fun _ : nat => Unit) (Q := fun _ => Unit) (R := fun _ => Unit)
       (S; fun _ => (idmap, idmap)) (S; fun _ => (idmap, idmap))).1 0 = 2
  := idpath.

(** Theorem 6.3: MM to FRACTRAN, with as many registers as the program
    names. *)
Theorem mm_fractran_red `{Funext}
  : {r : mm_inst -> fr_inst & reduction mm_problem fr_problem r}.
Proof.
  srefine (fun I => let w := mm_fractran (mm_bound (fst I)) (fst I)
                                         (mm_regs_bound 1 (fst I)) in
                    ((w.1; fst w.2), _); _).
  - exact (nat_of_prime (mf_p 1)
           * mf_regs (fun j => mf_q j.+1) (mm_bound (fst I)) (list_val (snd I))).
  - intro I. exact (snd (mm_fractran _ _ (mm_regs_bound 1 (fst I))).2 _).
Defined. (* data: the reduction function is read off *)

(** Theorem 7.3: FRACTRAN to DIO_FORM, the state as parameter [0]. *)
Theorem fractran_dioform_red `{Funext}
  : {r : fr_inst -> dioform_inst & reduction fr_problem dioform_problem r}.
Proof.
  exists (fun I => ((drel_fr_halts (fst I).1 (dfun_var 0)).1, fun _ => snd I)).
  intro I. exact (iff_inverse ((drel_fr_halts (fst I).1 (dfun_var 0)).2 (fun _ => snd I))).
Defined. (* data: the reduction function is read off *)

(** Theorem 3.1: DIO_FORM to DIO_ELEM. *)
Theorem dioform_dioelem_red
  : {r : dioform_inst -> dioelem_inst & reduction dioform_problem dioelem_problem r}.
Proof.
  exists (fun I => ((df_elem (fst I)).1, snd I)).
  intro I. exact ((df_elem (fst I)).2 (snd I)).
Defined. (* data: the reduction function is read off *)

(** Theorem 4.3: DIO_ELEM to DIO_SINGLE. *)
Theorem dioelem_diosingle_red
  : {r : dioelem_inst -> diosingle_inst & reduction dioelem_problem diosingle_problem r}.
Proof.
  exists (fun I => (dcs_single (fst I), snd I)).
  intro I. split; apply Trunc_functor; intros [φ h]; exists φ; apply (dcs_single_spec _ φ _); exact h.
Defined. (* data: the reduction function is read off *)

(** Parameters replaced by their values, unknowns read as the first
    block of [Fin (m + 0)]. *)
Fixpoint up_close {m : nat} (p : upoly m) (ν : nat -> nat) : dpoly (m + 0)
  := match p with
     | up_cst k => dp_cst k
     | up_unk i => dp_var (fin_l m 0 i)
     | up_par j => dp_cst (ν j)
     | up_add p q => dp_add (up_close p ν) (up_close q ν)
     | up_mul p q => dp_mul (up_close p ν) (up_close q ν)
     end.

Example up_close_example
  : up_close (m := 0) (up_add (up_par 1) (up_cst 2)) (fun j => j) = dp_add (dp_cst 1) (dp_cst 2)
  := idpath.

Lemma dp_eval_up_close {m : nat} (p : upoly m) (ν : nat -> nat) (w : Fin m -> nat)
  : dp_eval (up_close p ν) (fin_app m 0 w fin0_nat) = up_eval p w ν.
Proof.
  induction p as [k | i | j | p IHp q IHq | p IHp q IHq]; cbn.
  - reflexivity.
  - exact (fin_app_l m 0 w fin0_nat i).
  - reflexivity.
  - exact (ap011 nat_add IHp IHq).
  - exact (ap011 nat_mul IHp IHq).
Qed.

(** An equation with unknowns [Fin m] closed at [ν], as an instance of
    [h10]. *)
Definition ds_close (E : dsingle) (ν : nat -> nat) : h10_problem
  := (E.1; (up_close (fst E.2) ν, up_close (snd E.2) ν)).

Example ds_close_example
  : ds_close (0; (up_par 0, up_cst 3)) (fun _ => 3) = (0; (dp_cst 3, dp_cst 3))
  := idpath.

Lemma ds_close_iff (E : dsingle) (ν : nat -> nat) : ds_sem E ν <-> h10 (ds_close E ν).
Proof.
  unfold h10, ds_close, dio_solvable, ds_sem; cbn.
  split; apply Trunc_functor; intros [w h]; exists w.
  - exact (dp_eval_up_close _ ν w @ h @ (dp_eval_up_close _ ν w)^).
  - exact ((dp_eval_up_close _ ν w)^ @ h @ dp_eval_up_close _ ν w).
Qed.

(** Proposition 4.5 and the parameters' values: DIO_SINGLE to H10. *)
Theorem diosingle_h10_red
  : {r : diosingle_inst -> h10_problem & reduction diosingle_problem h10 r}.
Proof.
  exists (fun I => ds_close (ns_fin (fst I)) (snd I)).
  intro I. exact (iff_compose (ns_fin_spec (fst I) (snd I)) (ds_close_iff _ _)).
Defined. (* data: the reduction function is read off *)

(** * 3. Theorem 7.4 from MM on *)

(** [MM ⪯ FRACTRAN ⪯ DIO_FORM ⪯ DIO_ELEM ⪯ DIO_SINGLE ⪯ H10]. *)
Theorem mm_h10 `{Funext} : {r : mm_inst -> h10_problem & reduction mm_problem h10 r}.
Proof.
  refine (reduction_compose mm_fractran_red _).
  refine (reduction_compose fractran_dioform_red _).
  refine (reduction_compose dioform_dioelem_red _).
  exact (reduction_compose dioelem_diosingle_red diosingle_h10_red).
Defined. (* data: the reduction function is read off *)

(** So a decider of [h10] decides MM. *)
Corollary h10_decider_mm `{Funext} (d : h10_problem -> Bool) (hd : decider h10 d)
  : decider mm_problem (fun I => d (mm_h10.1 I)).
Proof.
  exact (decider_reduction mm_problem h10 mm_h10.1 mm_h10.2 d hd).
Qed.
