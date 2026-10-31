(** Minsky machines: a machine [(s, P)] is a list [P] of instructions
    [INC α] ([mm_inc]) and [DEC α p] ([mm_dec]) with consecutive labels
    from [s] ([mm_at]); [i] is outside the code when no instruction has
    label [i] ([mm_out], which is the paper's [i < s ∨ s + |P| ≤ i] by
    [mm_out_iff]). A state is a label and the registers, a valuation
    [nat -> nat] as for [Drel]. [INC α] adds one to register [α] and
    moves on; [DEC α p] takes one from [α] and moves on, or jumps to
    [p] when [α] is [0] ([mm_exec], [mm_step]). [(s, P)] halts from a
    state when it reaches, in finitely many steps, a label outside its
    code ([mm_halts]). A self loop is an instruction [i : DEC α i]
    ([mm_no_self_loops]). A relation on the first [n] registers is
    MM-recognisable when some machine [(1, P)] halts from [(1, ν)],
    with every register from [n] on set to [0] ([vpad]), exactly when
    it holds ([mm_recognisable]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 6.1, pp. 35:17-35:18, after Minsky,
    "Computation: finite and infinite machines" (1967), as the paper
    cites it. The paper's registers are a vector [N^n] and its spare
    registers [m] more; here every register is there, and those the
    machine does not name are never read, so the spare registers of
    [mm_recognisable] are all those from [n] on.

    Contents:
    1. Instructions and labels
    2. One step
    3. Halting
    4. Self loops, registers and recognisable relations

    Layer: Logic.
    Dependencies: Hierarchy List, ListLength, Update; Combinatorics
    GraphPaths; Logic DioLogic; HoTT Basics, Types, Types.Option,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Types.Option Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength Update.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.Logic Require Import DioLogic.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Instructions and labels *)

Inductive mm_instr : Type :=
  | mm_inc (α : nat)
  | mm_dec (α p : nat).

(** The register an instruction names. *)
Definition mm_reg (ι : mm_instr) : nat
  := match ι with mm_inc α => α | mm_dec α _ => α end.

Example mm_reg_example : mm_reg (mm_dec 3 7) = 3 := idpath.

Lemma mm_some_none {A : Type} {a : A} (h : Some a = None) : Empty.
Proof.
  exact (transport (fun x => match x with Some _ => Unit | None => Empty end) h tt).
Qed.

(** The instruction with label [i] in [(s, P)], whose first
    instruction has label [s]. *)
Fixpoint mm_at (s : nat) (P : list mm_instr) (i : nat) : option mm_instr
  := match P with
     | nil => None
     | ι :: P => match dec_paths s i with
                 | inl _ => Some ι
                 | inr _ => mm_at (S s) P i
                 end
     end.

Example mm_at_example : mm_at 1 (mm_inc 0 :: mm_dec 0 1 :: nil) 2 = Some (mm_dec 0 1)
  := idpath.

Lemma mm_at_head (s : nat) (ι : mm_instr) (P : list mm_instr)
  : mm_at s (ι :: P) s = Some ι.
Proof.
  cbn. destruct (dec_paths s s) as [_ | n]; [reflexivity | elim (n idpath)].
Qed.

Lemma mm_at_tail (s i : nat) (ι : mm_instr) (P : list mm_instr) (n : s <> i)
  : mm_at s (ι :: P) i = mm_at (S s) P i.
Proof.
  cbn. destruct (dec_paths s i) as [e | _]; [elim (n e) | reflexivity].
Qed.

(** No label lies below the first. *)
Lemma mm_at_below (s i : nat) (P : list mm_instr) (h : i < s) : mm_at s P i = None.
Proof.
  revert s h; induction P as [| ι P IH]; intros s h; [reflexivity |].
  rewrite mm_at_tail; [exact (IH (S s) _) |].
  intro e. destruct e. exact (lt_irrefl _ h).
Qed.

(** Every label lies below [s + |P|]. *)
Lemma mm_at_lt (s i : nat) (P : list mm_instr) (ι : mm_instr) (h : mm_at s P i = Some ι)
  : i < s + length P.
Proof.
  revert s h; induction P as [| ι' P IH]; intros s h; [destruct (mm_some_none h^) |].
  cbn in h. destruct (dec_paths s i) as [e | _].
  - destruct e. cbn. rewrite nat_add_succ_r. exact _.
  - cbn. rewrite nat_add_succ_r. exact (IH (S s) h).
Qed.

Lemma mm_at_app (s i : nat) (P T : list mm_instr)
  : mm_at s (P ++ T) i
    = match mm_at s P i with
      | Some ι => Some ι
      | None => mm_at (s + length P) T i
      end.
Proof.
  revert s; induction P as [| ι P IH]; intro s.
  - cbn. rewrite nat_add_zero_r. reflexivity.
  - cbn. destruct (dec_paths s i) as [_ | _]; [reflexivity |].
    rewrite nat_add_succ_r. exact (IH (S s)).
Qed.

(** The lookup either finds an instruction or does not, with its
    path. *)
Definition mm_at_cases (s : nat) (P : list mm_instr) (i : nat)
  : (mm_at s P i = None) + {ι : mm_instr & mm_at s P i = Some ι}.
Proof.
  destruct (mm_at s P i) as [ι |]; [exact (inr (ι; idpath)) | exact (inl idpath)].
Defined. (* data: the instruction found *)

(** [i] lies outside the code of [(s, P)]. *)
Definition mm_out (s : nat) (P : list mm_instr) (i : nat) : Type
  := mm_at s P i = None.

Example mm_out_example : mm_out 1 (mm_inc 0 :: nil) 0 := idpath.

(** The paper's definition of lying outside. *)
Lemma mm_out_iff (s : nat) (P : list mm_instr) (i : nat)
  : mm_out s P i <-> (i < s) + (s + length P <= i).
Proof.
  unfold mm_out. split.
  - intro h. revert s h; induction P as [| ι P IH]; intros s h.
    + destruct (dec (i < s)) as [l | l]; [exact (inl l) |].
      right. rewrite nat_add_zero_r. exact (fst geq_iff_not_lt l).
    + cbn in h. destruct (dec_paths s i) as [e | n]; [destruct (mm_some_none h) |].
      destruct (IH (S s) h) as [l | l].
      * left. destruct (equiv_leq_lt_or_eq (leq_pred' l)) as [l' | e]; [exact l' |].
        elim (n e^).
      * right. cbn. rewrite nat_add_succ_r. exact l.
  - intros [l | l]; [exact (mm_at_below s i P l) |].
    generalize (mm_at_lt s i P). destruct (mm_at s P i) as [ι |]; [| reflexivity].
    intro f. elim (lt_irrefl _ (lt_leq_lt_trans l (f ι idpath))).
Qed.

(** * 2. One step *)

(** A label and the registers. *)
Definition mm_state : Type := nat * (nat -> nat).

(** Running [ι] at label [i] on the registers [v]. *)
Definition mm_exec (ι : mm_instr) (i : nat) (v : nat -> nat) : mm_state
  := match ι with
     | mm_inc α => (S i, update v α (S (v α)))
     | mm_dec α p => match v α with
                     | 0 => (p, v)
                     | S x => (S i, update v α x)
                     end
     end.

Example mm_exec_example : snd (mm_exec (mm_inc 1) 4 (fun _ => 0)) 1 = 1 := idpath.

(** [(s, P)] moves from [x] to [y]: it runs the instruction with
    the label of [x]. *)
Definition mm_step (s : nat) (P : list mm_instr) (x y : mm_state) : Type
  := match mm_at s P (fst x) with
     | Some ι => mm_exec ι (fst x) (snd x) = y
     | None => Empty
     end.

(** [[DEC 0 1]] from label [1] jumps to [1] when register [0] is [0]. *)
Example mm_step_example
  : mm_step 1 (mm_dec 0 1 :: nil) (1, fun _ => 0) (1, fun _ => 0) := idpath.

(** No step leaves a label outside the code. *)
Lemma mm_step_out (s : nat) (P : list mm_instr) (x y : mm_state)
  (h : mm_out s P (fst x)) : ~ mm_step s P x y.
Proof.
  unfold mm_step. rewrite h. exact idmap.
Qed.

(** * 3. Halting *)

(** [(s, P)] halts from [x]: it reaches a label outside its code. *)
Definition mm_halts (s : nat) (P : list mm_instr) (x : mm_state) : Type
  := hexists (fun y => prod (merely (gpaths (mm_step s P) x y)) (mm_out s P (fst y))).

(** A machine halts from a label outside its code. *)
Definition mm_halts_out (s : nat) (P : list mm_instr) (x : mm_state)
  (h : mm_out s P (fst x)) : mm_halts s P x
  := tr (x; (tr (gnil x), h)).

(** A step before halting. *)
Definition mm_halts_step (s : nat) (P : list mm_instr) (x y : mm_state)
  (e : mm_step s P x y) : mm_halts s P y -> mm_halts s P x.
Proof.
  apply Trunc_functor. intros [z [p h]].
  exact (z; (Trunc_functor _ (gcons e) p, h)).
Defined. (* data: a proof built with Trunc_functor *)

(** Running the instruction at the label of [x] before halting. *)
Definition mm_halts_at (s : nat) (P : list mm_instr) (i : nat) (v : nat -> nat)
  (ι : mm_instr) (h : mm_at s P i = Some ι)
  : mm_halts s P (mm_exec ι i v) -> mm_halts s P (i, v).
Proof.
  apply mm_halts_step. unfold mm_step; cbn [fst snd]. rewrite h. reflexivity.
Defined. (* data: a proof built from mm_halts_step *)

(** [[DEC 0 0]] halts from [(1, 2)], through [(2, 1)]. *)
Example mm_halts_example : mm_halts 1 (mm_dec 0 0 :: nil) (1, fun _ => 2)
  := mm_halts_step 1 (mm_dec 0 0 :: nil) (1, fun _ => 2) (2, update (fun _ => 2) 0 1) idpath
       (mm_halts_out 1 (mm_dec 0 0 :: nil) (2, _) idpath).

(** * 4. Self loops, registers and recognisable relations *)

(** No instruction [i : DEC α i]. *)
Definition mm_no_self_loops (s : nat) (P : list mm_instr) : Type
  := forall i α, mm_at s P i <> Some (mm_dec α i).

Example mm_no_self_loops_example : mm_no_self_loops 1 (mm_dec 0 0 :: nil).
Proof.
  intros i α h. destruct i as [| [| i]]; cbn in h.
  - destruct (mm_some_none h^).
  - exact (neq_nat_zero_succ _ (ap (fun x => match x with
                                              | Some (mm_dec _ p) => p
                                              | _ => 1
                                              end) h)).
  - destruct (mm_some_none h^).
Qed.

(** Every instruction of [(s, P)] names a register below [n]. *)
Definition mm_regs (n s : nat) (P : list mm_instr) : Type
  := forall i ι, mm_at s P i = Some ι -> mm_reg ι < n.

Example mm_regs_example : mm_regs 1 1 (mm_dec 0 0 :: nil).
Proof.
  intros i ι h. destruct i as [| [| i]]; cbn in h.
  - destruct (mm_some_none h^).
  - destruct (isinj_some h). exact _.
  - destruct (mm_some_none h^).
Qed.

(** [ν] on the first [n] registers and [0] on the rest. *)
Fixpoint vpad (n : nat) (ν : nat -> nat) : nat -> nat
  := match n with
     | 0 => fun _ => 0
     | S n => vcons (ν 0) (vpad n (fun i => ν (S i)))
     end.

Example vpad_example : (vpad 2 (fun i => S i) 1, vpad 2 (fun i => S i) 2) = (2, 0)
  := idpath.

(** [R] is MM-recognisable on its first [n] arguments. *)
Definition mm_recognisable (n : nat) (R : (nat -> nat) -> Type) : Type
  := {P : list mm_instr & forall ν, R ν <-> mm_halts 1 P (1, vpad n ν)}.

(** The empty machine recognises the full relation. *)
Example mm_recognisable_example : mm_recognisable 0 (fun _ => Unit)
  := (nil; fun ν => (fun _ => mm_halts_out 1 nil (1, vpad 0 ν) idpath, fun _ => tt)).
