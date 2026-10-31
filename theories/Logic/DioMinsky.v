(** The DPRM theorem for Minsky machines: the Gödel encoding
    [q_0^{ν 0} ⋯ q_{n-1}^{ν (n-1)}] is a Diophantine function of the
    valuation for any primes [q] (Proposition 8.1, [dfun_mf_regs]), by
    [dfun_pow] and [dfun_mul] with the primes as constants; so FRACTRAN
    halting from [p_1 · q_1^{ν 0} ⋯ q_n^{ν (n-1)}] is a [Drel] (Lemma
    8.2, [drel_mf_halts]); and every MM-recognisable relation is a
    [Drel] ([drel_mm_recognisable]) and, on [Fin n], [IsDiophantine]
    (Theorem 8.3, [dprm]). A machine names finitely many registers
    ([mm_bound], [mm_regs_bound]), so Theorem 6.3 ([mm_fractran])
    applies to it with [n + mm_bound P] registers; the registers from
    [n] on hold [0] ([vpad]) and add the factor [1] ([mf_regs_vpad]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 8, Proposition 8.1, Lemma 8.2 and Theorem
    8.3, pp. 35:20-35:21. The paper's proof of Theorem 8.3 projects a
    single equation onto [n] parameters by hand; here that step is
    [drel_isdiophantine] ([Logic/DioFinite]).

    Contents:
    1. The Gödel encoding (Proposition 8.1)
    2. Halting from an encoding (Lemma 8.2)
    3. Registers a machine names
    4. The DPRM theorem (Theorem 8.3)

    Layer: Logic.
    Dependencies: Hierarchy List, Fin; Combinatorics NatPrime;
    Logic DioLogic, DioFun, DioPow, Diophantine, DioFinite, Fractran,
    DioFractran, Minsky, MinskyFractran, MinskyFractranHalt; HoTT Basics,
    Types, Types.Option, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Types.Option Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Fin.
From Quince.Combinatorics Require Import NatPrime.
From Quince.Logic Require Import DioLogic DioFun DioPow Diophantine DioFinite Fractran
  DioFractran Minsky MinskyFractran MinskyFractranHalt.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The Gödel encoding (Proposition 8.1) *)

(** Proposition 8.1: [ν ↦ q_0^{ν 0} ⋯ q_{n-1}^{ν (n-1)}] is
    Diophantine, by induction on [n]; the primes are constants. *)
Theorem dfun_mf_regs (q : nat -> Prime) (n : nat) : Dfun (fun ν => mf_regs q n ν).
Proof.
  induction n as [| n IH].
  - exact (dfun_cst 1).
  - exact (dfun_mul IH (dfun_pow (dfun_cst (q n)) (dfun_var n))).
Defined. (* data: the formula *)

(** * 2. Halting from an encoding (Lemma 8.2) *)

(** Lemma 8.2: halting of [Q] from [p_1 · q_1^{ν 0} ⋯ q_n^{ν (n-1)}]
    is a [Drel]. *)
Theorem drel_mf_halts `{Funext} (Q : list (nat * nat)) (n : nat)
  : Drel (fun ν => fr_halts Q (mf_p 1 * mf_regs (fun j => mf_q (S j)) n ν)).
Proof.
  exact (drel_fr_halts Q (dfun_mul (dfun_cst (mf_p 1)) (dfun_mf_regs _ n))).
Defined. (* data: the formula *)

(** * 3. Registers a machine names *)

(** A bound on the registers [P] names: one more than each, added up. *)
Fixpoint mm_bound (P : list mm_instr) : nat
  := match P with
     | nil => 0
     | ι :: P => S (mm_reg ι) + mm_bound P
     end.

Example mm_bound_example : mm_bound (mm_inc 2 :: mm_dec 0 1 :: nil) = 4 := idpath.

(** Every register [P] names is below [mm_bound P]. *)
Lemma mm_regs_bound (s : nat) (P : list mm_instr) : mm_regs (mm_bound P) s P.
Proof.
  revert s; induction P as [| ι P IH]; intros s i κ e.
  - destruct (mm_some_none e^).
  - destruct (dec_paths s i) as [d | d].
    + destruct d. rewrite mm_at_head in e. destruct (isinj_some e). exact (leq_add_r _ _).
    + exact (leq_trans (IH (S s) i κ ((mm_at_tail s i ι P d)^ @ e)) (leq_add_l _ _)).
Qed.

(** More registers than a machine names are still enough. *)
Lemma mm_regs_leq {n N s : nat} {P : list mm_instr} (l : n <= N) (h : mm_regs n s P)
  : mm_regs N s P.
Proof.
  intros i ι e. exact (leq_trans (h i ι e) l).
Qed.

(** [vpad n ν] agrees with [ν] below [n]. *)
Lemma vpad_lt (n : nat) (ν : nat -> nat) (i : nat) (l : i < n) : vpad n ν i = ν i.
Proof.
  revert ν i l; induction n as [| n IH]; intros ν i l.
  - destruct (not_lt_zero_r _ l).
  - destruct i as [| i]; [reflexivity |].
    exact (IH (fun i => ν (S i)) i (leq_pred' l)).
Qed.

(** [vpad n ν] is [0] from [n] on. *)
Lemma vpad_geq (n : nat) (ν : nat -> nat) (i : nat) (l : n <= i) : vpad n ν i = 0.
Proof.
  revert ν i l; induction n as [| n IH]; intros ν i l.
  - reflexivity.
  - destruct i as [| i]; [destruct (not_lt_zero_r _ l) |].
    exact (IH (fun i => ν (S i)) i (leq_pred' l)).
Qed.

(** Registers from [n] on holding [0] add the factor [1]. *)
Lemma mf_regs_vpad (q : nat -> Prime) (n N : nat) (ν : nat -> nat) (l : n <= N)
  : mf_regs q N (vpad n ν) = mf_regs q n ν.
Proof.
  induction l as [| N l IH].
  - exact (mf_regs_ext q n _ _ (vpad_lt n ν)).
  - change (mf_regs q N (vpad n ν) * nat_pow (q N) (vpad n ν N) = mf_regs q n ν).
    rewrite (vpad_geq n ν N l). exact (nat_mul_one_r _ @ IH).
Qed.

(** * 4. The DPRM theorem (Theorem 8.3) *)

(** An MM-recognisable relation is a [Drel]. *)
Theorem drel_mm_recognisable `{Funext} {n : nat} {R : (nat -> nat) -> Type}
  (h : mm_recognisable n R)
  : Drel R.
Proof.
  destruct h as [P hP].
  destruct (mm_fractran (n + mm_bound P) P
              (mm_regs_leq (leq_add_l _ _) (mm_regs_bound 1 P))) as [Q [_ hQ]].
  refine (drel_equiv _ (drel_mf_halts Q n)).
  intro ν. refine (iff_compose (hP ν) (iff_compose (hQ _) _)).
  rewrite (mf_regs_vpad _ n (n + mm_bound P) ν (leq_add_r _ _)). exact (idmap, idmap).
Defined. (* data: the formula *)

(** Theorem 8.3 (DPRM): a relation on [N^n] that some Minsky machine
    recognises is Diophantine. *)
Theorem dprm `{Funext} {n : nat} (R : (Fin n -> nat) -> Type)
  (h : mm_recognisable n (fun ν => R (fun i => ν (fin_to_nat i))))
  : IsDiophantine R.
Proof.
  exact (drel_isdiophantine R (drel_mm_recognisable h)).
Defined. (* data: the equation *)

(** The empty machine recognises the full relation, so it is Diophantine. *)
Example dprm_unit `{Funext} : IsDiophantine (n := 0) (fun _ => Unit)
  := dprm _ mm_recognisable_example.
