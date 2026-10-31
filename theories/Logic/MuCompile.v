(** Compiling µ-recursive algorithms to Minsky machines: what it means
    for a program [P] placed at label [i] to compute an algorithm
    [f : mualg k] (Definition 10.3, [mu_compiled]), and programs that
    compute the constants, zero, successor and projections. The
    arguments [v] of [f] sit in the registers [p, ..., p + k - 1]
    ([fin_to_nat q + p] holds [v q]), every register from [m] on holds
    [0] and is free to use, and the result goes to the register [r]
    (the paper's [o], which is a notation here). Soundness: when [f]
    returns [x] on [v], [P] runs to its end with [r] set to [x] and
    every other register as it was. Completeness: when [P] halts, [f]
    returns some value on [v]; since [mm_halts] is truncated, so is
    that value ([hexists]). Every base program first clears [r]; a
    projection then copies its argument into [r] through the spare
    registers [m] and [m + 1] ([mm_read]), and the successor adds one
    more.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 10.2, Definition 10.3, p. 35:26, with the
    constraints on [i], [p], [o] and [m] of Theorem 10.4 there; the
    paper defers the compiler to Forster and Larchey-Wendling, CPP
    2019, as it cites them, which was not read, so the base programs
    and their proofs are written here.

    Contents:
    1. Properly compiling an algorithm (Definition 10.3)
    2. Reading a register
    3. Constants, zero, successor and projections

    Layer: Logic.
    Dependencies: Hierarchy List, ListLength, Update, FinSets, FinNat;
    Combinatorics GraphPaths; Logic Minsky, MinskyGadgets, MuRecursive;
    HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength Update FinSets FinNat.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.Logic Require Import Minsky MinskyGadgets MuRecursive.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Properly compiling an algorithm (Definition 10.3) *)

(** [P] at label [i] properly compiles [f], with arguments from
    register [p], result in [r] and spare registers from [m]. *)
Definition mu_compiled {k : nat} (f : mualg k) (i p r m : nat) (P : list mm_instr) : Type
  := forall (v : Fin k -> nat) (ρ : nat -> nat),
     (forall u, m <= u -> ρ u = 0) -> (forall q, ρ (fin_to_nat q + p) = v q) ->
     (forall x, mu_rel f v x -> gpaths (mm_step i P) (i, ρ) (length P + i, update ρ r x))
     * (mm_halts i P (i, ρ) -> hexists (fun x => mu_rel f v x)).

(** * 2. Reading a register *)

(** At [i], set [r] to the value of [a], through the spare [t] and the
    zero register [z]. *)
Definition mm_read (i a r t z : nat) : list mm_instr
  := mm_clear i r z ++ mm_copy (2 + i) a r t z.

Example mm_read_example : mm_at 0 (mm_read 0 0 1 2 3) 2 = Some (mm_dec 0 6) := idpath.

Lemma mm_read_run `{Funext} (i a r t z : nat) (nar : a <> r) (nat_ : a <> t) (nrt : r <> t)
  (nza : z <> a) (nzr : z <> r) (nzt : z <> t) (v : nat -> nat) (ht : v t = 0) (hz : v z = 0)
  : gpaths (mm_step i (mm_read i a r t z)) (i, v) (length (mm_read i a r t z) + i, update v r (v a)).
Proof.
  set (w := update v r 0).
  assert (wr : w r = 0) by exact (update_same _ _ _ _).
  assert (wa : w a = v a) by exact (update_other _ _ r a _ (fun e => nar e^)).
  assert (wt : w t = 0) by (unfold w; rewrite (update_other _ _ r t _ nrt); exact ht).
  assert (wz : w z = 0) by (unfold w; rewrite (update_other _ _ r z _ (fun e => nzr e^)); exact hz).
  refine (transport (fun u => gpaths _ (i, v) (_, u)) _
    (mm_app_run (mm_clear_run i r z nzr v hz)
      (mm_copy_run (2 + i) a r t z nar nat_ nrt nza nzr nzt w wt wz))).
  rewrite wr, wa. exact (update_update _ v r 0 _).
Qed.

(** * 3. Constants, zero, successor and projections *)

Lemma mu_lt_ne {a b : nat} (h : a < b) : a <> b.
Proof.
  intro e. destruct e. exact (lt_irrefl _ h).
Qed.

(** The argument registers lie below [m] and apart from [r]. *)
Lemma mu_arg_apart {k p r m : nat} (hn : ~ ((p <= r) * (r < k + p))) (hm : k + p <= m)
  (q : Fin k)
  : (fin_to_nat q + p <> r) * (fin_to_nat q + p < m).
Proof.
  assert (hq : fin_to_nat q + p < k + p)
    by exact (nat_add_r_strictly_monotone p (is_bounded_fin_to_nat q)).
  split.
  - intro e. destruct e. exact (hn (leq_add_l _ _, hq)).
  - exact (lt_lt_leq_trans hq hm).
Qed.

(** A constant: clear [r], then add [n]. *)
Theorem mu_compiled_cst `{Funext} (n i p r m : nat) (hr : r < m)
  : mu_compiled (mu_cst n) i p r m (mm_clear i r m ++ mm_incs r n).
Proof.
  intros v ρ hm _. split.
  - intros x e. destruct e.
    refine (transport (fun u => gpaths _ (i, ρ) (_, u)) _
      (mm_app_run (mm_clear_run i r m (fun e => mu_lt_ne hr e^) ρ (hm m (leq_refl m)))
        (mm_incs_run _ r n _))).
    rewrite (update_same _ ρ r), (update_update _ ρ r), nat_add_zero_r. reflexivity.
  - intros _. exact (tr (n; idpath)).
Qed.

(** Zero: clear [r]. *)
Theorem mu_compiled_zero `{Funext} (i p r m : nat) (hr : r < m)
  : mu_compiled mu_zero i p r m (mm_clear i r m).
Proof.
  intros v ρ hm _. split.
  - intros x e. destruct e. exact (mm_clear_run i r m (fun e => mu_lt_ne hr e^) ρ (hm m (leq_refl m))).
  - intros _. exact (tr (0; idpath)).
Qed.

(** A projection: copy its argument into [r]. *)
Theorem mu_compiled_prj `{Funext} {k : nat} (q : Fin k) (i p r m : nat) (hr : r < m)
  (hn : ~ ((p <= r) * (r < k + p))) (hm : k + p <= m)
  : mu_compiled (mu_prj q) i p r m (mm_read i (fin_to_nat q + p) r m (S m)).
Proof.
  intros v ρ hz hv. destruct (mu_arg_apart hn hm q) as [nar ham]. split.
  - intros x e. destruct e. rewrite <- (hv q).
    exact (mm_read_run i _ r m (S m) nar (mu_lt_ne ham) (mu_lt_ne hr)
      (fun e => mu_lt_ne (leq_succ_r ham) e^) (fun e => mu_lt_ne (leq_succ_r hr) e^)
      (fun e => mu_lt_ne (leq_refl (S m)) e^) ρ (hz m (leq_refl m)) (hz (S m) (leq_succ_r (leq_refl m)))).
  - intros _. exact (tr (v q; idpath)).
Qed.

(** The successor: copy the argument into [r], then add one. *)
Theorem mu_compiled_succ `{Funext} (i p r m : nat) (hr : r < m)
  (hn : ~ ((p <= r) * (r < 1 + p))) (hm : 1 + p <= m)
  : mu_compiled mu_succ i p r m (mm_read i p r m (S m) ++ mm_incs r 1).
Proof.
  intros v ρ hz hv. destruct (mu_arg_apart hn hm mu_last) as [nar ham]. split.
  - intros x e. destruct e. rewrite <- (hv mu_last).
    refine (transport (fun u => gpaths _ (i, ρ) (_, u)) _
      (mm_app_run (mm_read_run i p r m (S m) nar (mu_lt_ne ham) (mu_lt_ne hr)
        (fun e => mu_lt_ne (leq_succ_r ham) e^) (fun e => mu_lt_ne (leq_succ_r hr) e^)
        (fun e => mu_lt_ne (leq_refl (S m)) e^) ρ (hz m (leq_refl m)) (hz (S m) (leq_succ_r (leq_refl m))))
        (mm_incs_run _ r 1 _))).
    rewrite (update_same _ ρ r), (update_update _ ρ r). reflexivity.
  - intros _. exact (tr (S (v mu_last); idpath)).
Qed.

(** Clearing register [0] at label [1], with spare registers from
    [1], properly compiles zero. *)
Example mu_compiled_example `{Funext} : mu_compiled mu_zero 1 0 0 1 (mm_clear 1 0 1)
  := mu_compiled_zero 1 0 0 1 (leq_refl 1).
