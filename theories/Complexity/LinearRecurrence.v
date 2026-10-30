(** Homogeneous linear recurrences over a commutative ring. With
    coefficients [c 0, ..., c (d-1)], a sequence [f] solves the
    recurrence when [f (n + d) = Σ_{i<d} c i f (n + i)] for every [n].
    Solutions are closed under linear combinations and finite sums, and
    a solution is fixed by its first [d] values, by strong induction.
    The characteristic polynomial is [x^d - Σ_{i<d} c i x^i]; since
    evaluation is a ring homomorphism, [r] is a root of it exactly when
    [r^d = Σ_{i<d} c i r^i], and so exactly when [n ↦ r^n] is a
    solution. Every combination [Σ_j s j (r j)^n] of powers of roots
    is then a solution.

    Original, following Lehman, Leighton and Meyer, "Mathematics for
    Computer Science" (revised 2018-06-06), section 22.3, Theorem
    22.3.1, page 1004, and section 22.3.2, page 1006 (the
    characteristic equation, and [r^n] a solution for a root [r]),
    read in the rendered pages. The book writes the recurrence as
    [f(n) = a_1 f(n-1) + ... + a_d f(n-d)] over the reals; here
    [c i] is [a_(d-i)], indices start at [n] rather than end at it,
    and the ring is any commutative ring. The book gives the converse
    (a solution [r^n] makes [r] a root) only through its derivation of
    the characteristic equation. Statements only; the proofs are
    written here.

    Contents:
    1. Solutions
    2. The characteristic polynomial
    3. Examples over the integers

    Layer: Complexity.
    Dependencies: Algebra CRingTactic, RingHom, Polynomial, PolyRing,
    PolyEval; Numbers Int; Hierarchy Operations, Notations, Monoid,
    Group, Ring, RangeSum, Power; HoTT Basics, Types, Spaces.Nat.Core,
    Spaces.Int.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring RangeSum Power.
From Quince.Algebra Require Import CRingTactic RingHom Polynomial PolyRing PolyEval.
From Quince.Numbers Require Import Int.

Local Open Scope hierarchy_scope.

Section Linear.

  Context {A : Type} `{IsCommutativeRing A} (d : nat) (c : nat -> A).

  Local Instance linrec_issemiring : IsSemiRing A := issemiring_isring.

  (** * 1. Solutions *)

  Definition IsLinRecSolution (f : nat -> A) : Type
    := forall n, f (n + d)%nat = sum_range (fun i => c i * f (n + i)%nat) d.

  Lemma linrec_ext (f h : nat -> A) (e : forall n, f n = h n) (hf : IsLinRecSolution f)
    : IsLinRecSolution h.
  Proof.
    intro n.
    exact ((e _)^ @ hf n @ fold_range_ext _ _ _ _ d (fun i _ => ap (mult (c i)) (e _))).
  Qed.

  Lemma linrec_zero : IsLinRecSolution (fun _ => 0).
  Proof.
    intro n. cbn beta.
    refine (_ @ (fold_range_ext _ _ _ _ d (fun i _ => (semiring_absorb_r (c i))^))).
    exact (fold_range_unit d)^.
  Qed.

  (** Lehman et al., Theorem 22.3.1. *)
  Theorem linrec_combination (s t : A) (f h : nat -> A)
    (hf : IsLinRecSolution f) (hh : IsLinRecSolution h)
    : IsLinRecSolution (fun n => s * f n + t * h n).
  Proof.
    intro n. cbn beta.
    rewrite (hf n), (hh n), sum_range_mult_l, sum_range_mult_l.
    refine ((fold_range_op _ _ d)^ @ fold_range_ext _ _ _ _ d (fun i _ => _)).
    cring_paths.
  Qed.

  Theorem linrec_sum (m : nat) (F : nat -> nat -> A)
    (hF : forall j, (j < m)%nat -> IsLinRecSolution (F j))
    : IsLinRecSolution (fun n => sum_range (fun j => F j n) m).
  Proof.
    induction m as [| m IH].
    - exact linrec_zero.
    - exact (linrec_ext _ _
               (fun n => ap011 plus (monoid_unit_l (op := mult) _) (monoid_unit_l (op := mult) _))
               (linrec_combination 1 1 _ _ (IH (fun j hj => hF j _)) (hF m _))).
  Qed.

  (** A solution is fixed by its first [d] values. *)
  Theorem linrec_unique (f h : nat -> A) (hf : IsLinRecSolution f) (hh : IsLinRecSolution h)
    (init : forall i, (i < d)%nat -> f i = h i)
    : forall n, f n = h n.
  Proof.
    refine (nat_ind_strong (fun n => _) _). intros n IH.
    destruct (dec (n < d)%nat) as [l | l].
    - exact (init n l).
    - pose proof (nat_add_sub_l_cancel (fst geq_iff_not_lt l)) as e.
      refine (ap f e^ @ hf _ @ _ @ (hh _)^ @ ap h e).
      refine (fold_range_ext _ _ _ _ d (fun i hi => ap (mult (c i)) (IH _ _))).
      exact (transport (fun k => (_ < k)%nat) e (nat_add_l_strictly_monotone _ hi)).
  Qed.

  (** * 2. The characteristic polynomial *)

  Definition linrec_charpoly : poly (R := A)
    := npow var d - sum_range (fun i => const (c i) * npow var i) d.

  Lemma eval_linrec_charpoly (r : A)
    : eval linrec_charpoly r = npow r d - sum_range (fun i => c i * npow r i) d.
  Proof.
    unfold eval, linrec_charpoly.
    refine (ringhom_plus _ _ _ @ _).
    refine (ap011 plus (ringhom_npow _ _ _ @ ap (fun w => npow w d) (peval_var _ _))
              (ringhom_neg _ _ @ ap neg (ringhom_sum_range _ _ _)) @ _).
    refine (ap (fun w => _ - w) (fold_range_ext _ _ _ _ d (fun i _ => _))).
    exact (ringhom_mult _ _ _
             @ ap011 mult (peval_const _ _ _) (ringhom_npow _ _ _ @ ap (fun w => npow w i) (peval_var _ _))).
  Qed.

  (** The characteristic equation, Lehman et al., p. 1006. *)
  Theorem linrec_charpoly_root_iff (r : A)
    : eval linrec_charpoly r = 0 <-> npow r d = sum_range (fun i => c i * npow r i) d.
  Proof.
    split; intro e.
    - exact (group_eq_of_op_inv _ _ ((eval_linrec_charpoly r)^ @ e)).
    - exact (eval_linrec_charpoly r @ ap (fun w => w - _) e @ group_inv_r _).
  Qed.

  Theorem linrec_pow_iff (r : A)
    : IsLinRecSolution (npow r) <-> eval linrec_charpoly r = 0.
  Proof.
    split.
    - intro hs. exact (snd (linrec_charpoly_root_iff r) (hs O)).
    - intros hr n.
      refine (npow_add r n d @ ap (mult _) (fst (linrec_charpoly_root_iff r) hr)
                @ sum_range_mult_l _ _ d @ _).
      refine (fold_range_ext _ _ _ _ d (fun i _ => _)).
      refine (_ @ ap (mult (c i)) (npow_add r n i)^).
      cring_paths.
  Qed.

  Corollary linrec_sum_roots (m : nat) (s r : nat -> A)
    (hr : forall j, (j < m)%nat -> eval linrec_charpoly (r j) = 0)
    : IsLinRecSolution (fun n => sum_range (fun j => s j * npow (r j) n) m).
  Proof.
    refine (linrec_sum m _ (fun j hj => _)).
    refine (linrec_ext _ _ (fun n => _)
              (linrec_combination (s j) 0 _ _ (snd (linrec_pow_iff (r j)) (hr j hj)) linrec_zero)).
    cring_paths.
  Qed.

End Linear.

(** * 3. Examples over the integers *)

(** [f (n + 2) = - 2 f n + 3 f (n + 1)], with characteristic polynomial
    [x^2 - 3 x + 2 = (x - 1) (x - 2)]. *)
Definition lr_coeff (i : nat) : Int := match i with O => - 2 | _ => 3 end.

Example eval_linrec_charpoly_two : eval (linrec_charpoly 2 lr_coeff) 2 = 0 := idpath.

Example eval_linrec_charpoly_three : eval (linrec_charpoly 2 lr_coeff) 3 = 2 := idpath.

Example linrec_pow_two_five
  : npow (2 : Int) (3 + 2) = sum_range (fun i => lr_coeff i * npow 2 (3 + i)%nat) 2
  := idpath.

Example linrec_pow_two : IsLinRecSolution 2 lr_coeff (npow 2)
  := snd (linrec_pow_iff 2 lr_coeff 2) idpath.
