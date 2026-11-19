(** Higher derivatives and Taylor polynomials. A family [D : nat -> R
    -> R] is a tower of derivatives up to order [n] on [[a, b]] when
    each [D (S k)] is the derivative of [D k] there, for [k ≤ n]; [D 0]
    is the function. The Taylor polynomial of order [n] centred at [t],
    evaluated at [x], is the sum of [D k t (x - t)^k / k!]. At its own
    centre it is [D 0 x]; as a function of its centre it has
    derivative [D (S n) t (x - t)^n / n!], the terms telescoping.

    Original; Spivak, Calculus, the chapter on Taylor polynomials, gave
    the statement list. The factorial is the kernel's, carried into [R]
    by [INR].

    Contents:
    1. The factorial in [R]
    2. Towers of derivatives; the Taylor polynomial
    3. The value at the centre
    4. The derivative in the centre

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import Factorial.
From Quince.Hierarchy Require Import Operations Notations OrderedRing CRingTactic CFieldTactic.
From Quince.Hierarchy Require Ring.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow Sum.
From Quince.Analysis Require Import FunctionLimits Derivatives ChainRule.
Local Open Scope hierarchy_scope.

(** * 1. The factorial in [R] *)

Definition Rfact (k : nat) : R := INR (factorial k).

Example Rfact_3 : Rfact 3%nat = INR 6%nat := idpath.

Lemma Rfact_O `{ua : Univalence} : Rfact O = 1.
Proof. exact (Rplus_0_r 1). Qed.

Lemma Rfact_S `{ua : Univalence} (k : nat) : Rfact (S k) = INR (S k) * Rfact k.
Proof.
  pose proof (Quince.Hierarchy.Ring.issemiring_isring (A := R)) as hs.
  unfold Rfact. rewrite !INR_of_nat. exact (of_nat_mul (S k) (factorial k)).
Qed.

Lemma Rfact_pos `{ua : Univalence} (k : nat) : 0 < Rfact k.
Proof.
  induction k as [| k IH].
  - exact (INR_S_pos O).
  - rewrite Rfact_S. exact (Rmult_lt_0_compat _ _ (INR_S_pos k) IH).
Qed.

(** * 2. Towers of derivatives; the Taylor polynomial *)

Definition derivs_upto `{lem : ExcludedMiddle} `{ua : Univalence}
  (D : nat -> R -> R) (n : nat) (a b : R) : Type
  := forall (k : nat) (t : R), (k <= n)%nat -> a ≤ t -> t ≤ b
     -> derivable_pt_lim (D k) t (D (S k) t).

Definition taylor_term `{lem : ExcludedMiddle} `{ua : Univalence}
  (D : nat -> R -> R) (t x : R) (k : nat) : R
  := D k t * pow (x - t) k / Rfact k.

(** The Taylor polynomial of order [n] centred at [t], at [x]. *)
Definition taylor `{lem : ExcludedMiddle} `{ua : Univalence}
  (D : nat -> R -> R) (n : nat) (t x : R) : R
  := sum_f_R0 (taylor_term D t x) n.

Example taylor_S `{lem : ExcludedMiddle} `{ua : Univalence} (D : nat -> R -> R) (n : nat) (t x : R)
  : taylor D (S n) t x = taylor D n t x + D (S n) t * pow (x - t) (S n) / Rfact (S n)
  := idpath.

(** * 3. The value at the centre *)

Lemma taylor_term_O `{lem : ExcludedMiddle} `{ua : Univalence}
  (D : nat -> R -> R) (t x : R) : taylor_term D t x O = D O t.
Proof.
  unfold taylor_term. rewrite pow_0, Rfact_O.
  cfield_paths.
Qed.

Lemma taylor_centre `{lem : ExcludedMiddle} `{ua : Univalence}
  (D : nat -> R -> R) (n : nat) (x : R) : taylor D n x x = D O x.
Proof.
  induction n as [| n IH].
  - refine (ap (plus 0) (taylor_term_O D x x) @ _). cring_paths.
  - refine (ap011 plus IH _ @ _).
    + unfold taylor_term. rewrite pow_S, (Rplus_opp_r x). exact idpath.
    + cring_paths.
Qed.

(** * 4. The derivative in the centre *)

Lemma derivable_pt_lim_value `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (x l l' : R) (e : l = l')
  : derivable_pt_lim f x l -> derivable_pt_lim f x l'.
Proof. intro h. destruct e. exact h. Qed.

(** The derivative of [t ↦ (x - t)^(S n)]. *)
Lemma derivable_pt_lim_pow_sub `{lem : ExcludedMiddle} `{ua : Univalence} (x t : R) (n : nat)
  : derivable_pt_lim (fun s => pow (x - s) (S n)) t (- (INR (S n) * pow (x - t) n)).
Proof.
  refine (derivable_pt_lim_value _ _ _ _ _
            (derivable_pt_lim_comp (fun s => x - s) (fun y => pow y (S n)) t _ _
               (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_const x t)
                  (derivable_pt_lim_id t))
               (derivable_pt_lim_pow (x - t) n))).
  cring_paths.
Qed.

Theorem derivable_pt_lim_taylor `{lem : ExcludedMiddle} `{ua : Univalence}
  (D : nat -> R -> R) (n : nat) (x t : R)
  (hD : forall k, (k <= n)%nat -> derivable_pt_lim (D k) t (D (S k) t))
  : derivable_pt_lim (fun s => taylor D n s x) t (D (S n) t * pow (x - t) n / Rfact n).
Proof.
  induction n as [| n IH].
  - refine (derivable_pt_lim_ext (D O) _ t _ (fun s => (ap (plus 0) (taylor_term_O D s x)
              @ Rplus_0_l _)^) _).
    refine (derivable_pt_lim_value _ _ _ _ _ (hD O (leq_zero_l O))).
    rewrite pow_0, Rfact_O.
    cfield_paths.
  - pose proof (IH (fun k p => hD k (leq_succ_r p))) as h0.
    pose proof (derivable_pt_lim_mult (D (S n)) (fun s => pow (x - s) (S n) / Rfact (S n))
                  t _ _ (hD (S n) (leq_refl _))
                  (derivable_pt_lim_ext (fun s => / Rfact (S n) * pow (x - s) (S n)) _ t _
                     (fun s => Rmult_comm _ _)
                     (derivable_pt_lim_scal (/ Rfact (S n)) _ t _
                        (derivable_pt_lim_pow_sub x t n)))) as h1.
    refine (derivable_pt_lim_value _ _ _ _ _
              (derivable_pt_lim_ext _ (fun s => taylor D (S n) s x) t _ _
                 (derivable_pt_lim_plus _ _ t _ _ h0 h1))).
    + rewrite Rfact_S. pose proof (Rfact_pos n) as pn.
      cfield_paths; split; [exact (Rlt_neq _ pn) | exact (Rlt_neq _ (INR_S_pos n))].
    + intro s. unfold taylor at 2. rewrite tech5. unfold taylor_term at 2.
      apply ap. cring_paths.
Qed.
