(** Histories of independent Bernoulli draws. A history of [t] draws is
    an element of [hist t], the [t]-fold product of [Bool] built from
    the left, [true] a success. Under a success probability [p] a
    history has mass the product of [p] over its successes and [1 - p]
    over its failures, and these masses sum to [1], so for [0 ≤ p ≤ 1]
    the histories form the finite probability space [hist_space p t].
    The affinity of two success probabilities is
    [√(pq) + √((1 - p)(1 - q))]; the square roots of the products of
    two histories' masses sum to its [t]-th power, since both the masses
    and their square roots multiply over the draws. Example: one draw
    has mass [p] at a success.

    Original; nothing copied. The affinity is the Hellinger affinity
    (Bhattacharyya coefficient) of two Bernoulli laws, used here as in
    Le Cam's two-point method for Azar, Munos and Kappen (2013)'s lower
    bound (theorem 3; Probability/TwoPointBound).

    Contents:
    1. Histories and their masses
    2. The masses sum to one
    3. The affinity of two masses
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sqrt.
From Quince.Combinatorics Require Import FiniteTypes FiniteClosure FiniteSum
  FiniteSumRing FiniteSumTypes.
From Quince.Probability Require Import FiniteSpace.
Local Open Scope hierarchy_scope.

(** * 1. Histories and their masses *)

(** The histories of [t] draws, the last draw on the right. *)
Fixpoint hist (t : nat) : Type :=
  match t with
  | O => Unit
  | S t => hist t * Bool
  end.

Fixpoint finite_hist (t : nat) : Finite (hist t) :=
  match t return Finite (hist t) with
  | O => finite_unit
  | S t => @finite_prod (hist t) Bool (finite_hist t) finite_bool
  end.
#[export] Existing Instance finite_hist.

(** The mass of one draw: [p] at a success, [1 - p] at a failure. *)
Definition draw_mass (p : R) (b : Bool) : R := if b then p else 1 - p.

(** The mass of a history, the product of its draws' masses. *)
Fixpoint hist_mass (p : R) (t : nat) : hist t -> R :=
  match t return hist t -> R with
  | O => fun _ => 1
  | S t => fun w => hist_mass p t (fst w) * draw_mass p (snd w)
  end.

Section Masses.

  Lemma draw_mass_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ draw_mass p b.
  Proof.
    destruct b; cbn; linarith.
  Qed.

  Lemma hist_mass_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : nat) (w : hist t) : 0 ≤ hist_mass p t w.
  Proof.
    induction t as [| t IH]; cbn.
    - linarith.
    - exact (Rmult_le_pos _ _ (IH (fst w)) (draw_mass_nonneg p hp0 hp1 (snd w))).
  Qed.

End Masses.

(** * 2. The masses sum to one *)

(** A sum over [t + 1] draws is the sum over [t] draws of the two ways
    to extend them. *)
Lemma fsum_hist_succ `{ua : Univalence} (t : nat) (g : hist (S t) -> R)
  : fsum g = fsum (fun w : hist t => g (w, true) + g (w, false)).
Proof.
  refine (fsum_prod (X := hist t) (Y := Bool) g @ _).
  apply fsum_ext; intro w. exact (fsum_bool _).
Qed.

Lemma hist_mass_sum `{ua : Univalence} (p : R) (t : nat) : fsum (hist_mass p t) = 1.
Proof.
  induction t as [| t IH].
  - exact (fsum_contr (X := Unit) _).
  - refine (fsum_hist_succ t _ @ _ @ IH).
    apply fsum_ext; intro w. cbn. cring_paths.
Qed.

(** The histories of [t] draws under [p], as a finite probability space. *)
Definition hist_space `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : nat) : FinProbSpace
  := Build_FinProbSpace (hist t) _ (hist_mass p t)
       {| fin_mass_nonneg := hist_mass_nonneg p hp0 hp1 t ;
          fin_mass_sum := hist_mass_sum p t |}.

(** * 3. The affinity of two masses *)

(** The affinity of two success probabilities. *)
Definition affinity `{lem : ExcludedMiddle} `{ua : Univalence}
    (p q : R) : R := sqrt (p * q) + sqrt ((1 - p) * (1 - q)).

Lemma affinity_nonneg `{lem : ExcludedMiddle} `{ua : Univalence} (p q : R) : 0 ≤ affinity p q.
Proof.
  unfold affinity. pose proof (sqrt_pos (p * q)). pose proof (sqrt_pos ((1 - p) * (1 - q))).
  linarith.
Qed.

Section Affinity.

  (** The square roots of the products of two histories' masses sum to
      the [t]-th power of the affinity. *)
  Lemma hist_affinity_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      (p q : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : nat)
    : fsum (fun w : hist t => sqrt (hist_mass p t w * hist_mass q t w)) = pow (affinity p q) t.
  Proof.
    induction t as [| t IH].
    - refine (fsum_contr (X := Unit) _ @ _). cbn.
      refine (_ @ sqrt_1). apply ap. cring_paths.
    - refine (fsum_hist_succ t _ @ _). rewrite pow_S, <- IH.
      refine (_ @ (fsum_mult_l _ _)^).
      apply fsum_ext; intro w. cbn.
      pose proof (hist_mass_nonneg p hp0 hp1 t w) as mp.
      pose proof (hist_mass_nonneg q hq0 hq1 t w) as mq.
      assert (hp' : 0 ≤ 1 - p) by linarith. assert (hq' : 0 ≤ 1 - q) by linarith.
      set (m := hist_mass p t w * hist_mass q t w).
      assert (hm : 0 ≤ m) by exact (Rmult_le_pos _ _ mp mq).
      assert (e1 : sqrt (hist_mass p t w * p * (hist_mass q t w * q))
                   = sqrt m * sqrt (p * q)).
      { refine (ap sqrt _ @ sqrt_mult_nonneg _ _ hm (Rmult_le_pos _ _ hp0 hq0)).
        unfold m; cring_paths. }
      assert (e2 : sqrt (hist_mass p t w * (1 - p) * (hist_mass q t w * (1 - q)))
                   = sqrt m * sqrt ((1 - p) * (1 - q))).
      { refine (ap sqrt _ @ sqrt_mult_nonneg _ _ hm (Rmult_le_pos _ _ hp' hq')).
        unfold m; cring_paths. }
      rewrite e1, e2. unfold affinity. cring_paths.
  Qed.

End Affinity.

(** * 4. Examples *)

Example fcard_hist_two : fcard (hist 2) = 4%nat := idpath.

Example draw_mass_success (p : R) : draw_mass p true = p := idpath.

Example hist_one_draw (p : R) : hist_mass p 1 (tt, true) = 1 * p := idpath.

Example hist_space_outcome `{lem : ExcludedMiddle} `{ua : Univalence}
    (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
  : fp_outcome (hist_space p hp0 hp1 2) = ((Unit * Bool) * Bool)%type := idpath.

Example affinity_self_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : affinity 0 0 = sqrt (0 * 0) + sqrt ((1 - 0) * (1 - 0)) := idpath.
