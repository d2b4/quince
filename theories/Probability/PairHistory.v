(** The histories of many pairs at once. Each pair [z] of a finite
    type [Z] is drawn [t z] times, so a history of all of them is a
    function [w : forall z, hist (t z)], with mass the product of the
    pairs' masses; the masses sum to one by the distributive law of
    Combinatorics/FiniteProduct. A model [m : Z -> Bool] chooses each
    pair's success probability, [p₁] where [m z] and [p₀] elsewhere,
    and so a finite probability space of histories. An estimator [f]
    reads the whole history and estimates a value for every pair; the
    event [all_hit] is that it is within [ε] of the target at every
    pair, and its indicator is the product of the pairs' indicators.
    Products of real numbers are monotone on non-negative factors, the
    exponential of a sum is the product of the exponentials, and
    [Π (1 - x) ≤ exp (-Σ x)].

    Original; nothing copied. The sample space of lemma 17 of Azar,
    Munos and Kappen (2013), "Minimax PAC bounds on the sample
    complexity of reinforcement learning with a generative model",
    authors' manuscript hal-00831875v1, pp. 23-24, for draws counted in
    advance, with the models choosing per pair.

    Contents:
    1. Products of real numbers
    2. The histories of all pairs
    3. Models and the event that every pair is hit
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring OrderedSquares CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Combinatorics Require Import FiniteTypes FiniteClosure ListSum FiniteSum FiniteSumTypes
  FiniteSumRing FiniteProduct.
From Quince.Probability Require Import FiniteSpace BernoulliHistory.
Local Open Scope hierarchy_scope.

(** * 1. Products of real numbers *)

Lemma prod_fin_nonneg_R `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (f : Fin n -> R) (h : forall k, 0 ≤ f k)
  : 0 ≤ @sum_fin R mult one n f.
Proof.
  induction n as [| n IH].
  - change (0 ≤ (1 : R)). linarith.
  - exact (Rmult_le_pos _ _ (IH _ (fun k => h (inl k))) (h (inr tt))).
Qed.

Lemma prod_fin_le_R `{lem : ExcludedMiddle} `{ua : Univalence}
    (n : nat) (f g : Fin n -> R) (h0 : forall k, 0 ≤ f k)
  (h : forall k, f k ≤ g k) : @sum_fin R mult one n f ≤ @sum_fin R mult one n g.
Proof.
  induction n as [| n IH].
  - change ((1 : R) ≤ 1). linarith.
  - exact (mult_le_both _ _ _ _ (prod_fin_nonneg_R _ _ (fun k => h0 (inl k))) (h0 (inr tt))
             (IH _ _ (fun k => h0 (inl k)) (fun k => h (inl k))) (h (inr tt))).
Qed.

Lemma fprod_nonneg_R `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} (f : X -> R) (h : forall x, 0 ≤ f x)
  : 0 ≤ fprod f.
Proof.
  pose proof (merely_equiv_fin X) as e. strip_truncations.
  unfold fprod. rewrite (fsum_enum _ e f). exact (prod_fin_nonneg_R _ _ (fun k => h _)).
Qed.

Lemma fprod_le_R `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} (f g : X -> R) (h0 : forall x, 0 ≤ f x)
  (h : forall x, f x ≤ g x) : fprod f ≤ fprod g.
Proof.
  pose proof (merely_equiv_fin X) as e. strip_truncations.
  unfold fprod. rewrite (fsum_enum _ e f), (fsum_enum _ e g).
  exact (prod_fin_le_R _ _ _ (fun k => h0 _) (fun k => h _)).
Qed.

(** The exponential of a sum is the product of the exponentials. *)
Lemma exp_fsum `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} (x : X -> R) : exp (fsum x) = fprod (fun z => exp (x z)).
Proof.
  exact (@fsum_hom R plus zero _ R mult one iscommutativemonoid_mult_iscommutativering
           exp exp_0 exp_plus X _ x).
Qed.

Lemma fprod_one_minus_le `{lem : ExcludedMiddle} `{ua : Univalence}
    {X : Type} `{Finite X} (x : X -> R) (h1 : forall z, x z ≤ 1)
  : fprod (fun z => 1 - x z) ≤ exp (- fsum x).
Proof.
  rewrite <- fsum_neg, exp_fsum. apply fprod_le_R.
  - intro z. pose proof (h1 z). linarith.
  - intro z. pose proof (exp_ineq1_le (- x z)). linarith.
Qed.

(** * 2. The histories of all pairs *)

Section PairHistory.

  Context `{Funext} {Z : Type} `{Finite Z} (t : Z -> nat).

  (** A history of every pair. *)
  Definition pair_hist : Type := forall z, hist (t z).

  #[export] Instance finite_pair_hist : Finite pair_hist
    := finite_forall (fun z => hist (t z)).

  (** Its mass when pair [z] succeeds with probability [q z]. *)
  Definition pair_mass `{ua : Univalence} (q : Z -> R) (w : pair_hist) : R
    := fprod (fun z => hist_mass (q z) (t z) (w z)).

  Lemma pair_mass_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (q : Z -> R) (hq0 : forall z, 0 ≤ q z) (hq1 : forall z, q z ≤ 1)
    (w : pair_hist) : 0 ≤ pair_mass q w.
  Proof. apply fprod_nonneg_R. intro z. exact (hist_mass_nonneg _ (hq0 z) (hq1 z) _ _). Qed.

  Lemma pair_mass_sum `{ua : Univalence} (q : Z -> R) : fsum (pair_mass q) = 1.
  Proof.
    refine (fsum_fprod (fun z => hist (t z)) (fun z => hist_mass (q z) (t z)) @ _).
    refine (_ @ fprod_one (A := R) (X := Z)). apply fprod_ext. intro z. exact (hist_mass_sum (q z) (t z)).
  Qed.

  (** * 3. Models and the event that every pair is hit *)

  Context (p0 p1 : R) (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp10 : 0 ≤ p1) (hp11 : p1 ≤ 1).

  (** The law of a model: pair [z] succeeds with [p₁] when [m z], else [p₀]. *)
  Definition model_law (m : Z -> Bool) (z : Z) : R := if m z then p1 else p0.

  Lemma model_law_nonneg (m : Z -> Bool) (z : Z) : 0 ≤ model_law m z.
  Proof. unfold model_law. destruct (m z); assumption. Qed.

  Lemma model_law_le (m : Z -> Bool) (z : Z) : model_law m z ≤ 1.
  Proof. unfold model_law. destruct (m z); assumption. Qed.

  (** The histories of all pairs under a model. *)
  Definition pair_space `{lem : ExcludedMiddle} `{ua : Univalence} (m : Z -> Bool) : FinProbSpace
    := Build_FinProbSpace pair_hist _ (pair_mass (model_law m))
         {| fin_mass_nonneg := pair_mass_nonneg _ (model_law_nonneg m) (model_law_le m) ;
            fin_mass_sum := pair_mass_sum _ |}.

  (** The histories on which the estimate [f] is within [ε] of [c z] at
      every pair [z]. *)
  Definition all_hit `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : pair_hist -> Z -> R) (c : Z -> R) (ε : R) (w : pair_hist) : Bool
    := @fsum Bool andb true iscommutativemonoid_andb Z _
         (fun z => if Rle_lt_dec (Rabs (c z - f w z)) ε then true else false).

  Lemma all_hit_indicator `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : pair_hist -> Z -> R) (c : Z -> R) (ε : R) (w : pair_hist)
    : (if all_hit f c ε w then 1 else 0)
      = fprod (fun z => if Rle_lt_dec (Rabs (c z - f w z)) ε then 1 else 0).
  Proof.
    refine (@fsum_hom Bool andb true iscommutativemonoid_andb R mult one
              iscommutativemonoid_mult_iscommutativering (fun b : Bool => if b then (1 : R) else 0)
              idpath _ Z _ _ @ _).
    - intros [|] [|]; change (@plus R mult) with (@mult R R_mult); cbn; cring_paths.
    - apply fprod_ext; intro z. destruct (Rle_lt_dec (Rabs (c z - f w z)) ε); reflexivity.
  Qed.

End PairHistory.

(** * 4. Examples *)


Example pair_mass_value `{ua : Univalence}
    `{Funext} {Z : Type} `{Finite Z} (t : Z -> nat) (q : Z -> R)
  (w : pair_hist t) : pair_mass t q w = fprod (fun z => hist_mass (q z) (t z) (w z)) := idpath.

Example model_law_all_high (p0 p1 : R) {Z : Type} (z : Z)
  : model_law p0 p1 (fun _ => true) z = p1 := idpath.

Example all_hit_two_pairs `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : Fin 2 -> nat) (f : pair_hist t -> Fin 2 -> R) (c : Fin 2 -> R)
  (ε : R) (w : pair_hist t)
  : all_hit t f c ε w
    = andb (andb true (if Rle_lt_dec (Rabs (c (inl (inr tt)) - f w (inl (inr tt)))) ε
                       then true else false))
        (if Rle_lt_dec (Rabs (c (inr tt) - f w (inr tt))) ε then true else false) := idpath.

Example pair_space_outcome `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {Z : Type} `{Finite Z} (t : Z -> nat) (p0 p1 : R)
  (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp10 : 0 ≤ p1) (hp11 : p1 ≤ 1) (m : Z -> Bool)
  : fp_outcome (pair_space t p0 p1 hp00 hp01 hp10 hp11 m) = pair_hist t := idpath.
