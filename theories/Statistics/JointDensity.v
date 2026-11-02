(** The joint law of independent random variables with densities has the
    product density ([joint_density]): if [Z₀, Z₁, …] are independent and
    [Zₖ] has the density [fₖ], then the random vector
    [(Z₀, …, Z_{n-1})] on [Fin n -> R] has, against Lebesgue measure
    [λⁿ], the density [Π_{i<n} fᵢ(yᵢ)] (Statistics/ProductDensity's
    [vec_density]).

    On a box [Π [aᵢ, bᵢ]] both sides are products: the law by
    independence, the box's preimage being the finite selection of the
    events [Zᵢ ∈ [aᵢ, bᵢ]] ([prob_rv_vec_box]), and the integral by
    ProductDensity's [with_density_vec_box]. Boxes form a π-system
    generating the σ-algebra (Measure/VecBoxUnique), and the cubes
    [[-(k+1), k+1]]ⁿ exhaust [R]ⁿ, so the two measures agree on every
    measurable set (Measure/SigmaFiniteUnique's [measure_unique_sf]).

    Original; following Gentle, *Theory of Statistics* (the author's PDF
    ©2000–2025), Theorem 1.12, (1.31), p. 24, which states for two
    variables that independence is equivalent to the joint density
    factoring; this file proves the direction from independence, for
    [n] variables.

    Contents:
    1. Random vectors
    2. Boxes
    3. The joint density
    4. Examples

    Layer: Statistics.
    Dependencies: Statistics ProductDensity; Probability Independence,
    FiniteSelection, RandomVariable, ProbabilityMeasure, Density,
    DensityMeasure, LebesgueExpectation; Measure VecBoxUnique,
    SigmaFiniteUnique, SigmaFinite, LebesgueVec, VecSigma, WithDensity,
    ChangeOfVariables, ExtendedSeries, Measure, MeasurableMap, Borel,
    SigmaAlgebra; Topology CompactInterval, CompactBox; LinearAlgebra
    PermSum; Numbers Linarith; Reals Axioms, Derived, Inequalities;
    Hierarchy Fin, FinNat, Operations, Notations, HPropLattice, Subsets,
    Projective; HoTT Basics, Types, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin FinNat Operations Notations HPropLattice Subsets
  Projective.
From Quince.Reals Require Import Axioms Derived Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Topology Require Import CompactInterval CompactBox.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedSeries Measure
  WithDensity ChangeOfVariables VecSigma LebesgueVec VecBoxUnique SigmaFinite SigmaFiniteUnique.
From Quince.Probability Require Import FiniteSelection ProbabilityMeasure RandomVariable
  Independence Density DensityMeasure LebesgueExpectation.
From Quince.Statistics Require Import ProductDensity.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Random vectors *)

(** The random vector [(Z₀, …, Z_{n-1})]. *)
Definition rv_vec {X : Type} (Z : nat -> X -> R) (n : nat) (x : X) : Fin n -> R
  := fun i => Z (fin_to_nat i) x.

(** A family on [Fin n] read as a sequence, [d] past [n]. *)
Fixpoint fin_extend {T : Type} (d : T) (n : nat) : (Fin n -> T) -> nat -> T
  := match n with
     | O => fun _ _ => d
     | S n => fun a k => match dec_paths k n with
                        | inl _ => a (inr tt)
                        | inr _ => fin_extend d n (fun i => a (inl i)) k
                        end
     end.

Lemma fin_extend_at {T : Type} (d : T) (n : nat) (a : Fin n -> T) (i : Fin n)
  : fin_extend d n a (fin_to_nat i) = a i.
Proof.
  induction n as [| n IH].
  - destruct i.
  - destruct i as [j | []]; cbn [fin_extend fin_to_nat].
    + destruct (dec_paths (fin_to_nat j) n) as [p | _].
      * pose proof (is_bounded_fin_to_nat j) as l. rewrite p in l. destruct (lt_irrefl n l).
      * exact (IH _ j).
    + destruct (dec_paths n n) as [_ | ne]; [reflexivity | destruct (ne idpath)].
Qed.

(** All events of a sequence below [n], and the product of a sequence
    below [n], read over [Fin n]. *)
Lemma sel_inter_all {X : Type} (U : nat -> X -> HProp) (n : nat) (x : X)
  : sel_inter U (fun _ => true) n x <-> forall i : Fin n, U (fin_to_nat i) x.
Proof.
  induction n as [| n IH].
  - split; [intros _ i; destruct i | intros _; exact tt].
  - split.
    + intros [h1 h2] [j | []]; [exact (fst IH h1 j) | exact h2].
    + intros h. exact (snd IH (fun j => h (inl j)), h (inr tt)).
Qed.

Lemma sel_prod_all_fin (p : nat -> R) (n : nat)
  : sel_prod p (fun _ => true) n = prod_fin n (fun i => p (fin_to_nat i)).
Proof. induction n as [| n IH]; [reflexivity |]. cbn [sel_prod]. rewrite IH. reflexivity. Qed.

Section JointDensity.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}
    {X : Type} `{IsSigmaAlgebra X} (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (Z : nat -> X -> R) (hm : forall k, IsMeasurableMap (Z k)) (hi : IndependentRVSeq P Z)
    (dd : nat -> Density) (hd : forall k, IsMeasurableMap (dens (dd k)))
    (hZ : forall k, law P (Z k) = dprob (dd k)).

  Lemma measurable_rv_vec (n : nat) : IsMeasurableMap (rv_vec Z n).
  Proof. exact (measurable_into_vec n _ (fun i => hm (fin_to_nat i))). Qed.

  (** * 2. Boxes *)

  (** By independence, a box has the product of the sides' probabilities. *)
  Lemma prob_rv_vec_box (n : nat) (a b : Fin n -> R)
    : P (preimage (rv_vec Z n) (vec_box a b))
      = prod_fin n (fun i => P (preimage (Z (fin_to_nat i)) (closed_interval (a i) (b i)))).
  Proof.
    pose (A := fun k => closed_interval (fin_extend 0 n a k) (fin_extend 0 n b k)).
    assert (e : preimage (rv_vec Z n) (vec_box a b)
                = sel_inter (fun k => preimage (Z k) (A k)) (fun _ => true) n).
    { apply path_subset.
      - intros x h. apply (snd (sel_inter_all _ n x)). intros i.
        change (A (fin_to_nat i) (Z (fin_to_nat i) x)). unfold A. rewrite !fin_extend_at.
        exact (h i).
      - intros x h i. pose proof (fst (sel_inter_all _ n x) h i) as hi'.
        unfold preimage, A in hi'. rewrite !fin_extend_at in hi'. exact hi'. }
    rewrite e, (hi A (fun k => borel_closed_interval _ _) (fun _ => true) n), sel_prod_all_fin.
    apply prod_fin_ext. intros i. unfold A. rewrite !fin_extend_at. reflexivity.
  Qed.

  (** * 3. The joint density *)

  Theorem joint_density (n : nat) (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
    : pmeasure P (preimage (rv_vec Z n) E)
      = with_density (lebesgue_vec n) (vec_density (fun k => dens (dd k)) n) E.
  Proof.
    pose (f := fun k => dens (dd k)).
    pose proof (measurable_rv_vec n).
    pose proof (ismeasure_pmeasure P).
    pose proof (ismeasure_epushforward (rv_vec Z n) (pmeasure P)) as m1.
    pose proof (measurable_vec_density f hd n).
    pose proof (ismeasure_with_density (lebesgue_vec n) (vec_density f n)) as m2.
    pose (ex := exhaustion_lebesgue_vec n).
    assert (cT : forall k, is_vec_box (exh_set ex k)).
    { intros k. refine (inl (_; (_; (_, idpath)))). intros i.
      pose proof (INR_nonneg (S k)). linarith. }
    assert (agree : forall U, is_vec_box U
                    -> epushforward (rv_vec Z n) (pmeasure P) U
                       = with_density (lebesgue_vec n) (vec_density f n) U).
    { intros U [[a [b [h p]]] | p].
      - destruct p.
        change (of_real (P (preimage (rv_vec Z n) (vec_box a b)))
                = with_density (lebesgue_vec n) (vec_density f n) (vec_box a b)).
        rewrite prob_rv_vec_box, (with_density_vec_box dd hd). apply ap.
        apply prod_fin_ext. intros i. exact (apD10 (hZ (fin_to_nat i)) _).
      - rewrite p. exact (emeasure_bot @ emeasure_bot^). }
    exact (measure_unique_sf (@is_vec_box _ n) (measurable_is_vec_box n)
             (fun U mU => generated_vec_box n U (fst (measurable_vec_iff n U) mU))
             _ _ (exh_set ex) cT (exh_increasing ex) (exh_cover ex)
             (fun k => of_real_ne_infty _) agree E mE).
  Qed.

End JointDensity.

(** * 4. Examples *)

Example rv_vec_at {X : Type} (Z : nat -> X -> R) (n : nat) (x : X) (i : Fin n)
  : rv_vec Z n x i = Z (fin_to_nat i) x := idpath.

Example fin_extend_last (a : Fin 2 -> R) : fin_extend 0 2 a 1%nat = a (inr tt) := idpath.

Example sel_prod_all_fin_two (p : nat -> R)
  : sel_prod p (fun _ => true) 2 = prod_fin 2 (fun i => p (fin_to_nat i))
  := sel_prod_all_fin p 2.
