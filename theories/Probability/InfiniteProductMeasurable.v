(** Measurability in a parameter of the product of a sequence of
    probability measures. For a measurable space [T] and probability
    measures [P t k] on [A], one for each [t : T] and [k : nat], with
    [t ↦ P t k B] measurable for each [k] and each measurable [B], the map
    [t ↦ P_t^∞(E)], the value at [E] of Probability/InfiniteProduct's
    [seq_infinite_prod (P t) c], is measurable for every measurable
    [E ⊆ nat -> A] ([measurable_seq_infinite_prod]); the i.i.d. case
    [P_t^∞ = P_t ⊗ P_t ⊗ …] is [measurable_seq_iid_prod], the form
    Doob's theorem on posterior consistency needs. The sets [E] at
    which the map is measurable form a λ-system
    ([islambdasystem_prod_measurable_in]) containing the rectangles,
    whose masses are finite products ([measurable_eprod_upto]), and
    Measure/Dynkin's π-λ theorem extends it to the σ-algebra they
    generate.

    Original.

    Contents:
    1. Products of measurable maps
    2. The λ-system and the theorem
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Subsets Projective DependentChoice
  RangeSum.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap ExtendedReal ExtendedSup
  ExtendedSeries IntegralScaling ExtendedToReal Measure Borel PiLambda Dynkin MeasurableConst
  MeasurableReal MeasurableExtended IntegrableFinite SectionMeasure WithDensity CondExpPosFactor.
From Quince.Probability Require Import SequenceProduct InfiniteProduct InfiniteProductUnique.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_seq_small.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_R.

(** * 1. Products of measurable maps *)

Section Measurability.
  Context {T : Type} `{IsSigmaAlgebra T}
    {A : Type} `{IsSigmaAlgebra A}.

  (** A finite product of measurable maps into [ennreal] is measurable. *)
  Lemma measurable_eprod_upto `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : forall (f : nat -> T -> ennreal),
    (forall i, IsMeasurableMap (f i)) -> IsMeasurableMap (fun t => eprod_upto (fun i => f i t) n).
  Proof.
    induction n as [|n IH]; intros f hf.
    - exact (measurable_const_map _).
    - exact (@measurable_ennreal_mult _ _ _ _ _ (f 0%nat) _ (hf 0%nat)
               (IH (fun i => f i.+1%nat) (fun i => hf i.+1%nat))).
  Qed.

  (** * 2. The λ-system and the theorem *)

  Context `{HasTrChoice 0 nat} `{HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
    (P : T -> nat -> (A -> HProp) -> ennreal) (c : nat -> A).

  Let Q `{lem : ExcludedMiddle} `{ua : Univalence} (t : T) : ((nat -> A) -> HProp) -> ennreal := seq_infinite_prod (P t) c.

  (** The measurable sets [E] at which [t ↦ P_t^∞(E)] is measurable. *)
  Definition prod_measurable_in `{lem : ExcludedMiddle} `{ua : Univalence}
      (E : (nat -> A) -> HProp) : Type
    := is_measurable E * IsMeasurableMap (fun t => Q t E).

  (** They form a λ-system: [P_t^∞] has mass 1, the mass of a complement
      is [1] minus the mass, and a disjoint union's is the supremum of
      its partial sums. *)
  Lemma islambdasystem_prod_measurable_in `{lem : ExcludedMiddle} `{ua : Univalence}
      (hP : forall t k, IsMassOne (P t k)) : IsLambdaSystem prod_measurable_in.
  Proof.
    pose proof (fun t => ismassone_seq_infinite_prod (P t) c (hP t)) as hQ.
    pose proof (issigmaalgebra_seq_small (A:=A)) as hS.
    assert (htop : IsMeasurableMap (fun t => Q t ⊤)).
    { refine (transport IsMeasurableMap (path_forall (fun _ => one) _ (fun t => (snd (hQ t))^))
                (measurable_const_map _)). }
    snapply Build_IsLambdaSystem.
    - intro U. exact _.
    - exact (lambda_top (L:=is_measurable), htop).
    - intros U V [mU hU] hV.
      pose proof (measurable_complement_of U V mU hV) as mV.
      refine (mV, _).
      assert (e : (fun t => Q t V)
                  = (fun t => of_real (to_real (Q t ⊤) + - to_real (Q t U)))).
      { apply path_forall; intro t.
        pose proof (fst (hQ t)).
        pose proof (isfinitemeasure_to_real_measurable (Q t) (mass_one_finite (Q t) (hQ t))).
        refine ((of_real_to_real _ (mass_one_finite (Q t) (hQ t) V mV))^ @ _).
        exact (ap of_real (measure_complement_of (fun W => to_real (Q t W)) U V mU hV)). }
      rewrite e.
      exact (@measurable_of_real _ _ _ _ _ _ _).
    - intros U hU disj.
      refine (measurable_sup U (fun n => fst (hU n)), _).
      assert (e : (fun t => Q t (sup U))
                  = (fun t => sup_seq (fun n => sum_range (fun k => Q t (U k)) n))).
      { apply path_forall; intro t. pose proof (fst (hQ t)).
        exact (sup_seq_of_is_sup _ _ (emeasure_sigma_additive U (fun n => fst (hU n)) disj))^. }
      rewrite e.
      exact (measurable_sup_seq _
               (measurable_sum_range (fun k t => Q t (U k)) (fun k => snd (hU k)))).
  Qed.

  (** The product's value at a measurable set is measurable in the parameter. *)
  Theorem measurable_seq_infinite_prod `{lem : ExcludedMiddle} `{ua : Univalence}
      (hP : forall t k, IsMassOne (P t k))
      (mP : forall k B, is_measurable B -> IsMeasurableMap (fun t => P t k B))
      (E : (nat -> A) -> HProp) (mE : is_measurable E)
    : IsMeasurableMap (fun t => seq_infinite_prod (P t) c E).
  Proof.
    refine (snd (@dynkin _ _ _ is_seq_rect _ prod_measurable_in
                   (islambdasystem_prod_measurable_in hP) _ E (generated_seq_rect E mE))).
    intros V [n [B [mB p]]]. destruct p.
    refine (measurable_seq_small_change _ (measurable_seq_rect B mB n), _).
    refine (transport IsMeasurableMap
              (path_forall _ _ (fun t => (seq_infinite_prod_rect (P t) c (hP t) B mB n)^)) _).
    exact (measurable_eprod_upto n (fun i t => P t i (B i)) (fun i => mP i (B i) (mB i))).
  Qed.
End Measurability.

(** The i.i.d. case, [P_t^∞ = P_t ⊗ P_t ⊗ …]. *)
Corollary measurable_seq_iid_prod `{lem : ExcludedMiddle} `{ua : Univalence}
    {T : Type} `{IsSigmaAlgebra T}
  {A : Type} `{IsSigmaAlgebra A} `{HasTrChoice 0 nat}
  `{HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
  (P : T -> (A -> HProp) -> ennreal) (hP : forall t, IsMassOne (P t))
  (mP : forall B, is_measurable B -> IsMeasurableMap (fun t => P t B)) (c : nat -> A)
  (E : (nat -> A) -> HProp) (mE : is_measurable E)
  : IsMeasurableMap (fun t => seq_infinite_prod (fun _ => P t) c E).
Proof.
  exact (measurable_seq_infinite_prod (fun t _ => P t) c (fun t _ => hP t) (fun _ => mP) E mE).
Qed.

(** * 3. Examples *)

(** The whole space is in the λ-system. *)
Example prod_measurable_in_top `{lem : ExcludedMiddle} `{ua : Univalence}
    {T : Type} `{IsSigmaAlgebra T}
  {A : Type} `{IsSigmaAlgebra A} `{HasTrChoice 0 nat}
  `{HasDependentChoice (nat * (A * (nat -> (nat -> A) -> HProp)))}
  (P : T -> nat -> (A -> HProp) -> ennreal) (hP : forall t k, IsMassOne (P t k)) (c : nat -> A)
  : prod_measurable_in P c ⊤
  := lambda_top (IsLambdaSystem := islambdasystem_prod_measurable_in P c hP).
