(** Mutual independence extends from π-systems to the σ-algebras they
    generate. Let [C k] be π-systems of measurable events, each holding
    [⊤], such that events [U k] chosen from the [C k] are mutually
    independent. Then so are events [U k] chosen from the generated
    σ-algebras ([mutual_generated]). The events are replaced one index
    [m] at a time ([mutual_mixed_step]): with the others fixed and [m]
    selected, the finite measures [V ↦ P (V ∩ R)] and [V ↦ P R · P V],
    where [R] is the intersection of the other selected events, agree
    on [C m] and at [⊤], so on the σ-algebra [C m] generates
    ([measure_unique_choice]).

    As in SampleBlock, Dynkin's theorem at the universe of the generated
    σ-algebras takes [HasTrChoice 0 nat] as a section hypothesis.

    Original, following Durrett, *Probability: Theory and Examples*,
    5th edition (version of January 11, 2019), Theorem 2.1.7 and its
    proof (p. 46): independent π-systems generate independent
    σ-algebras, one index at a time. Here the π-systems form a sequence,
    where Durrett has [n] of them, and each is assumed to hold [⊤],
    which Durrett's proof adds by his Lemma 2.1.5; dropping that
    hypothesis is map row (d3d2b).

    Contents:
    1. Mixed families
    2. Extension one index at a time
    3. The generated σ-algebras

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Lattice BoundedLattice HPropLattice Subsets Update
  Projective.
From Quince.Reals Require Import Axioms.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure PiLambda SigmaGenerated MeasureUnique.
From Quince.Probability Require Import ProbabilityMeasure FiniteSelection Independence.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

(** * 1. Mixed families *)

(** Every [U k] lies in the σ-algebra [C k] generates, and in [C k]
    itself from the index [m] on. *)
Definition MixedFamily {X : Type} (C : nat -> (X -> HProp) -> Type) (m : nat)
  (U : nat -> X -> HProp) : Type
  := (forall k, measurable_generated (C k) (U k)) * (forall k, (m <= k)%nat -> C k (U k)).

(** A family drawn from the [C k] is mixed at [0]. *)
Example mixed_family_zero {X : Type} (C : nat -> (X -> HProp) -> Type) (U : nat -> X -> HProp)
  (c : forall k, C k (U k))
  : MixedFamily C 0 U
  := (fun k => generated_base (C k) (U k) (c k), fun k _ => c k).

Section Extend.

  Context `{HasTrChoice 0 nat} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (C : nat -> (X -> HProp) -> Type) `{forall k, IsPiSystem (C k)}
    (mC : forall k V, C k V -> is_measurable V) (cT : forall k, C k ⊤).

  Lemma measurable_mixed (m : nat) (U : nat -> X -> HProp) (g : MixedFamily C m U) (k : nat)
    : is_measurable (U k).
  Proof. exact (generated_least (C k) (mC k) (U k) (fst g k)). Qed.

  (** Replacing [U m] by an event of [C m] keeps a family mixed at
      [m + 1] mixed at [m]. *)
  Lemma mixed_update (m : nat) (U : nat -> X -> HProp) (g : MixedFamily C m.+1 U)
    (V : X -> HProp) (c : C m V)
    : MixedFamily C m (update U m V).
  Proof.
    split.
    - intros k. destruct (update_cases _ U m V k) as [e | [p e]]; rewrite e.
      + exact (fst g k).
      + destruct p. exact (generated_base (C m) V c).
    - intros k l. destruct (dec_paths m k) as [p | ne].
      + destruct p. rewrite update_same. exact c.
      + rewrite (update_other _ U m k V ne). apply (snd g k).
        destruct (equiv_leq_lt_or_eq l) as [lt | q]; [exact lt | destruct (ne q)].
  Qed.

  (** * 2. Extension one index at a time *)

  Lemma sel_update_congr (U : nat -> X -> HProp) (m : nat) (V : X -> HProp) (s : nat -> Bool)
    (N : nat) (hs : forall k, (k < N)%nat -> s k = true -> k <> m)
    : (sel_inter (update U m V) s N = sel_inter U s N)
      * (sel_prod (fun k => P (update U m V k)) s N = sel_prod (fun k => P (U k)) s N).
  Proof.
    pose proof (fun k l t => update_other _ U m k V (fun q => hs k l t q^)) as e.
    split.
    - exact (sel_inter_congr _ _ _ _ e).
    - exact (sel_prod_congr _ _ _ _ (fun k l t => ap P (e k l t))).
  Qed.

  Lemma sel_drop_ne_at (s : nat -> Bool) (m N : nat)
    : forall k, (k < N)%nat -> sel_drop s m k = true -> k <> m.
  Proof.
    intros k _ t q. destruct q. unfold sel_drop in t.
    destruct (dec (k = k)) as [_ | c]; [exact (false_ne_true t) | exact (c idpath)].
  Qed.

  Lemma mutual_mixed_step (m : nat)
    (IH : forall U, MixedFamily C m U -> MutuallyIndependent P U)
    (U : nat -> X -> HProp) (g : MixedFamily C m.+1 U)
    : MutuallyIndependent P U.
  Proof.
    intros s N.
    assert (out : (forall k, (k < N)%nat -> s k = true -> k <> m)
                  + ((s m = true) * (m < N)%nat)).
    { destruct (dec (m < N)%nat) as [l | nl].
      - recall (s m) as b eqn:e. destruct b.
        + right. exact (e, l).
        + left. intros k _ t q. destruct q^. exact (false_ne_true (e^ @ t)).
      - left. intros k l _ q. destruct q^. exact (nl l). }
    destruct out as [lo | [sm l]].
    - pose proof (IH _ (mixed_update m U g ⊤ (cT m)) s N) as M.
      destruct (sel_update_congr U m ⊤ s N lo) as [e1 e2].
      rewrite e1, e2 in M. exact M.
    - set (Rr := sel_inter U (sel_drop s m) N).
      pose proof (sel_drop_ne_at s m N) as dn.
      assert (agree : forall V, C m V -> P (V ⊓ Rr) = P Rr * P V).
      { intros V c.
        pose proof (IH _ (mixed_update m U g V c)) as M.
        pose proof (M s N) as M1.
        rewrite (sel_inter_drop _ s m N sm l), (sel_prod_drop _ s m N sm l) in M1.
        rewrite <- (M (sel_drop s m) N), update_same in M1.
        rewrite (fst (sel_update_congr U m V _ N dn)) in M1.
        rewrite meet_comm. exact M1. }
      assert (mR : is_measurable Rr)
        by exact (measurable_sel_inter U (measurable_mixed _ U g) _ N).
      pose proof (isfinitemeasure_restrict Rr mR P) as i1.
      pose proof (isfinitemeasure_scal (P Rr) (probability_nonneg P Rr mR) P) as i2.
      pose proof (measure_unique_choice (fun V => P (V ⊓ Rr)) (fun V => P Rr * P V)
                    (C m) (mC m) agree (agree ⊤ (cT m)) (U m) (fst g m)) as q.
      cbv beta in q.
      pose proof (IH _ (mixed_update m U g ⊤ (cT m)) (sel_drop s m) N) as M0.
      destruct (sel_update_congr U m ⊤ _ N dn) as [e1 e2].
      rewrite e1, e2 in M0.
      rewrite (sel_inter_drop _ s m N sm l), (sel_prod_drop _ s m N sm l), <- M0.
      rewrite meet_comm. exact q.
  Qed.

  (** * 3. The generated σ-algebras *)

  Theorem mutual_generated (h : forall U, (forall k, C k (U k)) -> MutuallyIndependent P U)
    (U : nat -> X -> HProp) (g : forall k, measurable_generated (C k) (U k))
    : MutuallyIndependent P U.
  Proof.
    assert (all : forall m U, MixedFamily C m U -> MutuallyIndependent P U).
    { intros m. induction m as [| m IH].
      - intros V gV. exact (h V (fun k => snd gV k (leq_zero_l k))).
      - exact (mutual_mixed_step m IH). }
    intros s N.
    set (U' := fun k => if dec (k < N)%nat then U k else ⊤).
    assert (gU : MixedFamily C N U').
    { split.
      - intros k. unfold U'. destruct (dec (k < N)%nat); [exact (g k) |].
        exact (generated_base (C k) ⊤ (cT k)).
      - intros k l. unfold U'. destruct (dec (k < N)%nat) as [lt | _]; [| exact (cT k)].
        destruct (lt_irrefl k (leq_trans lt l)). }
    assert (e : forall k, (k < N)%nat -> s k = true -> U' k = U k).
    { intros k l _. unfold U'. destruct (dec (k < N)%nat) as [_ | nl]; [reflexivity | destruct (nl l)]. }
    pose proof (all N U' gU s N) as M.
    rewrite (sel_inter_congr _ _ _ _ e), (sel_prod_congr _ _ _ _ (fun k l t => ap P (e k l t))) in M.
    exact M.
  Qed.

End Extend.

End Classical.
