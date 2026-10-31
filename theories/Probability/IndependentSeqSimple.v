(** Expectations of products of simple functions of an independent
    sequence. For an independent sequence [g] and simple [φ k], given by
    representations, [E Π_{k<N} φ k ∘ g k = Π_{k<N} E (φ k ∘ g k)]. When
    every factor is an indicator [1_{A k}] this is mutual independence,
    the product being the indicator of [⋂_{k<N} g k⁻¹(A k)]. Otherwise,
    by induction on [n], the statement holds when the factors from [n]
    on are indicators: the factor [n] is [c 1_B + ψ] for a shorter
    representation [ψ], and the product is linear in it
    (Analysis/InfiniteProduct). No σ-algebra
    is generated, so nothing here needs countable choice.

    Original; Durrett, *Probability: Theory and Examples*, Theorem 2.1.12
    (expectations of products of independent variables), for the
    statement.

    Contents:
    1. Products of simple functions
    2. Products of indicators
    3. Products of simple functions of an independent sequence

    Layer: Probability.
    Dependencies: IndependentSimple, FiniteSelection,
    IndependentComplements, Independence, LebesgueExpectation,
    ProbabilityMeasure; Measure IntegralLinear, Integrable,
    ExtendedToReal, SimpleStandard, SimpleIntegral, IndicatorReal,
    MeasurableReal, MeasurableMap, Borel, SigmaAlgebra, ExtendedReal;
    Analysis InfiniteProduct; Reals Axioms, Derived, Ring, Order,
    Inequalities, Abs, AbsTriangle; Hierarchy Operations, Notations,
    Orders, HPropLattice, Subsets, RangeSum, List, Update; HoTT Basics, Types,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations Orders
  HPropLattice Subsets RangeSum Update.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle.
From Quince.Analysis Require Import InfiniteProduct.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal MeasurableReal
  IndicatorReal SimpleIntegral SimpleStandard ExtendedToReal Integrable IntegralLinear.
From Quince.Probability Require Import ProbabilityMeasure LebesgueExpectation FiniteSelection
  Independence IndependentComplements IndependentSimple.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section SeqSimple.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{IsSigmaAlgebra X}
    (P : (X -> HProp) -> R) `{!IsProbabilityMeasure P}
    (g : nat -> X -> R) (hm : forall k, IsMeasurableMap (g k)) (hi : IndependentRVSeq P g).

  (** * 1. Products of simple functions *)

  (** A function [R -> R] given by a measurable simple representation. *)
  Definition IsSrep (phi : R -> R) : Type
    := {l : srep R & srep_measurable l * (forall y, phi y = srep_rvalue l y)}%type.

  (** The product [Π_{k<N} φ k ∘ g k]. *)
  Definition sprod (phi : nat -> R -> R) (N : nat) (x : X) : R
    := prod_range (fun k => phi k (g k x)) N.

  Example sprod_zero (phi : nat -> R -> R) (x : X) : sprod phi O x = 1 := idpath.

  Lemma isrep_rind (B : R -> HProp) (mB : is_measurable B) : IsSrep (rind B).
  Proof.
    refine ([((1; (Rlt_le_incl _ _ Rlt_0_1)), B)]; ((mB, tt), fun y => _)). cbn. ring_paths.
  Qed.

  Lemma measurable_isrep (phi : R -> R) (s : IsSrep phi) : IsMeasurableMap phi.
  Proof.
    destruct s as [l [ml e]]. rewrite (path_forall _ _ e). exact (measurable_srep_rvalue l ml).
  Qed.

  Lemma sprod_bounds (phi : nat -> R -> R) (N : nat)
    (hs : forall k, (k < N)%nat -> IsSrep (phi k))
    : (IsMeasurableMap (sprod phi N) * {c : R & forall x, Rabs (sprod phi N x) ≤ c})%type.
  Proof.
    induction N as [| N IH].
    - refine (measurable_real_const 1, (1; fun x => _)).
      rewrite (Rabs_pos_eq _ (Rlt_le_incl _ _ Rlt_0_1)). exact (Rle_refl _).
    - destruct (IH (fun k l => hs k (leq_succ_r l))) as [mN [c hc]].
      destruct (hs N (leq_refl _)) as [l [ml e]].
      pose proof (measurable_isrep (phi N) (l; (ml, e))).
      pose proof (measurable_compose (g N) (phi N)).
      split; [exact (measurable_real_mult (sprod phi N) (fun x => phi N (g N x))) |].
      refine (c * srep_bound l; fun x => _).
      change (Rabs (sprod phi N x * phi N (g N x)) ≤ c * srep_bound l).
      rewrite Rabs_mult, e, (Rabs_pos_eq _ (srep_rvalue_nonneg l _)).
      refine (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ (srep_rvalue_nonneg l _) (hc x)) _).
      refine (Rmult_le_compat_l _ _ _ _ (srep_rvalue_le_bound l _)).
      exact (Rle_trans _ _ _ (Rabs_pos _) (hc x)).
  Qed.

  Lemma integrable_sprod (phi : nat -> R -> R) (N : nat)
    (hs : forall k, (k < N)%nat -> IsSrep (phi k))
    : IsIntegrable (pmeasure P) (sprod phi N).
  Proof.
    destruct (sprod_bounds phi N hs) as [m [c hc]]. exact (integrable_bounded P _ c hc).
  Qed.

  Lemma integrable_isrep (phi : R -> R) (s : IsSrep phi) (k : nat)
    : IsIntegrable (pmeasure P) (fun x => phi (g k x)).
  Proof.
    destruct s as [l [ml e]].
    rewrite (path_forall (fun x => phi (g k x)) _ (fun x => e (g k x))).
    exact (integrable_srep_comp P (g k) l ml).
  Qed.

  (** * 2. Products of indicators *)

  Lemma sel_prod_true (p : nat -> R) (N : nat) : sel_prod p (fun _ => true) N = prod_range p N.
  Proof. induction N as [| N IH]; [reflexivity |]. exact (ap (fun t => t * p N) IH). Qed.

  Lemma rind_sel_inter_true (U : nat -> X -> HProp) (N : nat) (x : X)
    : prod_range (fun k => rind (U k) x) N = rind (sel_inter U (fun _ => true) N) x.
  Proof.
    induction N as [| N IH]; [exact (rind_in ⊤ x tt)^ |].
    change (prod_range (fun k => rind (U k) x) N * rind (U N) x
            = rind (sel_inter U (fun _ => true) N ⊓ U N) x).
    rewrite IH. exact (rind_meet _ _ x).
  Qed.

  Lemma expectation_sprod_rind (phi : nat -> R -> R) (N : nat)
    (hB : forall k, (k < N)%nat -> {B : R -> HProp & is_measurable B * (forall y, phi k y = rind B y)}%type)
    : expectation P (sprod phi N) = prod_range (fun k => expectation P (fun x => phi k (g k x))) N.
  Proof.
    pose (A := fun k => match dec (k < N)%nat with inl l => (hB k l).1 | inr _ => ⊤ end).
    assert (mA : forall k, is_measurable (A k)).
    { intros k. unfold A. destruct (dec (k < N)%nat) as [l | l];
        [exact (fst (hB k l).2) | exact measurable_top]. }
    assert (eA : forall k, (k < N)%nat -> forall y, phi k y = rind (A k) y).
    { intros k l y. unfold A. destruct (dec (k < N)%nat) as [l' | l'];
        [| destruct (l' l)].
      rewrite (path_ishprop l' l). exact (snd (hB k l).2 y). }
    pose (U := fun k => preimage (g k) (A k)).
    assert (mU : forall k, is_measurable (U k)) by (intros k; exact (hm k _ (mA k))).
    rewrite (expectation_ext P _ (rind (sel_inter U (fun _ => true) N))).
    2: { intros x. unfold sprod. rewrite <- rind_sel_inter_true. apply fold_range_ext.
         intros k l. exact (eA k l (g k x)). }
    rewrite (expectation_rind P _ (measurable_sel_inter U mU _ N)), (hi A mA (fun _ => true) N),
      sel_prod_true.
    apply fold_range_ext. intros k l.
    rewrite (expectation_ext P _ (rind (U k)) (fun x => eA k l (g k x))).
    exact (expectation_rind P _ (mU k))^.
  Qed.

  (** * 3. Products of simple functions of an independent sequence *)

  (** * 4. Products of simple functions of an independent sequence *)

  (** The product is linear in its factor [n]. *)
  Lemma sprod_linear (phi phi1 phi2 : nat -> R -> R) (a b : R) (n N : nat) (lt : (n < N)%nat)
    (hn : forall y, phi n y = a * phi1 n y + b * phi2 n y)
    (h1 : forall k, k <> n -> phi1 k = phi k) (h2 : forall k, k <> n -> phi2 k = phi k) (x : X)
    : sprod phi N x = a * sprod phi1 N x + b * sprod phi2 N x.
  Proof.
    refine (prod_range_linear _ _ _ a b n (hn _) _ _ N lt).
    - intros k ne. exact (ap10 (h1 k ne) _).
    - intros k ne. exact (ap10 (h2 k ne) _).
  Qed.

  Lemma expectation_sprod_from (N n : nat) (phi : nat -> R -> R)
    (hs : forall k, (k < N)%nat -> IsSrep (phi k))
    (hB : forall k, (n <= k)%nat -> (k < N)%nat
          -> {B : R -> HProp & is_measurable B * (forall y, phi k y = rind B y)}%type)
    : expectation P (sprod phi N) = prod_range (fun k => expectation P (fun x => phi k (g k x))) N.
  Proof.
    revert phi hs hB. induction n as [| n IH]; intros phi hs hB.
    { exact (expectation_sprod_rind phi N (fun k l => hB k (leq_zero_l k) l)). }
    destruct (dec (n < N)%nat) as [ln | ln].
    2: { refine (IH phi hs (fun k l l' => _)). destruct (ln (leq_trans (leq_succ l) l')). }
    destruct (hs n ln) as [L [mL eL]].
    revert phi hs hB eL. induction L as [| [c B] L IHL]; intros phi hs hB eL.
    - (* The factor [n] is [0]. *)
      assert (e0 : forall y, phi n y = 0) by (intros y; exact (eL y)).
      assert (z : forall x, sprod phi N x = 0).
      { intros x. rewrite (sprod_linear phi phi phi 0 0 n N ln
                             (fun y => ltac:(rewrite (e0 y); ring_paths))
                             (fun k _ => idpath) (fun k _ => idpath) x).
        ring_paths. }
      rewrite (expectation_ext P _ (fun _ => 0) z), (expectation_const P 0).
      assert (en : expectation P (fun x => phi n (g n x)) = 0).
      { rewrite (expectation_ext P _ (fun _ => 0) (fun x => e0 _)). exact (expectation_const P 0). }
      set (p := fun k => expectation P (fun x => phi k (g k x))).
      assert (hp : p n = 0 * p n + 0 * p n) by (unfold p; rewrite en; ring_paths).
      rewrite (prod_range_linear p p p 0 0 n hp (fun k _ => idpath) (fun k _ => idpath) N ln).
      ring_paths.
    - (* The factor [n] is [c 1_B + ψ]: replace it by [1_B] and by [ψ]. *)
      assert (lnl : forall k, (n <= k)%nat -> k <> n -> (n.+1 <= k)%nat).
      { intros k l ne. destruct (dec (n < k)%nat) as [q | q]; [exact q |].
        destruct (ne (leq_antisym (fst leq_iff_not_gt q) l)). }
      destruct mL as [mB mL].
      set (phi1 := update phi n (rind B)). set (phi2 := update phi n (srep_rvalue L)).
      assert (e1 : phi1 n = rind B) by exact (update_same _ phi n _).
      assert (e2 : phi2 n = srep_rvalue L) by exact (update_same _ phi n _).
      assert (o1 : forall k, k <> n -> phi1 k = phi k) by (intros k ne; exact (update_other _ phi n k _ (fun p => ne p^))).
      assert (o2 : forall k, k <> n -> phi2 k = phi k) by (intros k ne; exact (update_other _ phi n k _ (fun p => ne p^))).
      assert (hn : forall y, phi n y = c.1 * phi1 n y + 1 * phi2 n y).
      { intros y. rewrite e1, e2, eL. cbn [srep_rvalue]. ring_paths. }
      assert (hs1 : forall k, (k < N)%nat -> IsSrep (phi1 k)).
      { intros k l. destruct (dec (k = n)) as [q | q].
        - destruct q. rewrite e1. exact (isrep_rind B mB).
        - rewrite (o1 k q). exact (hs k l). }
      assert (hs2 : forall k, (k < N)%nat -> IsSrep (phi2 k)).
      { intros k l. destruct (dec (k = n)) as [q | q].
        - destruct q. rewrite e2. exact (L; (mL, fun y => idpath)).
        - rewrite (o2 k q). exact (hs k l). }
      assert (hB1 : forall k, (n <= k)%nat -> (k < N)%nat
                    -> {B' : R -> HProp & is_measurable B' * (forall y, phi1 k y = rind B' y)}%type).
      { intros k l l'. destruct (dec (k = n)) as [q | q].
        - destruct q. exact (B; (mB, ap10 e1)).
        - rewrite (o1 k q). exact (hB k (lnl k l q) l'). }
      assert (hB2 : forall k, (n.+1 <= k)%nat -> (k < N)%nat
                    -> {B' : R -> HProp & is_measurable B' * (forall y, phi2 k y = rind B' y)}%type).
      { intros k l l'. assert (q : k <> n) by (intros q; destruct q; exact (lt_irrefl _ l)).
        rewrite (o2 k q). exact (hB k l l'). }
      pose proof (integrable_sprod phi1 N hs1). pose proof (integrable_sprod phi2 N hs2).
      rewrite (expectation_ext P _ _ (sprod_linear phi phi1 phi2 c.1 1 n N ln hn o1 o2)).
      rewrite (expectation_plus P (fun x => c.1 * sprod phi1 N x) (fun x => 1 * sprod phi2 N x)),
        (expectation_scal P c.1 (sprod phi1 N)), (expectation_scal P 1 (sprod phi2 N)).
      rewrite (IH phi1 hs1 hB1), (IHL mL phi2 hs2 hB2 (ap10 e2)).
      symmetry.
      refine (prod_range_linear _ _ _ c.1 1 n _
                (fun k ne => ap (fun f => expectation P (fun x => f (g k x))) (o1 k ne))
                (fun k ne => ap (fun f => expectation P (fun x => f (g k x))) (o2 k ne)) N ln).
      pose proof (integrable_isrep (rind B) (isrep_rind B mB) n).
      pose proof (integrable_isrep (srep_rvalue L) (L; (mL, fun y => idpath)) n).
      rewrite (expectation_ext P (fun x => phi n (g n x))
                 (fun x => c.1 * rind B (g n x) + 1 * srep_rvalue L (g n x))).
      2: { intros x. rewrite hn, e1, e2. reflexivity. }
      rewrite (expectation_plus P (fun x => c.1 * rind B (g n x)) (fun x => 1 * srep_rvalue L (g n x))),
        (expectation_scal P c.1 (fun x => rind B (g n x))),
        (expectation_scal P 1 (fun x => srep_rvalue L (g n x))), e1, e2.
      reflexivity.
  Qed.

  (** For simple [φ k], [E Π_{k<N} φ k ∘ g k = Π_{k<N} E (φ k ∘ g k)]. *)
  Theorem expectation_sprod (phi : nat -> R -> R) (N : nat)
    (hs : forall k, (k < N)%nat -> IsSrep (phi k))
    : expectation P (sprod phi N) = prod_range (fun k => expectation P (fun x => phi k (g k x))) N.
  Proof.
    refine (expectation_sprod_from N N phi hs (fun k l l' => _)).
    destruct (lt_irrefl _ (leq_trans l' l)).
  Qed.

End SeqSimple.
