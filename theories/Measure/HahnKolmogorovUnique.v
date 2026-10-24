(** Uniqueness of the Hahn–Kolmogorov extension. Let [μ₀] be a
    pre-measure on an algebra of sets [A] that is σ-finite: an
    increasing sequence [Xₖ] of members of finite [μ₀] covers [X]. Then
    every measure [μ] on a σ-algebra holding [A] and agreeing with [μ₀]
    on [A] agrees with [hk_outer] on the σ-algebra [A] generates
    ([hk_unique_generated]).

    Tao's way, without Dynkin's theorem: [μ ≤ hk_outer] on the
    measurable subsets, since [μ] of a set is at most [μ] of the union
    of any cover by members of [A] ([hk_outer_ge]). For [Z] in [A] of
    finite [μ₀] and [Y] measurable for both, [μ] and [hk_outer] split
    [μ₀ Z] along [Y] into two pairs of parts, each part of [μ] below
    that of [hk_outer], so the parts agree. With [Z] the differences
    [Xₖ \ Xₖ₋₁], which are disjoint and cover [X], [hk_outer E] is at
    most the sum of the [μ (Zₖ ⊓ E)], which is [μ E].

    Original, following Tao, *An Introduction to Measure Theory* (AMS
    Graduate Studies in Mathematics 126, 2011; the author's preliminary
    version), Exercise 1.7.7 (p. 187) and its hint, first
    [μ'(E) ≤ μ*(E)].

    Contents:
    1. Exhaustions by members of finite measure
    2. The extension is the largest
    3. Uniqueness

    Layer: Measure.
    Dependencies: HahnKolmogorov, SetAlgebra, Caratheodory,
    CaratheodoryMeasure, SigmaGenerated, DisjointDifferences,
    MeasureLimits, Measure, FiniteMeasure, ExtendedSeries, ExtendedReal,
    SigmaAlgebra; Numbers Linarith; Reals Axioms, Derived; Hierarchy
    Operations, Notations, Orders, RangeSum, HPropLattice,
    CompleteLattice, Subsets, Projective; HoTT Basics, Types,
    Truncations, Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders RangeSum HPropLattice
  CompleteLattice Subsets Projective.
From Quince.Reals Require Import Axioms Derived.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure ExtendedReal ExtendedSeries Measure
  MeasureLimits DisjointDifferences SigmaGenerated Caratheodory CaratheodoryMeasure SetAlgebra
  HahnKolmogorov.

Local Open Scope hierarchy_scope.

(** Two parts below two parts with the same finite sum are equal. *)
Lemma ennreal_eq_of_le_plus (a a' b b' : ennreal) (p : a ≤ a') (q : b ≤ b')
  (e : a + b = a' + b') (f : a' + b' <> infty)
  : a = a'.
Proof.
  destruct a' as [[x' hx'] | []], b' as [[y' hy'] | []]; try (elim (f idpath)).
  destruct a as [[x hx] | []], b as [[y hy] | []]; try solve [destruct p | destruct q].
  apply path_fin. pose proof (fin_inj _ _ _ _ e) as e'. change (x + y = x' + y') in e'.
  change (x ≤ x') in p. change (y ≤ y') in q. linarith.
Qed.

Section Unique.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} (A : (X -> HProp) -> Type)
    `{!IsSetAlgebra A} (mu0 : (X -> HProp) -> ennreal) `{!IsPreMeasure A mu0}.

  Local Notation nu := (hk_outer A mu0).

  (** * 1. Exhaustions by members of finite measure *)

  Record AlgebraExhaustion := {
    aexh_set : nat -> X -> HProp ;
    aexh_mem : forall k, A (aexh_set k) ;
    aexh_increasing : forall k, subset (aexh_set k) (aexh_set (S k)) ;
    aexh_cover : forall x, merely {k : nat & aexh_set k x} ;
    aexh_finite : forall k, mu0 (aexh_set k) <> infty }.

  (** A finite pre-measure is exhausted by the whole space. *)
  Definition exhaustion_top (f : mu0 ⊤ <> infty) : AlgebraExhaustion
    := {| aexh_set := fun _ => ⊤ ; aexh_mem := fun _ => setalg_top A ;
          aexh_increasing := fun _ => subset_refl _ ; aexh_cover := fun x => tr (0%nat; tt) ;
          aexh_finite := fun _ => f |}.

  Example exhaustion_top_set (f : mu0 ⊤ <> infty) : aexh_set (exhaustion_top f) 3 = ⊤ := idpath.

  (** * 2. The extension is the largest *)

  Context `{M : Measurable X} `{!IsSigmaAlgebra X} (mu : (X -> HProp) -> ennreal)
    `{!IsMeasure mu} (hA : forall U, A U -> is_measurable U)
    (agree : forall U, A U -> mu U = mu0 U).

  Lemma hk_outer_ge (E : X -> HProp) (mE : is_measurable E) : mu E ≤ nu E.
  Proof.
    apply le_hk_outer. intros F [aF c].
    refine (transitivity (emeasure_mono mu E (sup F) mE (measurable_sup F (fun n => hA _ (aF n))) c) _).
    refine (transitivity (emeasure_countable_subadditive mu F (fun n => hA _ (aF n))) _).
    exact (transport (fun w => _ ≤ esum w) (path_forall _ _ (fun n => agree _ (aF n)))
             (reflexivity _)).
  Qed.

  Context `{HasTrChoice 0 nat}.

  (** On a member of finite measure, the parts along [Y] agree. *)
  Lemma hk_outer_part (Z Y : X -> HProp) (aZ : A Z) (fZ : mu0 Z <> infty)
    (mY : is_measurable Y) (cY : caratheodory nu Y)
    : mu (Z ⊓ Y) = nu (Z ⊓ Y).
  Proof.
    pose proof (emeasure_split mu Z Y (hA _ aZ) mY) as sm.
    refine (ennreal_eq_of_le_plus _ _ _ _ (hk_outer_ge _ (measurable_meet _ _ (hA _ aZ) mY))
              (hk_outer_ge _ (measurable_diff _ _ (hA _ aZ) mY)) (sm^ @ _ @ cY Z) _).
    - exact (agree Z aZ @ (hk_outer_algebra A mu0 Z aZ)^).
    - rewrite <- (cY Z), (hk_outer_algebra A mu0 Z aZ). exact fZ.
  Qed.

  (** * 3. Uniqueness *)

  Theorem hk_unique (ex : AlgebraExhaustion) (E : X -> HProp) (mE : is_measurable E)
    (cE : caratheodory nu E)
    : mu E = nu E.
  Proof.
    pose (Xs := aexh_set ex). pose (P := fun k => seq_diff Xs k ⊓ E).
    assert (aD : forall k, A (seq_diff Xs k)) by exact (setalg_seq_diff A Xs (aexh_mem ex)).
    assert (mP : forall k, is_measurable (P k)) by exact (fun k => measurable_meet _ _ (hA _ (aD k)) mE).
    assert (dP : Disjoint P)
      by exact (fun m n x u v => disjoint_seq_diff Xs (aexh_increasing ex) m n x (fst u) (fst v)).
    assert (eP : sup P = E).
    { apply path_subset; [intros x w; strip_truncations; exact (snd w.2) |].
      intros x e. pose proof (aexh_cover ex x) as w. strip_truncations.
      pose proof (seq_diff_cover Xs w.1 x w.2) as s. strip_truncations. exact (tr (s.1; (s.2, e))). }
    assert (fD : forall k, mu0 (seq_diff Xs k) <> infty).
    { intro k. refine (finite_le _ _ (premeasure_mono A mu0 _ _ (aD k) (aexh_mem ex k) _) (aexh_finite ex k)).
      exact (subset_seq_diff Xs k). }
    assert (pk : forall k, mu (P k) = nu (P k)) by exact (fun k => hk_outer_part _ E (aD k) (fD k) mE cE).
    apply (antisymmetry (≤)); [exact (hk_outer_ge E mE) |].
    rewrite <- eP. rewrite (emeasure_sigma_esum mu P mP dP).
    apply outer_sigma_subadditive. intro n.
    exact (transport (fun w => _ ≤ esum w) (path_forall _ _ pk)^ (le_esum _ n)).
  Qed.

  Corollary hk_unique_generated (ex : AlgebraExhaustion) (E : X -> HProp)
    (g : measurable_generated A E)
    : mu E = nu E.
  Proof.
    exact (hk_unique ex E (generated_least A hA E g) (caratheodory_generated A mu0 E g)).
  Qed.

End Unique.
