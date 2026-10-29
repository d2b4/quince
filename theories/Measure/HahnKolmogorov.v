(** The Hahn–Kolmogorov theorem: a pre-measure [μ₀] on an algebra of
    sets [A] extends to a measure on the σ-algebra [A] generates. The
    extension is the outer measure of covers,
    [hk_outer E = inf { Σₙ μ₀ (Fₙ) : Fₙ ∈ A, E ⊆ ⋃ₙ Fₙ }], written as the
    supremum of its lower bounds. It is an outer measure: countable
    subadditivity takes a cover of each [Uₖ] within [ε / 2ᵏ⁺¹] and lists
    them along [diag_pair], as [LebesgueOuter] does for intervals. A
    member of [A] is Carathéodory measurable, since [μ₀] splits each set
    of a cover additively along it, and [hk_outer] agrees with [μ₀] on
    [A] by [SetAlgebra]'s countable subadditivity. [CaratheodoryMeasure]
    then makes [hk_outer] a measure on the Carathéodory measurable
    subsets, which hold the σ-algebra [A] generates
    ([ismeasure_hk_generated]).

    Original, following Tao, *An Introduction to Measure Theory* (AMS
    Graduate Studies in Mathematics 126, 2011; the author's preliminary
    version), Theorem 1.7.8 (p. 185) and its proof (pp. 186–187), read
    on the rendered page for the statement. Countable choice
    ([HasTrChoice 0 nat]) picks the covers.

    Contents:
    1. The outer measure of covers
    2. An outer measure
    3. On the algebra: [μ₀], and Carathéodory measurable
    4. The extension

    Layer: Measure.
    Dependencies: SetAlgebra, Caratheodory, CaratheodoryMeasure,
    SigmaGenerated, LebesgueOuter, LebesgueHalfLine, SimpleRep, Measure,
    FiniteMeasure, ExtendedSupSet, ExtendedSeries, ExtendedSup,
    ExtendedReal, SigmaAlgebra; Numbers Linarith; Analysis HalfPow;
    Reals Axioms, Derived, Order; Hierarchy Operations, Notations,
    Orders, Monoid, RangeSum, DiagonalSum, HPropLattice, CompleteLattice,
    Subsets, Projective; HoTT Basics, Types, Truncations, Universes.TruncType,
    ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid RangeSum DiagonalSum
  HPropLattice CompleteLattice Subsets Projective.
From Quince.Reals Require Import Axioms Derived Order.
From Quince.Analysis Require Import HalfPow.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure ExtendedReal ExtendedSup
  ExtendedSeries ExtendedSupSet Measure SigmaGenerated Caratheodory CaratheodoryMeasure
  LebesgueOuter LebesgueHalfLine SimpleRep SetAlgebra.

Local Open Scope hierarchy_scope.

(** [x ≤ a + ε] for every [ε > 0] gives [x ≤ a], for finite [a]. *)
Lemma ennreal_le_of_le_plus_eps (x a : ennreal) (fa : a <> infty)
  (h : forall eps, 0 < eps -> x ≤ a + of_real eps)
  : x ≤ a.
Proof.
  destruct a as [[r hr] | []]; [| elim (fa idpath)].
  apply ennreal_le_of_le_plus. intros eps pe. pose proof (Rlt_le_incl _ _ pe) as pe'.
  refine (transitivity (h eps pe) _).
  change (fin r hr + of_real eps ≤ of_real (r + eps + eps)).
  rewrite <- (of_real_fin r hr), <- (of_real_plus r eps hr pe').
  apply of_real_le. linarith.
Qed.

Lemma ennreal_plus_eps_not_le (a : ennreal) (fa : a <> infty) (eps : R) (pe : 0 < eps)
  (l : a + of_real eps ≤ a)
  : Empty.
Proof.
  destruct a as [[r hr] | []]; [| elim (fa idpath)].
  rewrite (of_real_fin eps (Rlt_le_incl _ _ pe)) in l. change (r + eps ≤ r) in l. linarith.
Qed.

Section Covers.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} (A : (X -> HProp) -> Type)
    (mu0 : (X -> HProp) -> ennreal).

  (** * 1. The outer measure of covers *)

  Definition IsAlgebraCover (E : X -> HProp) (F : nat -> X -> HProp) : Type
    := ((forall n, A (F n)) * subset E (sup F))%type.

  Example algebra_cover_at (E : X -> HProp) (F : nat -> X -> HProp)
    : IsAlgebraCover E F = ((forall n, A (F n)) * subset E (sup F))%type := idpath.

  Definition hk_outer (E : X -> HProp) : ennreal
    := sup_set (fun a => forall F, IsAlgebraCover E F -> a ≤ esum (fun n => mu0 (F n))).

  Lemma hk_outer_le_cover (E : X -> HProp) (F : nat -> X -> HProp) (c : IsAlgebraCover E F)
    : hk_outer E ≤ esum (fun n => mu0 (F n)).
  Proof. apply sup_set_le. intros a h. exact (h F c). Qed.

  Lemma le_hk_outer (E : X -> HProp) (t : ennreal)
    (h : forall F, IsAlgebraCover E F -> t ≤ esum (fun n => mu0 (F n)))
    : t ≤ hk_outer E.
  Proof. exact (le_sup_set _ t h). Qed.

  (** A finite [hk_outer E] is approached by covers within any [ε]. *)
  Lemma hk_outer_approx (E : X -> HProp) (fE : hk_outer E <> infty) (eps : R) (pe : 0 < eps)
    : merely {F : nat -> X -> HProp
              & (IsAlgebraCover E F * (esum (fun n => mu0 (F n)) ≤ hk_outer E + of_real eps))%type}.
  Proof.
    destruct (LEM (merely {F : nat -> X -> HProp
              & (IsAlgebraCover E F * (esum (fun n => mu0 (F n)) ≤ hk_outer E + of_real eps))%type}) _)
      as [w | nw]; [exact w |].
    elim (ennreal_plus_eps_not_le (hk_outer E) fE eps pe).
    apply le_hk_outer. intros F c. apply ennreal_not_le. intro l. exact (nw (tr (F; (c, l)))).
  Qed.

  (** * 2. An outer measure *)

  Lemma hk_outer_mono (E E' : X -> HProp) (p : subset E E') : hk_outer E ≤ hk_outer E'.
  Proof.
    apply le_hk_outer. intros F [aF c].
    exact (hk_outer_le_cover E F (aF, fun x u => c x (p x u))).
  Qed.

  (** Covers [C k] of the [U k], listed along [diag_pair], cover the
      union; their partial sums are below the rows' sums. *)
  Lemma algebra_cover_diag (U : nat -> X -> HProp) (C : nat -> nat -> X -> HProp)
    (cC : forall k, IsAlgebraCover (U k) (C k))
    : IsAlgebraCover (sup U) (fun m => C (fst (diag_pair m)) (snd (diag_pair m))).
  Proof.
    refine (fun m => fst (cC (fst (diag_pair m))) (snd (diag_pair m)), _).
    intros x w. strip_truncations. destruct w as [k u].
    pose proof (snd (cC k) x u) as c. strip_truncations. destruct c as [j oj].
    refine (tr ((k + tri (k + j))%nat; _)). rewrite (diag_pair_surjective k j). exact oj.
  Qed.

  Lemma diag_partial_le (u : nat -> nat -> ennreal) (b : nat -> ennreal)
    (row : forall k, esum (u k) ≤ b k) (N : nat)
    : sum_range (fun m => u (fst (diag_pair m)) (snd (diag_pair m))) N ≤ sum_range b (S N).
  Proof.
    pose (f := fun m => u (fst (diag_pair m)) (snd (diag_pair m))).
    assert (e : (S (tri N) + N)%nat = tri (S N)).
    { change (tri (S N)) with (S N + tri N)%nat. exact (ap S (nat_add_comm _ _)). }
    refine (transitivity (transport (fun n => sum_range f N ≤ sum_range f n) e
                            (increasing_add _ (sum_range_increasing f) (S (tri N)) N)) _).
    refine (transport (fun w => w ≤ _) (fold_range_diag u (S N))^ _).
    exact (sum_range_mono _ _ (fun k => transitivity (le_esum (u k) _) (row k)) (S N)).
  Qed.

  Context `{HasTrChoice 0 nat} (hA : forall U, IsHProp (A U)).

  Theorem hk_outer_sigma_subadditive (U : nat -> X -> HProp) (t : ennreal)
    (h : forall n, sum_range (fun k => hk_outer (U k)) n ≤ t)
    : hk_outer (sup U) ≤ t.
  Proof.
    destruct t as [[T hT] | []]; [| exact (le_infty _)].
    apply ennreal_le_of_le_plus_eps; [exact (inl_ne_inr _ _) |]. intros eps pe.
    assert (fU : forall k, hk_outer (U k) <> infty).
    { intro k. exact (finite_le _ _ (transitivity (term_le_sum_range _ k) (h (S k))) (inl_ne_inr _ _)). }
    pose (B := fun k => {F : nat -> X -> HProp & (IsAlgebraCover (U k) F
                 * (esum (fun n => mu0 (F n)) ≤ hk_outer (U k) + of_real (halves eps k)))%type}).
    assert (hB : forall k, IsHSet (B k)) by (intro k; exact _).
    refine (Trunc_rec (fun C : forall k, B k => _)
              (hasochoice B hB (fun k => hk_outer_approx (U k) (fU k) _ (halves_pos eps pe k)))).
    refine (transitivity (hk_outer_le_cover _ _
                            (algebra_cover_diag U (fun k => (C k).1) (fun k => fst (C k).2))) _).
    apply esum_le. intro N.
    refine (transitivity (diag_partial_le (fun k j => mu0 ((C k).1 j)) _ (fun k => snd (C k).2) N) _).
    refine (transport (fun w => w ≤ _) (fold_range_op _ _ (S N))^ _).
    refine (ennreal_plus_le_compat _ _ _ _ (h (S N)) _).
    refine (transport (fun w => w ≤ _)
              (sum_range_of_real _ (fun k => Rlt_le_incl _ _ (halves_pos eps pe k)) (S N))^ _).
    exact (of_real_le _ _ (sum_halves_le eps pe (S N))).
  Qed.

  (** The laws ask of [A] and [μ₀] only that membership is a
      proposition, [A ⊥] and [μ₀ ⊥ = 0], so [SemiringExtension] uses
      them for semirings. *)
  Lemma isoutermeasure_hk_outer_of (ab : A ⊥) (mb : mu0 ⊥ = 0) : IsOuterMeasure hk_outer.
  Proof.
    snapply Build_IsOuterMeasure.
    - apply (antisymmetry (≤)); [| exact (zero_le _)].
      refine (transitivity (hk_outer_le_cover ⊥ (fun _ => ⊥) (fun _ => ab, fun x u => tr (0%nat; u))) _).
      rewrite mb, esum_zero. exact (reflexivity _).
    - exact hk_outer_mono.
    - exact hk_outer_sigma_subadditive.
  Qed.

End Covers.

Section HahnKolmogorov.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} (A : (X -> HProp) -> Type)
    `{!IsSetAlgebra A} (mu0 : (X -> HProp) -> ennreal) `{!IsPreMeasure A mu0}.

  Local Notation hk_outer := (hk_outer A mu0).
  Local Notation IsAlgebraCover := (IsAlgebraCover A).

  (** * 3. On the algebra: [μ₀], and Carathéodory measurable *)

  (** [μ₀] on a member of [A] covered by [E, ⊥, ⊥, ...]; [hk_outer] is
      [μ₀] on [A]. *)
  Theorem hk_outer_algebra (E : X -> HProp) (aE : A E) : hk_outer E = mu0 E.
  Proof.
    apply (antisymmetry (≤)).
    - refine (transitivity (hk_outer_le_cover A mu0 E (seq_two E ⊥)
                              (setalg_seq_two A E ⊥ aE setalg_bot, fun x u => tr (0%nat; u))) _).
      rewrite (esum_eventually_zero _ 1).
      + exact (transport (fun w => w ≤ _) (ennreal_plus_zero_l _)^ (reflexivity _)).
      + intros [| [| n]] p; [destruct (not_lt_zero_r _ p) | exact premeasure_bot | exact premeasure_bot].
    - apply (le_hk_outer A mu0). intros F [aF c]. exact (premeasure_countable_subadditive A mu0 E aE F aF c).
  Qed.

  Example hk_outer_bot : hk_outer ⊥ = 0 := hk_outer_algebra ⊥ setalg_bot @ premeasure_bot.

  Context `{HasTrChoice 0 nat}.

  Global Instance isoutermeasure_hk_outer : IsOuterMeasure hk_outer
    := isoutermeasure_hk_outer_of A mu0 setalg_hprop setalg_bot premeasure_bot.

  Lemma algebra_cover_meet (T E : X -> HProp) (aE : A E) (F : nat -> X -> HProp)
    (c : IsAlgebraCover T F)
    : IsAlgebraCover (T ⊓ E) (fun n => F n ⊓ E).
  Proof.
    refine (fun n => setalg_meet A _ _ (fst c n) aE, _).
    intros x [t e]. pose proof (snd c x t) as w. strip_truncations. exact (tr (w.1; (w.2, e))).
  Qed.

  Theorem caratheodory_of_algebra (E : X -> HProp) (aE : A E) : caratheodory hk_outer E.
  Proof.
    refine (caratheodory_of_ge hk_outer E _). intro T.
    assert (cases : (hk_outer T <> infty) + (hk_outer T = infty)).
    { destruct (hk_outer T) as [x | []]; [exact (inl (inl_ne_inr _ _)) | exact (inr idpath)]. }
    destruct cases as [fT | iT]; [| rewrite iT; exact (le_infty _)].
    apply ennreal_le_of_le_plus_eps; [exact fT |]. intros eps pe.
    refine (Trunc_rec (fun w => _) (hk_outer_approx A mu0 T fT eps pe)). destruct w as [F [c l]].
    refine (transitivity (ennreal_plus_le_compat _ _ _ _
              (hk_outer_le_cover A mu0 _ _ (algebra_cover_meet T E aE F c))
              (hk_outer_le_cover A mu0 _ _ (algebra_cover_meet T (complement E) (setalg_compl A E aE) F c)))
              (transitivity _ l)).
    rewrite <- esum_plus. apply esum_mono. intro n.
    exact (transport (fun w => _ ≤ w) (premeasure_split A mu0 (F n) E (fst c n) aE)^ (reflexivity _)).
  Qed.

  (** * 4. The extension *)

  Theorem hahn_kolmogorov
    : (@IsMeasure X (caratheodory hk_outer) hk_outer
       * (forall E, A E -> caratheodory hk_outer E * (hk_outer E = mu0 E)))%type.
  Proof.
    exact (ismeasure_caratheodory hk_outer,
           fun E aE => (caratheodory_of_algebra E aE, hk_outer_algebra E aE)).
  Qed.

  Corollary caratheodory_generated (E : X -> HProp) (g : measurable_generated A E)
    : caratheodory hk_outer E.
  Proof.
    exact (@generated_least X A (caratheodory hk_outer) (issigmaalgebra_caratheodory hk_outer)
             caratheodory_of_algebra E g).
  Qed.

  (** Tao's Theorem 1.7.8 on the σ-algebra [A] generates. *)
  Corollary ismeasure_hk_generated : @IsMeasure X (measurable_generated A) hk_outer.
  Proof.
    exact (ismeasure_sub (caratheodory hk_outer) (measurable_generated A) hk_outer
             caratheodory_generated (ismeasure_caratheodory hk_outer)).
  Qed.

End HahnKolmogorov.
