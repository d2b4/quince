(** The Lebesgue decomposition for any measure [mu]. A measure [nu]
    both absolutely continuous and singular with respect to [mu] is [0]
    ([abs_cont_singular_zero]). A finite measure [nu] splits as
    [nu (· ⊓ complement B) + nu (· ⊓ B)], absolutely continuous plus
    singular, for a [mu]-null [B] ([lebesgue_decomposition_any]), with no
    σ-finiteness asked of [mu]: [B] is the union of null sets [B k] whose
    [nu]-measure comes within [1 / (k + 1)] of the supremum [b] of [nu]
    over the null sets ([sup_set_approx]), so [nu B = b]; a null [E]
    joined to [B] stays null, so [nu (E ∖ B) = 0]. And a decomposition
    is unique ([lebesgue_decomposition_unique_any]): if
    [nu1 + nu2 = nu1' + nu2'] with [nu1], [nu1'] absolutely continuous
    and [nu2], [nu2'] singular, then [nu1 = nu1'] and [nu2 = nu2'], for
    any measures, finite or not, with or without a density; off the
    union [N] of the two null sets the singular parts vanish, and on [N]
    the absolutely continuous ones do. [RadonNikodym]'s decomposition
    asks [mu] σ-finite and [RadonNikodymUnique]'s uniqueness asks the
    absolutely continuous parts to have densities.

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026), 9.34,
    p. 270, and 9.35, p. 271 (read on the rendered pages 2026-11-14), for
    positive measures where Axler's [nu] is a complex measure: 9.35's
    existence for a finite positive [nu], as the margin note of p. 271
    allows, and its uniqueness for positive measures, proved without
    subtracting, so with no finiteness. Under [ExcludedMiddle], and
    [HasTrChoice 0 nat] for the existence.

    Contents:
    1. Absolutely continuous and singular
    2. Uniqueness of the decomposition
    3. Existence for a finite [nu]

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle Truncations.Core Universes.TruncType.
From Quince.Hierarchy Require Import Operations Notations Orders Subsets Projective.
From Quince.Reals Require Import Axioms Derived Inequalities Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import SigmaAlgebra ExtendedReal ExtendedSeries ExtendedArith
  ExtendedSupSet Measure MeasureLimits RadonNikodym.

Local Open Scope hierarchy_scope.

(** A finite supremum of a set containing [0] is approached within any [ε]. *)
Lemma sup_set_approx `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (P : ennreal -> Type) (p0 : P 0)
  (fb : sup_set P <> infty) (eps : R) (pe : 0 < eps)
  : merely {a : ennreal & (P a * (sup_set P ≤ a + of_real eps))%type}.
Proof.
  destruct (LEM (merely {a : ennreal & (P a * (sup_set P ≤ a + of_real eps))%type}) _) as [w | nw];
    [exact w |].
  assert (h : forall a, P a -> a + of_real eps ≤ sup_set P).
  { intros a pa. apply ennreal_not_le. intros l. exact (nw (tr (a; (pa, l)))). }
  pose proof (sup_set_le P) as hle. clear nw.
  revert fb h hle. generalize (sup_set P) as b. intros b fb h hle.
  rewrite (of_real_fin eps (Rlt_le_incl _ _ pe)) in h.
  pose proof (h 0 p0) as h0.
  destruct b as [[r hr] | []]; [| elim (fb idpath)].
  assert (q : 0 ≤ r - eps). { cbn in h0. linarith. }
  assert (l : inl (r; hr) ≤ fin (r - eps) q).
  { apply hle. intros a pa. pose proof (h a pa) as ha. ennreal_solve. }
  apply Empty_rec. cbn in l. linarith.
Qed.

Section LebesgueDecompositionAny.

  (** * 1. Absolutely continuous and singular *)

  Lemma null_meet `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (U N : X -> HProp) (mU : is_measurable U) (mN : is_measurable N) (z : mu N = 0)
    : mu (U ⊓ N) = 0.
  Proof.
    apply le_zero_eq. rewrite <- z.
    exact (emeasure_mono mu _ _ (measurable_meet _ _ mU mN) mN (fun x p => snd p)).
  Qed.

  (** Axler's 9.34: a measure both absolutely continuous and singular
      with respect to [mu] is [0]. *)
  Theorem abs_cont_singular_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu}
    (ac : abs_cont nu mu) (sg : mutually_singular nu mu)
    (U : X -> HProp) (mU : is_measurable U)
    : nu U = 0.
  Proof.
    strip_truncations. destruct sg as [S [[mS zS] zc]].
    rewrite (emeasure_split nu U S mU mS).
    rewrite (ac _ (measurable_meet _ _ mU mS) (null_meet mu U S mU mS zS)).
    assert (z : nu (U ⊓ Subsets.complement S) = 0).
    { apply le_zero_eq. rewrite <- zc.
      exact (emeasure_mono nu _ _ (measurable_meet _ _ mU (measurable_compl _ mS))
               (measurable_compl _ mS) (fun x p => snd p)). }
    rewrite z. exact (ennreal_plus_zero_l _).
  Qed.

  (** * 2. Uniqueness of the decomposition *)

  Lemma abs_cont_off_null `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu} (ac : abs_cont nu mu)
    (N : X -> HProp) (mN : is_measurable N) (z : mu N = 0) (U : X -> HProp) (mU : is_measurable U)
    : nu U = nu (U ⊓ Subsets.complement N).
  Proof.
    rewrite (emeasure_split nu U N mU mN), (ac _ (measurable_meet _ _ mU mN) (null_meet mu U N mU mN z)).
    exact (ennreal_plus_zero_l _).
  Qed.

  Lemma singular_off `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu} (S N : X -> HProp)
    (mS : is_measurable S) (mN : is_measurable N) (s : subset S N)
    (zc : nu (Subsets.complement S) = 0) (U : X -> HProp) (mU : is_measurable U)
    : ((nu (U ⊓ Subsets.complement N) = 0) * (nu U = nu (U ⊓ N)))%type.
  Proof.
    assert (z : nu (U ⊓ Subsets.complement N) = 0).
    { apply le_zero_eq. rewrite <- zc.
      exact (emeasure_mono nu _ _ (measurable_meet _ _ mU (measurable_compl _ mN))
               (measurable_compl _ mS) (fun x p q => snd p (s x q))). }
    refine (z, _). rewrite (emeasure_split nu U N mU mN), z. exact (ennreal_plus_zero_r _).
  Qed.

  (** 9.35's uniqueness, for any measures: two decompositions into an
      absolutely continuous and a singular part agree. *)
  Theorem lebesgue_decomposition_unique_any `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (nu1 nu2 nu1' nu2' : (X -> HProp) -> ennreal)
    `{!IsMeasure nu1} `{!IsMeasure nu2} `{!IsMeasure nu1'} `{!IsMeasure nu2'}
    (a1 : abs_cont nu1 mu) (a1' : abs_cont nu1' mu)
    (s2 : mutually_singular nu2 mu) (s2' : mutually_singular nu2' mu)
    (e : forall U, is_measurable U -> nu1 U + nu2 U = nu1' U + nu2' U)
    (U : X -> HProp) (mU : is_measurable U)
    : ((nu1 U = nu1' U) * (nu2 U = nu2' U))%type.
  Proof.
    strip_truncations. destruct s2 as [S [[mS zS] zc]]. destruct s2' as [S' [[mS' zS'] zc']].
    pose (N := S ⊔ S'). pose proof (measurable_join _ _ mS mS' : is_measurable N) as mN.
    assert (zN : mu N = 0).
    { apply le_zero_eq. refine (transitivity (emeasure_join_le mu S S' mS mS') _).
      rewrite zS, zS', ennreal_plus_zero_l. exact (zero_le _). }
    pose proof (fun x (u : S x) => tr (inl u) : N x) as sN.
    pose proof (fun x (u : S' x) => tr (inr u) : N x) as sN'.
    pose proof (measurable_meet _ _ mU (measurable_compl _ mN)) as mUc.
    pose proof (measurable_meet _ _ mU mN) as mUN.
    split.
    - rewrite (abs_cont_off_null mu nu1 a1 N mN zN U mU), (abs_cont_off_null mu nu1' a1' N mN zN U mU).
      refine ((ennreal_plus_zero_r _)^ @ _ @ ennreal_plus_zero_r _).
      refine (ap (fun t => _ + t) (fst (singular_off nu2 S N mS mN sN zc U mU))^ @ e _ mUc
              @ ap (fun t => _ + t) (fst (singular_off nu2' S' N mS' mN sN' zc' U mU))).
    - rewrite (snd (singular_off nu2 S N mS mN sN zc U mU)),
        (snd (singular_off nu2' S' N mS' mN sN' zc' U mU)).
      refine ((ennreal_plus_zero_l _)^ @ _ @ ennreal_plus_zero_l _).
      refine (ap (fun t => t + _) (a1 _ mUN (null_meet mu U N mU mN zN))^ @ e _ mUN
              @ ap (fun t => t + _) (a1' _ mUN (null_meet mu U N mU mN zN))).
  Qed.

  (** * 3. Existence for a finite [nu] *)

  (** 9.35's existence for a finite [nu] and any [mu]. *)
  Theorem lebesgue_decomposition_any `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      `{HasTrChoice 0 nat} (nu : (X -> HProp) -> ennreal)
    `{!IsMeasure nu} (hnu : nu ⊤ <> infty)
    : merely {B : X -> HProp & (is_measurable B * (mu B = 0)
        * abs_cont (fun U => nu (U ⊓ Subsets.complement B)) mu
        * mutually_singular (fun U => nu (U ⊓ B)) mu)%type}.
  Proof.
    pose (P := fun a : ennreal => merely {B : X -> HProp
                 & ((is_measurable B * (mu B = 0)) * (a = nu B))%type}).
    assert (p0 : P 0). { exact (tr (⊥; ((measurable_bot, emeasure_bot), emeasure_bot^))). }
    assert (fb : sup_set P <> infty).
    { refine (finite_le _ _ (sup_set_le P (nu ⊤) _) hnu). intros a pa. strip_truncations.
      destruct pa as [B [[mB _] e]]. rewrite e.
      exact (emeasure_mono nu _ _ mB measurable_top (fun x _ => tt)). }
    assert (approx : forall k : nat, merely {B : X -> HProp & ((is_measurable B * (mu B = 0))
                       * (sup_set P ≤ nu B + of_real (/ INR (S k))))%type}).
    { intros k. pose proof (sup_set_approx P p0 fb _ (Rinv_pos _ (INR_S_pos k))) as w.
      strip_truncations. destruct w as [a [pa l]]. strip_truncations.
      destruct pa as [B [mz e]]. rewrite e in l. exact (tr (B; (mz, l))). }
    refine (Trunc_rec (fun C : forall k, {B : X -> HProp & ((is_measurable B * (mu B = 0))
                         * (sup_set P ≤ nu B + of_real (/ INR (S k))))%type} => _)
              (hasochoice _ (fun k => _) approx)).
    pose (B := sup (fun k => (C k).1)).
    pose proof (measurable_sup _ (fun k => fst (fst (C k).2)) : is_measurable B) as mB.
    assert (zB : mu B = 0).
    { apply le_zero_eq.
      refine (transitivity (emeasure_countable_subadditive mu _ (fun k => fst (fst (C k).2))) _).
      assert (q : (fun k => mu (C k).1) = (fun _ => 0)).
      { apply path_forall. intros k. exact (snd (fst (C k).2)). }
      rewrite q, esum_zero. exact (zero_le _). }
    assert (fB : nu B <> infty).
    { exact (finite_le _ _ (emeasure_mono nu _ _ mB measurable_top (fun x _ => tt)) hnu). }
    assert (bB : sup_set P ≤ nu B).
    { apply (ennreal_le_of_le_plus_eps _ _ fB). intros eps pe.
      pose proof (archimedes_inv eps pe) as w. strip_truncations. destruct w as [k lk].
      refine (transitivity (snd (C k).2) _). apply ennreal_plus_le_compat.
      - exact (emeasure_mono nu _ _ (fst (fst (C k).2)) mB (fun x u => tr (k; u))).
      - exact (of_real_le _ _ (Rlt_le_incl _ _ lk)). }
    refine (tr (B; (((mB, zB), _), _))).
    - intros E mE zE. cbn beta.
      pose proof (measurable_join _ _ mB mE) as mD.
      assert (zD : mu (B ⊔ E) = 0).
      { apply le_zero_eq. refine (transitivity (emeasure_join_le mu B E mB mE) _).
        rewrite zB, zE, ennreal_plus_zero_l. exact (zero_le _). }
      pose proof (le_sup_set P (nu (B ⊔ E)) (tr (B ⊔ E; ((mD, zD), idpath)))) as lD.
      rewrite (emeasure_split nu (B ⊔ E) B mD mB) in lD.
      assert (p1 : (B ⊔ E) ⊓ B = B).
      { exact (path_subset _ _ (fun x p => snd p) (fun x b => (tr (inl b), b))). }
      assert (p2 : (B ⊔ E) ⊓ Subsets.complement B = E ⊓ Subsets.complement B).
      { refine (path_subset _ _ _ (fun x p => (tr (inr (fst p)), snd p))).
        intros x [d nb]. strip_truncations. destruct d as [b | e]; [elim (nb b) | exact (e, nb)]. }
      rewrite p1, p2 in lD.
      apply le_zero_eq. pose proof (transitivity lD bB) as l. clear - l fB.
      revert l fB. generalize (nu B), (nu (E ⊓ Subsets.complement B)). intros a c l fa.
      ennreal_solve.
    - apply tr. exists B. refine ((mB, zB), _).
      exact (ap nu (path_subset _ ⊥ (fun x p => fst p (snd p)) (fun x e => Empty_rec e))
             @ emeasure_bot).
  Qed.

End LebesgueDecompositionAny.
