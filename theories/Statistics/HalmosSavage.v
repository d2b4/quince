(** The Halmos–Savage lemma: a family of finite measures dominated by a
    σ-finite measure has an equivalent countable subfamily. There is a
    sequence [θᵢ] of members such that a measurable set null for every
    [mu θᵢ] is null for every member ([halmos_savage]).

    For a finite dominating [ν], a measurable [K] is carried by a
    sequence [θᵢ] ([Carries]) when every set null for all [mu θᵢ] meets
    [K] in a [ν]-null set. Each member [θ] carries its support
    [S_θ = {f_θ > 0}], [f_θ] its Radon–Nikodym density with respect to
    [ν], and [mu θ] is null off [S_θ] ([support_exists]). Carried sets
    are closed under countable unions ([carries_sup]), the sequences
    merged through Hierarchy/DiagonalSum's surjection [diag_pair]
    from [ℕ] onto [ℕ × ℕ]. The [ν]-measures
    of carried sets have a least upper bound [l]; countable choice gives
    carried [K n] with [ν(K n) > l - 1/(n+1)], whose union [Kₘ] has
    [ν(Kₘ) = l]. For any member [θ], [Kₘ ∪ S_θ] is carried, so
    [ν(S_θ \ Kₘ) = 0]; a set [U] null for the merged sequence then has
    [ν(U ∩ Kₘ) = 0], so [mu θ (U ∩ Kₘ) = 0], and [U \ Kₘ] lies in
    [(S_θ \ Kₘ) ∪ S_θᶜ], null for [mu θ]. A σ-finite [ν] is replaced by
    the finite [f · ν] with the same null sets (Measure/
    SigmaFiniteWeight's [sf_weight]).

    Original. The statement is Halmos and Savage, "Application of the
    Radon–Nikodym theorem to the theory of sufficient statistics", Ann.
    Math. Statist. 20 (1949), Lemma 7, as quoted by Cassese, "The
    theorem of Halmos and Savage under finite additivity", arXiv
    1401.7895v1, p. 1 (read 2026-11-02): each dominated set of
    probability measures has an equivalent countable subset. The paper
    itself and its proof were not read; the proof here is the usual
    maximal-support argument, written fresh.

    Contents:
    1. Carried sets
    2. The lemma for a finite dominating measure
    3. The lemma for a σ-finite dominating measure

    Layer: Statistics.
    Dependencies: Analysis IntervalCover; Measure ExtendedArith,
    SigmaAlgebra, MeasurableMap, Borel, ExtendedReal, ExtendedSeries,
    Measure, MeasureLimits, MeasurableReal, MeasurableExtended,
    Integral, IntegralScaling, IndicatorReal, IntegralAE, SigmaFinite,
    SigmaFiniteWeight, WithDensity, RadonNikodym; Numbers Linarith;
    Reals Axioms, Derived, Ring, Order, Inequalities, Completeness,
    Archimedean; Hierarchy Operations, Notations, Orders, HPropLattice,
    Subsets, Projective, DiagonalSum; HoTT Basics, Types,
    Truncations.Core, Universes.TruncType, ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets Projective
  DiagonalSum.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Completeness Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import IntervalCover.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap Borel ExtendedReal
  ExtendedSeries Measure MeasureLimits MeasurableReal MeasurableExtended Integral
  IntegralScaling IndicatorReal IntegralAE SigmaFinite SigmaFiniteWeight WithDensity
  RadonNikodym.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance measurable_ennreal.

(** * 1. Carried sets *)

Section Carried.

  Context `{Univalence} `{ExcludedMiddle} {X Th : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu} (hnu : nu ⊤ <> infty)
    (mu : Th -> (X -> HProp) -> ennreal) `{forall th, IsMeasure (mu th)}
    (hfin : forall th, mu th ⊤ <> infty) (dom : forall th, abs_cont (mu th) nu).

  (** [K] is carried by the sequence [θᵢ]: a set null for every
      [mu θᵢ] meets [K] in a [ν]-null set. *)
  Definition Carries (ths : nat -> Th) (K : X -> HProp) : Type
    := forall A, is_measurable A -> (forall i, mu (ths i) A = 0) -> nu (A ⊓ K) = 0.

  Example carries_bot (ths : nat -> Th) : Carries ths ⊥.
  Proof.
    intros A mA _.
    exact (ap nu (path_subset _ ⊥ (fun x p => snd p) (fun x e => Empty_rec e)) @ emeasure_bot).
  Qed.

  (** Countable unions, with the sequences merged. *)
  Lemma carries_sup (K : nat -> X -> HProp) (mK : forall n, is_measurable (K n))
    (ths : nat -> nat -> Th) (c : forall n, Carries (ths n) (K n))
    : Carries (fun m => ths (fst (diag_pair m)) (snd (diag_pair m))) (sup K).
  Proof.
    intros A mA z.
    assert (zn : forall n, nu (A ⊓ K n) = 0).
    { intro n. refine (c n A mA (fun i => _)).
      pose proof (z (n + tri (n + i))%nat) as q. rewrite diag_pair_surjective in q. exact q. }
    apply le_zero_eq.
    assert (mAK : forall n, is_measurable (A ⊓ K n))
      by (intro n; exact (measurable_meet _ _ mA (mK n))).
    refine (transitivity (emeasure_mono nu _ (sup (fun n => A ⊓ K n))
              (measurable_meet _ _ mA (measurable_sup _ mK)) (measurable_sup _ mAK)
              (fun x p => _)) _).
    - destruct p as [a s]. strip_truncations. destruct s as [n k]. exact (tr (n; (a, k))).
    - refine (transitivity (emeasure_countable_subadditive nu _ mAK) _).
      rewrite (path_forall _ _ zn). exact (transport (fun t => t ≤ 0) esum_zero^ (reflexivity _)).
  Qed.

  (** The support [{f_θ > 0}] of a member: carried by [θ] alone, and
      [mu θ] is null off it. *)
  Lemma support_exists `{HasTrChoice 0 nat} (th : Th)
    : merely {S : X -> HProp
              & (is_measurable S * Carries (fun _ => th) S * (mu th (complement S) = 0))%type}.
  Proof.
    pose proof (radon_nikodym nu (mu th) (exhaustion_finite nu hnu) (hfin th) (dom th)) as r.
    strip_truncations. destruct r as [f [[mf f0] ef]].
    pose proof (measurable_real_le f 0) as mZ.
    set (S := complement (preimage f (ray_le 0))).
    assert (mS : is_measurable S) by exact (measurable_compl _ mZ).
    apply tr. exists S. refine (mS, _, _).
    - (* [mu θ A = ∫_A f dν = 0] puts [A ∩ {f > 0}] in a [ν]-null set. *)
      intros A mA z. pose proof (z O) as zA. cbn beta in zA.
      rewrite (ef A mA) in zA. unfold with_density in zA.
      pose proof (measurable_density_term f A mA) as m.
      destruct (ae_zero_of_lintegral nu _ zA) as [N mN zN hN].
      apply le_zero_eq. rewrite <- zN.
      refine (emeasure_mono nu _ _ (measurable_meet _ _ mA mS) mN (fun x p => _)).
      destruct (LEM (N x) _) as [n | n]; [exact n |].
      pose proof (hN x n) as e. cbn beta in e. rewrite (rind_in A x (fst p)) in e.
      assert (hy : 0 ≤ f x * 1) by (pose proof (f0 x); linarith).
      pose proof (of_real_eq_zero _ hy e) as e'.
      apply Empty_rec. refine (snd p _). change (f x ≤ 0). rewrite Rmult_1_r in e'.
      rewrite e'. exact (Rle_refl 0).
    - (* Off [S], [f = 0]. *)
      rewrite (ef _ (measurable_compl _ mS)). unfold with_density.
      refine (ap (lintegral nu) (path_forall _ (fun _ => 0) (fun x => _)) @ lintegral_zero nu).
      destruct (LEM (preimage f (ray_le 0) x) _) as [l | l].
      + assert (e : f x = 0) by (pose proof (f0 x); change (f x ≤ 0) in l; linarith).
        rewrite e. refine (_ @ of_real_zero). apply ap. ring_paths.
      + rewrite (rind_out (complement S) x (fun c => c l)). refine (_ @ of_real_zero).
        apply ap. ring_paths.
  Qed.

End Carried.

(** * 2. The lemma for a finite dominating measure *)

(** A real that comes within every [1/(n+1)] of [l] from above is at
    least [l]. *)
Lemma le_of_inv_succ_lt (l x : R) (h : forall n : nat, l - / INR (S n) < x) : l ≤ x.
Proof.
  destruct (Rle_lt_dec l x) as [p | p]; [exact p |].
  assert (he : 0 < l - x) by linarith.
  pose proof (archimedes_inv (l - x) he) as a. strip_truncations. destruct a as [N hN].
  pose proof (h N). apply Empty_rec. linarith.
Qed.

Section Finite.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Th : Type} `{IsHSet Th}
    `{Measurable X} `{!IsSigmaAlgebra X}
    (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu} (hnu : nu ⊤ <> infty)
    (mu : Th -> (X -> HProp) -> ennreal) `{forall th, IsMeasure (mu th)}
    (hfin : forall th, mu th ⊤ <> infty) (dom : forall th, abs_cont (mu th) nu)
    (inh : merely Th).

  (** The [ν]-measures of the carried sets, as reals. *)
  Local Definition carried_value (r : R) : HProp
    := Build_HProp (merely {K : X -> HProp & (is_measurable K
          * merely {ths : nat -> Th & Carries nu mu ths K} * (r = to_real (nu K)))%type}).

  Example carried_value_bot (th : Th)
    : carried_value (to_real (nu ⊥))
    := tr (⊥; (measurable_bot, tr (fun _ => th; carries_bot nu mu _), idpath)).

  Lemma nu_finite (K : X -> HProp) (mK : is_measurable K) : nu K <> infty.
  Proof. exact (finite_le _ _ (emeasure_mono nu _ _ mK measurable_top (fun _ _ => tt)) hnu). Qed.

  Theorem halmos_savage_finite
    : merely {ths : nat -> Th
              & forall th U, is_measurable U -> (forall i, mu (ths i) U = 0) -> mu th U = 0}.
  Proof.
    pose proof inh as i. strip_truncations. rename i into th0.
    (* [l], the least upper bound of the carried values. *)
    assert (bd : bound carried_value).
    { apply tr. exists (to_real (nu ⊤)). intros r hr. strip_truncations.
      destruct hr as [K [[mK _] e]]. rewrite e.
      exact (to_real_mono _ _ (emeasure_mono nu _ _ mK measurable_top (fun _ _ => tt)) hnu). }
    assert (ne : merely {r : R & carried_value r})
      by exact (tr (to_real (nu ⊥); carried_value_bot th0)).
    destruct (completeness _ bd ne) as [l hl].
    (* Carried [K n] with [ν(K n) > l - 1/(n+1)], by countable choice. *)
    set (B := fun n : nat => {K : X -> HProp & {ths : nat -> Th
                & (is_measurable K * Carries nu mu ths K
                   * (l - / INR (S n) < to_real (nu K)))%type}}).
    assert (hC : forall ths K, IsHProp (Carries nu mu ths K)) by (intros; unfold Carries; exact _).
    assert (hB : forall n, IsHSet (B n)) by (intro n; unfold B; exact _).
    assert (ap' : forall n, merely (B n)).
    { intro n. assert (he : 0 < / INR (S n)) by exact (Rinv_pos _ (INR_S_pos n)).
      pose proof (lub_approx carried_value l _ hl he) as a. strip_truncations.
      destruct a as [r [hr lr]]. strip_truncations. destruct hr as [K [[mK cK] e]].
      strip_truncations. destruct cK as [ths cK].
      rewrite e in lr. exact (tr (K; (ths; (mK, cK, lr)))). }
    pose proof (hasochoice B hB ap') as rr. strip_truncations.
    set (K := fun n => (rr n).1). set (ths := fun n => (rr n).2.1).
    assert (mK : forall n, is_measurable (K n)) by exact (fun n => fst (fst (rr n).2.2)).
    assert (cK : forall n, Carries nu mu (ths n) (K n)) by exact (fun n => snd (fst (rr n).2.2)).
    assert (lK : forall n, l - / INR (S n) < to_real (nu (K n))) by exact (fun n => snd (rr n).2.2).
    (* Their union [Kₘ], carried by the merged sequence [T], has [ν(Kₘ) ≥ l]. *)
    set (T := fun m => ths (fst (diag_pair m)) (snd (diag_pair m))).
    pose proof (measurable_sup _ mK) as mKm.
    pose proof (carries_sup nu mu K mK ths cK) as cKm. change (Carries nu mu T (sup K)) in cKm.
    assert (hle : l ≤ to_real (nu (sup K))).
    { apply le_of_inv_succ_lt. intro n. refine (Rlt_le_trans _ _ _ (lK n) _).
      exact (to_real_mono _ _ (emeasure_mono nu _ _ (mK n) mKm (fun x k => tr (n; k)))
               (nu_finite _ mKm)). }
    apply tr. exists T. intros th U mU zU.
    pose proof (support_exists nu hnu mu hfin dom th) as sp. strip_truncations.
    destruct sp as [S [[mS cS] zS]].
    set (Km := sup K).
    (* [Kₘ ∪ S_θ] is carried, so its [ν]-measure is at most [l]: [ν(S_θ \ Kₘ) = 0]. *)
    set (K2 := seq_two Km S).
    set (ths2 := fun n : nat => match n with O => T | _ => fun _ : nat => th end).
    assert (mK2 : forall n, is_measurable (K2 n))
      by (intros [|[|n]]; [exact mKm | exact mS | exact measurable_bot]).
    assert (c2 : forall n, Carries nu mu (ths2 n) (K2 n))
      by (intros [|[|n]]; [exact cKm | exact cS | exact (carries_bot nu mu _)]).
    pose proof (carries_sup nu mu K2 mK2 ths2 c2) as cU.
    pose proof (measurable_sup _ mK2) as mU2.
    set (T2 := fun m => ths2 (fst (diag_pair m)) (snd (diag_pair m))).
    assert (v2 : to_real (nu (sup K2)) ≤ l)
      by exact (fst hl _ (tr (sup K2; (mU2, tr (T2; cU), idpath)))).
    pose proof (measurable_meet _ _ mU2 (measurable_compl _ mKm)) as mD.
    pose proof (emeasure_diff nu Km (sup K2) mKm mU2 (fun x k => tr (O; k))) as eD.
    assert (zD : nu (sup K2 ⊓ complement Km) = 0).
    { refine (to_real_le_zero _ (nu_finite _ mD) _).
      rewrite eD, (to_real_plus _ _ (nu_finite _ mKm) (nu_finite _ mD)) in v2. linarith. }
    assert (zSK : nu (S ⊓ complement Km) = 0).
    { apply le_zero_eq. rewrite <- zD.
      exact (emeasure_mono nu _ _ (measurable_meet _ _ mS (measurable_compl _ mKm)) mD
               (fun x p => (tr (1%nat; fst p), snd p))). }
    (* [U ∩ Kₘ] is [ν]-null, and [U \ Kₘ ⊆ (S_θ \ Kₘ) ∪ S_θᶜ] is [mu θ]-null. *)
    pose proof (measurable_compl _ mKm) as mC. pose proof (measurable_compl _ mS) as mSc.
    pose proof (dom th _ (measurable_meet _ _ mU mKm) (cKm U mU zU)) as m1.
    pose proof (dom th _ (measurable_meet _ _ mS mC) zSK) as m2.
    assert (m3 : mu th (U ⊓ complement Km) = 0).
    { apply le_zero_eq.
      refine (transitivity (emeasure_mono (mu th) _ ((S ⊓ complement Km) ⊔ complement S)
                (measurable_meet _ _ mU mC) (measurable_join _ _ (measurable_meet _ _ mS mC) mSc)
                (fun x p => _)) _).
      - destruct (LEM (S x) _) as [s | s]; [exact (tr (inl (s, snd p))) | exact (tr (inr s))].
      - refine (transitivity (emeasure_join_le (mu th) _ _ (measurable_meet _ _ mS mC) mSc) _).
        rewrite m2, zS, ennreal_plus_zero_l. exact (reflexivity _). }
    rewrite (emeasure_split (mu th) U Km mU mKm), m1, m3. exact (ennreal_plus_zero_l 0).
  Qed.

End Finite.

(** * 3. The lemma for a σ-finite dominating measure *)

(** Halmos and Savage's Lemma 7: a family of finite measures dominated
    by a σ-finite [ν] has a countable subfamily with the same null sets.
    [ν] is replaced by the finite [w · ν], [w] the weight of
    Measure/SigmaFiniteWeight, which has [ν]'s null sets. *)
Theorem halmos_savage `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X Th : Type}
  `{IsHSet Th} `{Measurable X} `{!IsSigmaAlgebra X}
  (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu} (em : Exhaustion nu)
  (mu : Th -> (X -> HProp) -> ennreal) `{forall th, IsMeasure (mu th)}
  (hfin : forall th, mu th ⊤ <> infty) (dom : forall th, abs_cont (mu th) nu) (inh : merely Th)
  : merely {ths : nat -> Th
            & forall th U, is_measurable U -> (forall i, mu (ths i) U = 0) -> mu th U = 0}.
Proof.
  pose proof (ismeasure_with_density nu (sf_weight nu em)) as mw.
  refine (halmos_savage_finite (with_density nu (sf_weight nu em)) (sf_weight_finite nu em) mu
            hfin (fun th U mU z => dom th U mU (sf_weight_null nu em U mU z)) inh).
Qed.

(** A one-member family is its own countable subfamily. *)
Example halmos_savage_unit `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {X : Type}
  `{Measurable X} `{!IsSigmaAlgebra X} (nu : (X -> HProp) -> ennreal) `{!IsMeasure nu}
  (em : Exhaustion nu) (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu} (hfin : mu ⊤ <> infty)
  (dom : abs_cont mu nu)
  : merely {ths : nat -> Unit
            & forall th U, is_measurable U -> (forall i, (fun _ : Unit => mu) (ths i) U = 0)
                           -> (fun _ : Unit => mu) th U = 0}
  := halmos_savage nu em (fun _ => mu) (fun _ => hfin) (fun _ => dom) (tr tt).
