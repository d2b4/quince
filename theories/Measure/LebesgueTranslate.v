(** Translations and dilations of Lebesgue measure on [R]. The
    translate [t + A] is [translate t A], the subset of [x] with
    [x - t ∈ A] (Axler's Definition 2.6), and the dilate [cA] is
    [dilate c A], the image [{c a | a ∈ A}].

    A cover of [A] by open intervals moves to a cover of [t + A] with the
    same lengths, and stretches to a cover of [cA] with lengths scaled by
    [|c|] (for [c < 0] through the reflection [dilate (-1)]). Since the
    Lebesgue outer measure is fixed by its outer bounds
    ([lebesgue_outer_le_mult]), [|t + A| = |A|]
    ([lebesgue_outer_translate], Axler's 2.7) and [|cA| = |c| |A|]
    ([lebesgue_outer_dilate], his Exercise 2A.2, with [0 · ∞ = 0]); the
    reverse bounds come from [A = -t + (t + A)] and [A ⊆ c⁻¹ (cA)].
    Measure/IntegralTranslate has the consequences for Lebesgue measure
    and the integral.

    Original, following Axler, *Measure, Integration & Real Analysis*
    (Springer GTM 282, 2020; author's PDF dated 12 June 2026),
    Definition 2.6 and 2.7 (p. 16) and Exercise 2A.2 (p. 23). Both
    theorems are stated under [ExcludedMiddle], which [lebesgue_outer]
    itself needs.

    Contents:
    1. Translates and dilates
    2. The outer measure
    3. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations Orders HPropLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Sum.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith IntervalLength OuterMeasure ExtendedReal
  ExtendedSup LebesgueOuter.

Local Open Scope hierarchy_scope.

(** * 1. Translates and dilates *)

Definition translate (t : R) (A : R -> HProp) : R -> HProp := fun x => A (x - t).

Definition dilate (c : R) (A : R -> HProp) : R -> HProp
  := fun x => Build_HProp (merely {a : R & prod (A a) (x = c * a)}).

(** * 2. The outer measure *)

Section Translate.

  (** If every outer bound [s] of [A] gives the bound [k s] of [B], then
      [|B| ≤ k |A|]. *)
  Lemma lebesgue_outer_le_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B : R -> HProp) (k : R) (pk : 0 < k)
    (h : forall s, outer_bound A s -> outer_bound B (k * s))
    : lebesgue_outer B ≤ fin k (Rlt_le_incl _ _ pk) * lebesgue_outer A.
  Proof.
    pose (a := lebesgue_outer A). assert (ea : lebesgue_outer A = a) by reflexivity.
    clearbody a. rewrite ea. destruct a as [[m hm] | []].
    - pose proof (snd (lebesgue_outer_iff A m hm) ea) as om.
      apply lebesgue_outer_le_fin. intros eps pe.
      assert (pe' : 0 < eps * / k) by exact (Rmult_lt_0_compat _ _ pe (Rinv_pos _ pk)).
      refine (outer_bound_le B _ _ _ (h _ (snd om _ pe'))).
      assert (nk : k <> 0) by (intro e; rewrite e in pk; exact (Rlt_irrefl _ pk)).
      assert (e : k * (m + eps / k) = k * m + eps).
      { refine (Rmult_plus_distr_l _ _ _ @ ap (fun y => k * m + y) _).
        refine (ap (fun y => k * y) (Rmult_comm _ _) @ Rmult_assoc _ _ _ @ _).
        rewrite (Rinv_l k nk). exact (Rmult_1_l eps). }
      cbn. rewrite e. exact (Rle_refl _).
    - change (lebesgue_outer B ≤ fin k (Rlt_le_incl 0 k pk) * infty).
      rewrite (mult_fin_infty k pk). exact (le_infty _).
  Qed.

  Lemma outer_bound_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (t : R) (A : R -> HProp) (s : R) (b : outer_bound A s)
    : outer_bound (translate t A) s.
  Proof.
    strip_truncations. destruct b as [I [[le cv] bs]].
    refine (tr ((fun n => (fst (I n) + t, snd (I n) + t)); ((_, _), _))).
    - intro n. cbn. pose proof (le n). linarith.
    - intros x u. pose proof (cv _ u) as w. strip_truncations. destruct w as [n [w1 w2]].
      refine (tr (n; (_, _))); cbn; linarith.
    - intro N. refine (transport (fun y => y ≤ s) _ (bs N)).
      apply (ap (fun f => sum_f_R0 f N)), path_forall. intro n.
      unfold interval_length. cbn. cring_paths.
  Qed.

  Lemma lebesgue_outer_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B : R -> HProp) (p : subset A B) (q : subset B A)
    : lebesgue_outer A = lebesgue_outer B.
  Proof. exact (antisymmetry (≤) _ _ (lebesgue_outer_mono A B p) (lebesgue_outer_mono B A q)). Qed.

  Lemma lebesgue_outer_le_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B : R -> HProp) (h : forall s, outer_bound A s -> outer_bound B s)
    : lebesgue_outer B ≤ lebesgue_outer A.
  Proof.
    rewrite <- (ennreal_mult_one_l (lebesgue_outer A)).
    exact (lebesgue_outer_le_mult A B 1 Rlt_0_1
             (fun s b => transport (outer_bound B) (Rmult_1_l s)^ (h s b))).
  Qed.

  Theorem lebesgue_outer_translate `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (t : R) (A : R -> HProp)
    : lebesgue_outer (translate t A) = lebesgue_outer A.
  Proof.
    apply (antisymmetry (≤)).
    - exact (lebesgue_outer_le_bounds A _ (outer_bound_translate t A)).
    - refine (transitivity (lebesgue_outer_mono A (translate (- t) (translate t A)) _)
                (lebesgue_outer_le_bounds _ _ (outer_bound_translate (- t) _))).
      intros x u. unfold translate. refine (transport A _ u). cring_paths.
  Qed.

  Lemma outer_bound_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (A : R -> HProp) (s : R) (b : outer_bound A s)
    : outer_bound (dilate (-1) A) s.
  Proof.
    strip_truncations. destruct b as [I [[le cv] bs]].
    refine (tr ((fun n => (- snd (I n), - fst (I n))); ((_, _), _))).
    - intro n. cbn. pose proof (le n). linarith.
    - intros x u. strip_truncations. destruct u as [a [u e]].
      pose proof (cv _ u) as w. strip_truncations. destruct w as [n [w1 w2]].
      assert (e' : x = - a) by (rewrite e; cring_paths).
      refine (tr (n; (_, _))); cbn; rewrite e'; linarith.
    - intro N. refine (transport (fun y => y ≤ s) _ (bs N)).
      apply (ap (fun f => sum_f_R0 f N)), path_forall. intro n.
      unfold interval_length. cbn. cring_paths.
  Qed.

  Lemma lebesgue_outer_reflect `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (A : R -> HProp)
    : lebesgue_outer (dilate (-1) A) = lebesgue_outer A.
  Proof.
    apply (antisymmetry (≤)).
    - exact (lebesgue_outer_le_bounds A _ (outer_bound_reflect A)).
    - refine (transitivity (lebesgue_outer_mono A (dilate (-1) (dilate (-1) A)) _)
                (lebesgue_outer_le_bounds _ _ (outer_bound_reflect _))).
      intros a u. refine (tr (-1 * a; (tr (a; (u, idpath)), _))). cring_paths.
  Qed.

  Lemma outer_bound_dilate_pos `{ua : Univalence}
      `{H : Funext} (c : R) (pc : 0 < c) (A : R -> HProp) (s : R)
    (b : outer_bound A s)
    : outer_bound (dilate c A) (c * s).
  Proof.
    strip_truncations. destruct b as [I [[le cv] bs]].
    refine (tr ((fun n => (c * fst (I n), c * snd (I n))); ((_, _), _))).
    - intro n. exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pc) (le n)).
    - intros x u. strip_truncations. destruct u as [a [u e]].
      pose proof (cv _ u) as w. strip_truncations. destruct w as [n [w1 w2]].
      refine (tr (n; (_, _))); cbn; rewrite e.
      + exact (Rmult_lt_compat_l _ _ _ pc w1).
      + exact (Rmult_lt_compat_l _ _ _ pc w2).
    - intro N.
      refine (transport (fun y => y ≤ c * s) _
                (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ pc) (bs N))).
      refine ((sum_f_R0_scal _ N c)^ @ _).
      apply (ap (fun f => sum_f_R0 f N)), path_forall. intro n.
      unfold interval_length. cbn. cring_paths.
  Qed.

  Lemma lebesgue_outer_dilate_pos `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (c : R) (pc : 0 < c) (A : R -> HProp)
    : lebesgue_outer (dilate c A) = fin c (Rlt_le_incl _ _ pc) * lebesgue_outer A.
  Proof.
    apply (antisymmetry (≤)).
    - exact (lebesgue_outer_le_mult A _ c pc (outer_bound_dilate_pos c pc A)).
    - pose proof (Rinv_pos c pc) as pc'.
      assert (nc : c <> 0) by (intro e; rewrite e in pc; exact (Rlt_irrefl _ pc)).
      assert (l : lebesgue_outer A ≤ fin (/ c) (Rlt_le_incl _ _ pc') * lebesgue_outer (dilate c A)).
      { refine (transitivity (lebesgue_outer_mono A (dilate (/ c) (dilate c A)) _)
                  (lebesgue_outer_le_mult _ _ _ pc' (outer_bound_dilate_pos (/ c) pc' _))).
        intros a u. refine (tr (c * a; (tr (a; (u, idpath)), _))).
        refine (_ @ ap (fun y => y * a) (Rmult_comm c (/ c)) @ (Rmult_assoc _ _ _)^).
        rewrite (Rinv_l c nc). exact (Rmult_1_l a)^. }
      refine (transitivity (ennreal_mult_le_compat_l _ _ _ l) _).
      rewrite ennreal_mult_assoc.
      assert (e : (fin c (Rlt_le_incl _ _ pc) * fin (/ c) (Rlt_le_incl _ _ pc') : ennreal) = 1)
        by exact (path_fin _ _ _ _ (Rinv_l c nc)).
      rewrite e, ennreal_mult_one_l. exact (reflexivity _).
  Qed.

  (** Axler's Exercise 2A.2: [|cA| = |c| |A|], with [0 · ∞ = 0]. *)
  Theorem lebesgue_outer_dilate `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (c : R) (A : R -> HProp)
    : lebesgue_outer (dilate c A) = fin (Rabs c) (Rabs_pos c) * lebesgue_outer A.
  Proof.
    destruct (Rle_lt_dec c 0) as [nc | pc].
    2: { rewrite (lebesgue_outer_dilate_pos c pc A).
         exact (ap (fun z => z * _) (path_fin _ _ _ _ (Rabs_pos_eq c (Rlt_le_incl _ _ pc))^)). }
    destruct (Rle_lt_dec 0 c) as [zc | mc].
    - destruct (Rle_antisym _ _ nc zc)^.
      rewrite (path_fin (Rabs 0) 0 _ (Rle_refl 0) Rabs_R0), ennreal_mult_zero_l.
      apply le_zero_eq. rewrite <- (lebesgue_outer_point 0). apply lebesgue_outer_mono.
      intros x u. strip_truncations. destruct u as [a [_ e]]. rewrite e. cbn. cring_paths.
    - assert (pc : 0 < - c) by linarith.
      rewrite (lebesgue_outer_ext (dilate c A) (dilate (-1) (dilate (- c) A))).
      + rewrite lebesgue_outer_reflect, (lebesgue_outer_dilate_pos (- c) pc A).
        exact (ap (fun z => z * _) (path_fin _ _ _ _ (Rabs_left c mc)^)).
      + intros x u. strip_truncations. destruct u as [a [u e]].
        refine (tr (- c * a; (tr (a; (u, idpath)), _))). rewrite e. cring_paths.
      + intros x u. strip_truncations. destruct u as [y [v e]]. strip_truncations.
        destruct v as [a [u f]]. refine (tr (a; (u, _))). rewrite e, f. cring_paths.
  Qed.

End Translate.

(** * 3. Examples *)

Example translate_at (t : R) (A : R -> HProp) (x : R) : translate t A x = A (x - t)
  := idpath.

Example dilate_at (c : R) (A : R -> HProp) (x : R)
  : dilate c A x = Build_HProp (merely {a : R & prod (A a) (x = c * a)})
  := idpath.

Example dilate_zero_point (A : R -> HProp) (a : R) (u : A a) : dilate 0 A (0 * a)
  := tr (a; (u, idpath)).
