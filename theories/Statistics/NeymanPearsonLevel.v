(** The Neyman–Pearson lemma, part (i): every level [α ∈ ]0, 1[] is
    the level of some Neyman–Pearson test. With [G], [E] and their
    limits from Statistics/NeymanPearsonSize, let [c⋆] be the infimum
    of [{c ≥ 0 : G(c) ≤ α}] (from the completeness axiom). Right
    continuity gives [G(c⋆) ≤ α]; below [c⋆], [G > α], so the left
    limit gives [G(c⋆) + E(c⋆) ≥ α] (at [c⋆ = 0], [G + E = 1],
    [np_size_zero]);
    [γ = (α - G(c⋆)) / E(c⋆)], or [0] when [E(c⋆) = 0], fills the gap
    ([np_level_exists]). With Statistics/NeymanPearson's
    [neyman_pearson], the test so found is most powerful at level [α].

    Original, following Gentle, *Theory of Statistics* (the author's
    PDF ©2000–2025), Theorem 7.1 (p. 518), part (i), read for the
    statement, whose proof the PDF leaves blank.

    Layer: Statistics.
    Dependencies: Statistics NeymanPearsonSize, NeymanPearson; Measure
    IndicatorReal, IntegralLinear, Integrable, Measure, ExtendedReal, Borel,
    MeasurableMap, SigmaAlgebra; Analysis Sequences, LimitOrder; Numbers
    Linarith; Reals Axioms, Derived, Ring, Order, Inequalities,
    Completeness, Archimedean; Hierarchy Operations, Notations,
    DecField; HoTT Basics, Types, Truncations.Core, ExcludedMiddle,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations DecField.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Completeness Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitOrder.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ExtendedReal Measure
  Integrable IntegralLinear IndicatorReal.
From Quince.Statistics Require Import NeymanPearson NeymanPearsonSize.

Local Open Scope hierarchy_scope.

Section Level.

  Context `{Univalence} `{ExcludedMiddle} {X : Type} `{Measurable X} `{!IsSigmaAlgebra X}
    (mu : (X -> HProp) -> ennreal) `{!IsMeasure mu}
    (p0 p1 : X -> R) `{!IsIntegrable mu p0} `{!IsIntegrable mu p1}
    (hp0 : forall x, 0 ≤ p0 x) (hp1 : forall x, 0 ≤ p1 x) (tot0 : integral mu p0 = 1).

  Local Notation G := (np_size mu p0 p1).
  Local Notation E := (np_tie_mass mu p0 p1).

  (** At [c = 0] the two regions cover everything. *)
  Lemma np_size_zero : G 0 + E 0 = 1.
  Proof.
    pose proof (integrable_size mu p0 p1 0). pose proof (integrable_tie_mass mu p0 p1 0).
    unfold np_size, np_tie_mass. rewrite <- integral_plus; try exact _. rewrite <- tot0.
    apply ap. apply path_forall. intro x.
    assert (g : 0 ≤ np_gap p0 p1 0 x).
    { unfold np_gap. assert (e : p1 x - 0 * p0 x = p1 x) by ring_paths. rewrite e. exact (hp1 x). }
    refine (_ @ ap (fun w => w * p0 x) (np_cover p0 p1 0 x g) @ _); ring_paths.
  Qed.

  Theorem np_level_exists (alpha : R) (ha : 0 < alpha) (ha1 : alpha < 1)
    : {c : R & {gam : R & prod (prod (0 ≤ c) (prod (0 ≤ gam) (gam ≤ 1)))
        (integral mu (fun x => np_test p0 p1 c gam x * p0 x) = alpha)}}.
  Proof.
    destruct (np_size_small mu p0 p1 hp1 alpha ha) as [c0 [hc0 s0]].
    (* [T y] says [-y] lies in [{c ≥ 0 : G(c) ≤ α}]; [c⋆ = - sup T]. *)
    pose (T := fun y : R => Build_HProp (prod (0 ≤ - y) (G (- y) ≤ alpha))).
    assert (bT : bound T).
    { apply tr. exists 0. intros y [s _]. linarith. }
    assert (nT : merely {y : R & T y}).
    { apply tr. exists (- c0). assert (e : - - c0 = c0) by ring_paths.
      change (prod (0 ≤ - - c0) (G (- - c0) ≤ alpha)). rewrite e. exact (hc0, s0). }
    destruct (completeness T bT nT) as [m [ub lub]].
    assert (hcs : 0 ≤ - m).
    { assert (k : m ≤ 0) by (apply lub; intros y [s _]; linarith). linarith. }
    assert (below : forall c, 0 ≤ c -> G c ≤ alpha -> - m ≤ c).
    { intros c h0 h1. assert (e : - - c = c) by ring_paths.
      assert (k : - c ≤ m).
      { apply ub. change (prod (0 ≤ - - c) (G (- - c) ≤ alpha)). rewrite e. exact (h0, h1). }
      linarith. }
    (* From the right, [G(c⋆) ≤ α]. *)
    assert (right : G (- m) ≤ alpha).
    { refine (Un_cv_le_const _ _ _ (np_size_right mu p0 p1 hp0 (- m)) _). intros n.
      pose proof (Rinv_pos _ (INR_S_pos n)) as he.
      destruct (LEM (merely {y : R & prod (T y) (m - / INR (S n) < y)}) _) as [w | w].
      - strip_truncations. destruct w as [y [[s0' s1'] l]].
        refine (Rle_trans _ _ _ (np_size_anti mu p0 p1 hp0 (- y) _ _) s1'). linarith.
      - assert (k : m ≤ m - / INR (S n)).
        { apply lub. intros y s. destruct (Rle_lt_dec y (m - / INR (S n))) as [l | l];
            [exact l | elim (w (tr (y; (s, l))))]. }
        linarith. }
    (* From the left, [G(c⋆) + E(c⋆) ≥ α]. *)
    assert (left : alpha ≤ G (- m) + E (- m)).
    { destruct (Rle_lt_dec (- m) 0) as [z | z].
      - assert (e : - m = 0) by exact (Rle_antisym _ _ z hcs). rewrite e, np_size_zero.
        exact (Rlt_le_incl _ _ ha1).
      - refine (Un_cv_ge_const _ _ _ (np_size_left mu p0 p1 hp0 (- m) z) _). intros n.
        destruct (Rle_lt_dec (G (- m - - m * / INR (S (S n)))) alpha) as [l | l];
          [| exact (Rlt_le_incl _ _ l)].
        assert (i1 : 1 ≤ INR (S (S n))).
        { change (1 ≤ 1 + INR (S n)). pose proof (INR_nonneg (S n)). linarith. }
        pose proof (Rinv_le_contravar _ _ Rlt_0_1 i1) as i2. rewrite decfield_inv_one in i2.
        pose proof (Rmult_le_compat_l _ _ _ hcs i2) as i3.
        pose proof (Rmult_lt_0_compat _ _ z (Rinv_pos _ (INR_S_pos (S n)))) as i4.
        assert (e : - m * 1 = - m) by ring_paths. rewrite e in i3.
        assert (h0 : 0 ≤ - m - - m * / INR (S (S n))) by linarith.
        pose proof (below _ h0 l). linarith. }
    (* [γ] fills the gap. *)
    pose proof (integral_nonneg mu _
                  (fun x => Rmult_le_pos _ _ (rind_nonneg (np_tie p0 p1 (- m)) x) (hp0 x))) as hE.
    change (0 ≤ E (- m)) in hE.
    destruct (Rle_lt_dec (E (- m)) 0) as [z | z].
    - exists (- m), 0. refine ((hcs, (Rle_refl 0, Rlt_le_incl _ _ Rlt_0_1)), _).
      rewrite (np_test_level mu p0 p1).
      assert (e : G (- m) + 0 * E (- m) = G (- m)) by ring_paths.
      rewrite e. apply Rle_antisym; [exact right | linarith].
    - exists (- m), ((alpha - G (- m)) / E (- m)).
      refine ((hcs, (_, _)), _).
      + apply Rmult_le_pos; [linarith | exact (Rlt_le_incl _ _ (Rinv_pos _ z))].
      + assert (k : alpha - G (- m) ≤ E (- m)) by linarith.
        pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ (Rinv_pos _ z)) k) as k'.
        assert (e : E (- m) * / E (- m) = 1).
        { field_paths. exact (Rlt_Req_neq' _ z). }
        rewrite e in k'. exact k'.
      + rewrite (np_test_level mu p0 p1). field_paths. exact (Rlt_Req_neq' _ z).
  Qed.

End Level.
