(** Integrals of [[0, ∞]]-valued functions over sets. For a measurable
    [g] and a measurable [A], [g 1_A] is measurable; on a set [B] where
    [c ≤ g] the integral [∫ g 1_B] is at least [c μ(B)], and where
    [h ≤ c] the integral [∫ h 1_B] is at most [c μ(B)]. For a σ-algebra
    [G] inside the ambient one, on a measure with every set of finite
    measure, two [G]-measurable such functions [g] and [h] with
    [∫ g 1_A ≤ ∫ h 1_A] for every [A] in [G] have [g ≤ h] almost
    everywhere: the sets [{h ≤ c} ∩ {g > c + 1/(j+1)}], for [c] a grid
    point, are in [G] and so null, and they cover [{h < g}].

    Re-proved from FormalML ProbTheory/ConditionalExpectation
    ([is_conditional_expectation_nneg_le],
    [is_conditional_expectation_nneg_unique]; the module names no
    author; IBM's FormalML project).
    Changes: over any measure with every set of finite measure; the
    sets [{h ≤ c} ∩ {g > c + 1/(j+1)}] for the grid points [c] rather
    than the level sets of [h] cut by those of [g].

    Contents:
    1. Integrals over a set
    2. Comparison by the integrals over the sets of [G]

    Layer: Measure.

    Provenance: FormalML; module ProbTheory/ConditionalExpectation
    (`is_conditional_expectation_nneg_le`,
    `is_conditional_expectation_nneg_unique`, lines 204-501 read); commit
    8ee433dc802fca35f6bceb6dacb69d3c1315e886; 9121 upstream lines; reproved.

    License: Apache-2.0; adapted from FormalML, notice in
    docs/sources/licenses/FormalML.md. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Orders
  HPropLattice CompleteLattice Subsets CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Measure Require Import ExtendedArith SigmaAlgebra MeasurableMap ExtendedReal
  ExtendedSeries Measure MeasureLimits RealDense MeasurableExtended SimpleFunction
  SimpleIntegral SimpleRep Integral AlmostEverywhere IntegralAE AELimit.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance measurable_ennreal.

Section ExtendedSets.

  (** * 1. Integrals over a set *)

  Global Instance measurable_mult_indicator `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (g : X -> ennreal) `{!IsMeasurableMap g}
    (A : X -> HProp) (mA : is_measurable A) : IsMeasurableMap (fun x => g x * indicator A x).
  Proof.
    apply measurable_ennreal_of_le. intros t.
    refine (measurable_ext (preimage g (ray_e t) ⊔ complement A) _ _ _
              (measurable_join _ _ (measurable_ennreal_le g t) (measurable_compl _ mA))).
    - intros x u. strip_truncations. change (g x * indicator A x ≤ inl t).
      destruct u as [u | u].
      + destruct (LEM (A x) _) as [a | a].
        * rewrite (indicator_in A x a), ennreal_mult_one_r. exact u.
        * rewrite (indicator_out A x a), ennreal_mult_zero_r. exact (zero_le _).
      + rewrite (indicator_out A x u), ennreal_mult_zero_r. exact (zero_le _).
    - intros x u. change (g x * indicator A x ≤ inl t) in u. apply tr.
      destruct (LEM (A x) _) as [a | a].
      + left. rewrite (indicator_in A x a), ennreal_mult_one_r in u. exact u.
      + right. exact a.
  Qed.

  Lemma lintegral_set_lower `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} (mu : (X -> HProp) -> ennreal)
      (g : X -> ennreal) (B : X -> HProp) (mB : is_measurable B)
    (c : nonneg_real) (p : forall x, B x -> inl c ≤ g x)
    : inl c * mu B ≤ lintegral mu (fun x => g x * indicator B x).
  Proof.
    assert (hv : forall x, srep_value ((c, B) :: nil) x ≤ g x * indicator B x).
    { intros x. cbn [srep_value]. rewrite ennreal_plus_zero_r.
      destruct (LEM (B x) _) as [b | b].
      - rewrite (indicator_in B x b), !ennreal_mult_one_r. exact (p x b).
      - rewrite (indicator_out B x b), !ennreal_mult_zero_r. exact (reflexivity _). }
    refine (transitivity _ (le_lintegral mu _ ((c, B) :: nil) (mB, tt) hv)).
    unfold srep_integral. cbn [srep_integral_on]. rewrite ennreal_plus_zero_r.
    rewrite (emeasure_ext mu (B ⊓ ⊤) B (fun x w => fst w) (fun x b => (b, tt))).
    exact (reflexivity _).
  Qed.

  Lemma lintegral_set_upper `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu}
      (h : X -> ennreal) (B : X -> HProp) (mB : is_measurable B)
    (c : nonneg_real) (p : forall x, B x -> h x ≤ inl c)
    : lintegral mu (fun x => h x * indicator B x) ≤ inl c * mu B.
  Proof.
    rewrite <- (lintegral_indicator mu c B mB). apply lintegral_mono. intros x.
    cbn [srep_value]. rewrite ennreal_plus_zero_r.
    destruct (LEM (B x) _) as [b | b].
    - rewrite (indicator_in B x b), !ennreal_mult_one_r. exact (p x b).
    - rewrite (indicator_out B x b), !ennreal_mult_zero_r. exact (reflexivity _).
  Qed.

  (** * 2. Comparison by the integrals over the sets of [G] *)

  Definition grid_nn `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) : nonneg_real := (grid_level i; grid_level_nonneg i).

  Example grid_nn_val `{lem : ExcludedMiddle} `{ua : Univalence}
      (i : nat) : (grid_nn i).1 = grid_level i := idpath.

  Lemma shift_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (i j : nat) : 0 ≤ grid_level i + / INR (S j).
  Proof.
    pose proof (grid_level_nonneg i). pose proof (Rinv_pos _ (INR_S_pos j)). linarith.
  Qed.

  Definition shift_nn `{lem : ExcludedMiddle} `{ua : Univalence}
      (i j : nat) : nonneg_real := (grid_level i + / INR (S j); shift_nonneg i j).

  Example shift_nn_val `{lem : ExcludedMiddle} `{ua : Univalence}
      (i j : nat) : (shift_nn i j).1 = grid_level i + / INR (S j) := idpath.

  (** The sets [{h ≤ c} ∩ {g > c + 1/(j+1)}] for the grid levels [c]. *)
  Definition cmp_set `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (g h : X -> ennreal) (i j : nat) : X -> HProp
    := preimage h (ray_e (grid_nn i)) ⊓ level_above g (inl (shift_nn i j)).

  Example cmp_set_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (g h : X -> ennreal) (i j : nat) (x : X)
    : cmp_set g h i j x = (preimage h (ray_e (grid_nn i)) ⊓ level_above g (inl (shift_nn i j))) x
    := idpath.

  Lemma cmp_set_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G)
      (g h : X -> ennreal) (mg : @IsMeasurableMap X ennreal G _ g)
    (mh : @IsMeasurableMap X ennreal G _ h) (i j : nat) : G (cmp_set g h i j).
  Proof.
    exact (@measurable_meet X G sG _ _ _ _ (measurable_ennreal_le (H := G) h _)
             (measurable_level_above (H := G) g _)).
  Qed.

  Lemma null_cmp_set `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty)
      (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      (g h : X -> ennreal) (mg : @IsMeasurableMap X ennreal G _ g)
    (mh : @IsMeasurableMap X ennreal G _ h)
    (p : forall A, G A -> lintegral mu (fun x => g x * indicator A x)
                          ≤ lintegral mu (fun x => h x * indicator A x))
    (i j : nat) : mu (cmp_set g h i j) = 0.
  Proof.
    pose (B := cmp_set g h i j). pose proof (cmp_set_sub G sG g h mg mh i j) as gB.
    pose proof (lintegral_set_lower mu g B (sub B gB) (shift_nn i j)
                  (fun x b => ennreal_not_le _ _ (snd b))) as lo.
    pose proof (lintegral_set_upper mu h B (sub B gB) (grid_nn i) (fun x b => fst b)) as up.
    pose proof (transitivity lo (transitivity (p B gB) up)) as le.
    pose proof (hfin B) as fB. change (mu B = 0). revert le fB. destruct (mu B) as [b | []].
    - intros le _. apply (ennreal_mult_pos_zero (inv_succ j) (Rinv_pos _ (INR_S_pos j))).
      change ((grid_level i + / INR (S j)) * b.1 ≤ grid_level i * b.1) in le.
      change (/ INR (S j) * b.1 ≤ 0).
      assert (e : (grid_level i + / INR (S j)) * b.1 = grid_level i * b.1 + / INR (S j) * b.1)
        by cring_paths.
      rewrite e in le. linarith.
    - intros _ fB. destruct (fB idpath).
  Qed.

  Lemma cmp_cover `{lem : ExcludedMiddle} `{ua : Univalence} (a b : ennreal) (n : ~ (a ≤ b))
    : merely {i : nat & {j : nat & (b ≤ inl (grid_nn i)) * ~ (a ≤ inl (shift_nn i j))}}%type.
  Proof.
    destruct b as [t | []]; [| destruct (n (le_infty _))].
    assert (hs : {s : R & (t.1 < s) * forall c : nonneg_real, c.1 < s -> ~ (a ≤ inl c)}%type).
    { destruct a as [s | []].
      - refine (s.1; (_, fun c hc l => Rlt_not_le _ _ hc l)).
        destruct (Rle_lt_dec s.1 t.1) as [l | l]; [destruct (n l) | exact l].
      - refine (t.1 + 1; (_, fun c _ e => e)). pose proof Rlt_0_1. linarith. }
    destruct hs as [s [ts hs]].
    assert (m : t.1 < (t.1 + s) / 2) by linarith.
    pose proof (grid_point_between _ _ m) as gp. strip_truncations. destruct gp as [i [gi gm]].
    assert (d : 0 < (s - t.1) / 2) by linarith.
    pose proof (archimedes_inv _ d) as ar. strip_truncations. destruct ar as [j hj].
    refine (tr (i; (j; (_, hs _ _)))).
    - change (t.1 ≤ grid_level i). exact (Rle_trans _ _ _ (Rlt_le_incl _ _ gi) (Rmax_r _ _)).
    - change (grid_level i + / INR (S j) < s).
      assert (gl : grid_level i < (t.1 + s) / 2).
      { apply Rmax_lub_lt; [| exact gm]. assert (t0 : 0 ≤ t.1) by exact t.2. linarith. }
      linarith.
  Qed.

  Theorem ae_le_of_lsets `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty)
      (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      (g h : X -> ennreal) (mg : @IsMeasurableMap X ennreal G _ g)
    (mh : @IsMeasurableMap X ennreal G _ h)
    (p : forall A, G A -> lintegral mu (fun x => g x * indicator A x)
                          ≤ lintegral mu (fun x => h x * indicator A x))
    : ae mu (fun x => g x ≤ h x).
  Proof.
    pose proof (fun i => ae_countable mu (fun j x => ~ cmp_set g h i j x)
                  (fun j => Build_ae mu (cmp_set g h i j) (sub _ (cmp_set_sub G sG g h mg mh i j))
                              (null_cmp_set mu hfin G sG sub g h mg mh p i j) (fun x q => q))) as a.
    refine (ae_mono mu _ _ _ (ae_countable mu _ a)). intros x q.
    destruct (LEM (g x ≤ h x) _) as [l | n]; [exact l |].
    apply Empty_rec. pose proof (cmp_cover (g x) (h x) n) as c. strip_truncations.
    destruct c as [i [j [u v]]]. exact (q i j (u, v)).
  Qed.

  Theorem ae_eq_of_lsets `{lem : ExcludedMiddle} `{ua : Univalence}
      {X : Type} `{H : Measurable X} `{IsSigmaAlgebra0 : !IsSigmaAlgebra X}
      (mu : (X -> HProp) -> ennreal) `{IsMeasure0 : !IsMeasure mu} (hfin : forall U, mu U <> infty)
      (G : (X -> HProp) -> Type) (sG : @IsSigmaAlgebra X G) (sub : forall U, G U -> is_measurable U)
      (g h : X -> ennreal) (mg : @IsMeasurableMap X ennreal G _ g)
    (mh : @IsMeasurableMap X ennreal G _ h)
    (p : forall A, G A -> lintegral mu (fun x => g x * indicator A x)
                          = lintegral mu (fun x => h x * indicator A x))
    : ae mu (fun x => g x = h x).
  Proof.
    pose proof (ae_le_of_lsets mu hfin G sG sub g h mg mh (fun A gA => transport (fun s => _ ≤ s) (p A gA)
                                                     (reflexivity _))) as a.
    pose proof (ae_le_of_lsets mu hfin G sG sub h g mh mg (fun A gA => transport (fun s => s ≤ _) (p A gA)
                                                     (reflexivity _))) as b.
    refine (ae_mono mu _ _ _ (ae_and mu _ _ a b)). intros x [l l1].
    exact (antisymmetry (≤) _ _ l l1).
  Qed.

End ExtendedSets.
