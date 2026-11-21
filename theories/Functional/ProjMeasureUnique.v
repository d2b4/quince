(** Uniqueness of a projection-valued measure under commuting rays.
    Let [T] be self-adjoint and [E] a projection-valued measure
    ([IsProjMeasure]) with [⟨T v, v⟩ = ∫ λ dq_v(λ)] for every [v], the
    integrand read through [clamp 0 1], and with full mass on [[0, 1]].
    Then [T] commutes with every [E(B)] ([projmeasure_commute_T]): for
    [a = E(B) a] and [E(B) b = 0] the measures add, [q_{a+b} = q_a + q_b],
    so the cross term [⟨T a, b⟩] vanishes. On the range of [E((−∞, s])]
    the form of [T] is at most [s ‖u‖²], and on the kernel of
    [E((−∞, t])] at least [t ‖u‖²] ([projmeasure_range_le],
    [projmeasure_kernel_ge]). So for two such measures whose ray projections
    commute, the range of [E₁((−∞, s])] meets the kernel of
    [E₂((−∞, t])] only in [0] when [s < t] ([projmeasure_ray_cross]);
    their distribution functions then agree, and so do the measures
    and the projections ([projmeasure_unique_comm]).

    Original. This is a step towards van Neerven, Functional Analysis
    (arXiv 2112.11166v8), Proposition 9.14 (p. 315), read for this
    file, by another route: van Neerven compares the bounded Borel
    calculi of the two measures on polynomials and then uses the
    Stone–Weierstrass and Riesz uniqueness theorems; here there is no
    Borel calculus, and the comparison goes through the spectral
    subspaces of rays. Commuting rays are a hypothesis here.

    Contents:
    1. [T] commutes with the projections
    2. Disjoint spectral subspaces
    3. Uniqueness

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Monoid.
From Quince.Hierarchy Require Import Group.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Clamp.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.LinearAlgebra Require Import InnerProduct.
From Quince.Topology Require Import LinearFunctional.
From Quince.Analysis Require Import LimitOrder.
From Quince.Measure Require Import ExtendedSeries.
From Quince.Measure Require Import Measure.
From Quince.Measure Require Import FiniteMeasure.
From Quince.Measure Require Import MeasureMonotone.
From Quince.Measure Require Import MeasureUnique.
From Quince.Measure Require Import Integrable.
From Quince.Measure Require Import MeasurePlus.
From Quince.Measure Require Import MeasureAgree.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import DistributionFunction.
From Quince.Probability Require Import DistributionUnique.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import ProjMeasure.
From Quince.Functional Require Import ClampIntegral.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.


Section Commute.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T).

  Context (E : (R -> HProp) -> V -> V) `{!IsProjMeasure ip E}
    (hT : forall v, ip (T v) v = integral (fun U => of_real (ip (E U v) v)) (fun z => clamp 0 1 z)).

  Local Notation q v U := (ip (E U v) v).

  (** * 1. [T] commutes with the projections *)

  (** For [E(B) a = a] and [E(B) b = 0], [q_{a+b} = q_a + q_b]. *)
  Lemma projmeasure_mass_plus (B : R -> HProp) (mB : measurable_R B) (a b : V)
      (ha : E B a = a) (hb : E B b = 0) (U : R -> HProp) (mU : measurable_R U)
    : q (a + b) U = q a U + q b U.
  Proof.
    pose proof (projmeasure_hom ip E U mU).
    assert (c : ip (E U a) b = 0).
    { rewrite <- ha, (projmeasure_comm ip E U B mU mB a).
      rewrite (projmeasure_selfadjoint ip E B mB (E U a) b), hb. exact (inner_zero_r ip _). }
    rewrite (modulehom_plus (R := R) (E U)), (inner_plus_l ip), !(inner_plus_r ip).
    rewrite c, (projmeasure_selfadjoint ip E U mU b a), (inner_sym ip b (E U a)), c.
    cring_paths.
  Qed.

  (** The cross term vanishes: [⟨T a, b⟩ = 0]. *)
  Lemma projmeasure_cross (B : R -> HProp) (mB : measurable_R B) (a b : V)
      (ha : E B a = a) (hb : E B b = 0)
    : ip (T a) b = 0.
  Proof.
    pose proof measurable_clamp01.
    pose (mu := fun U => of_real (q a U)). pose (nu := fun U => of_real (q b U)).
    assert (agree : forall U, measurable_R U -> of_real (q (a + b) U) = measure_plus mu nu U).
    { intros U mU. unfold measure_plus, mu, nu.
      rewrite (projmeasure_mass_plus B mB a b ha hb U mU).
      exact (of_real_plus _ _ (measure_nonneg (mu := fun W => q a W) U mU)
               (measure_nonneg (mu := fun W => q b W) U mU)). }
    assert (i : IsIntegrable (fun U => of_real (q (a + b) U)) (fun z => clamp 0 1 z)).
    { refine (integrable_finite_bounded (fun U => q (a + b) U) _ 1 _). intros z.
      rewrite (Rabs_pos_eq _ (clamp_lo 0 1 z)). exact (clamp_hi 0 1 z ltac:(linarith)). }
    pose proof (integrable_agree _ _ agree (fun z => clamp 0 1 z)).
    pose proof (hT (a + b)) as e.
    rewrite (integral_agree _ _ agree), (integral_measure_plus mu nu _) in e.
    unfold mu, nu in e. rewrite <- (hT a), <- (hT b) in e.
    rewrite (modulehom_plus (R := R) T), (inner_plus_l ip), !(inner_plus_r ip) in e.
    rewrite (sT b a), (inner_sym ip b (T a)) in e. linarith.
  Qed.

  (** [T E(B) = E(B) T]. *)
  Theorem projmeasure_commute_T (B : R -> HProp) (mB : measurable_R B) (x : V)
    : T (E B x) = E B (T x).
  Proof.
    pose proof (projmeasure_hom ip E B mB).
    assert (key : forall a y, E B a = a -> ip (T a) y = ip (T a) (E B y)).
    { intros a y ha.
      assert (hb : E B (y - E B y) = 0).
      { rewrite (modulehom_minus (R := R) (E B)), (projmeasure_idem ip E B mB y).
        exact (group_inv_r (op := plus) _). }
      pose proof (projmeasure_cross B mB a (y - E B y) ha hb) as c.
      rewrite (inner_plus_r ip), (inner_neg_r ip) in c. linarith. }
    pose proof (projmeasure_idem ip E B mB) as idem.
    apply (inner_ext ip). intros y.
    rewrite (key (E B x) y (idem x)), (projmeasure_selfadjoint ip E B mB (T x) y), sT.
    rewrite (sT x (E B y)), (inner_sym ip x), (key (E B y) x (idem y)), (inner_sym ip (T (E B y))).
    reflexivity.
  Qed.

  (** * 2. Disjoint spectral subspaces *)

  (** On the range of [E((−∞, s])], [⟨T u, u⟩ ≤ s ‖u‖²]. *)
  Lemma projmeasure_range_le (s : R) (s0 : 0 ≤ s) (u : V) (hu : E (ray_le s) u = u)
    : ip (T u) u ≤ s * ip u u.
  Proof.
    rewrite hT, <- (projmeasure_mass_top ip E u).
    refine (clamp_integral_le (fun U => q u U) s s0 _).
    rewrite (measure_compl_ray (fun U => q u U) s), hu. cbn beta.
    rewrite (projmeasure_mass_top ip E u). cring_paths.
  Qed.

  (** On the kernel of [E((−∞, t])], [0 ≤ t ≤ 1], [t ‖u‖² ≤ ⟨T u, u⟩]. *)
  Lemma projmeasure_kernel_ge (t : R) (t0 : 0 ≤ t) (t1 : t ≤ 1) (u : V) (hu : E (ray_le t) u = 0)
    : t * ip u u ≤ ip (T u) u.
  Proof.
    rewrite hT, <- (projmeasure_mass_top ip E u).
    refine (clamp_integral_ge (fun U => q u U) t t0 t1 _).
    cbn beta. rewrite hu. exact (inner_zero_l ip u).
  Qed.

End Commute.

Section Cross.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsInnerProduct V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T).

  Context (E1 E2 : (R -> HProp) -> V -> V) `{!IsProjMeasure ip E1} `{!IsProjMeasure ip E2}
    (h1 : forall v, ip (T v) v = integral (fun U => of_real (ip (E1 U v) v)) (fun z => clamp 0 1 z))
    (h2 : forall v, ip (T v) v = integral (fun U => of_real (ip (E2 U v) v)) (fun z => clamp 0 1 z))
    (lo1 : forall s, s < 0 -> forall v, E1 (ray_le s) v = 0)
    (hi2 : forall v, E2 (ray_le 1) v = v).

  (** For [0 ≤ s < t ≤ 1], with [E₁((−∞, s])] and [E₂((−∞, t])]
      commuting, the range of the first meets the kernel of the second
      only in [0], so [q¹_v((−∞, s]) ≤ q²_v((−∞, t])]. *)
  Lemma projmeasure_ray_cross (s t : R) (s0 : 0 ≤ s) (st : s < t) (t1 : t ≤ 1)
      (c : forall x, E1 (ray_le s) (E2 (ray_le t) x) = E2 (ray_le t) (E1 (ray_le s) x)) (v : V)
    : ip (E1 (ray_le s) v) v ≤ ip (E2 (ray_le t) v) v.
  Proof.
    pose proof (borel_ray_le s) as ms. pose proof (borel_ray_le t) as mt.
    pose proof (projmeasure_hom ip E1 _ ms). pose proof (projmeasure_hom ip E2 _ mt).
    assert (z : forall w, E1 (ray_le s) (w - E2 (ray_le t) w) = 0).
    { intros w. set (u := E1 (ray_le s) (w - E2 (ray_le t) w)).
      assert (fu : E1 (ray_le s) u = u) by exact (projmeasure_idem ip E1 _ ms _).
      assert (gu : E2 (ray_le t) u = 0).
      { unfold u. rewrite <- c, (modulehom_minus (R := R) (E2 (ray_le t))), (projmeasure_idem ip E2 _ mt).
        rewrite (group_inv_r (op := plus)). exact (modulehom_zero (R := R) _). }
      pose proof (projmeasure_range_le ip T E1 h1 s s0 u fu) as a.
      pose proof (projmeasure_kernel_ge ip T E2 h2 t ltac:(linarith) t1 u gu) as b.
      pose proof (inner_self_nonneg ip u) as n.
      apply (inner_self_zero ip). apply Rle_antisym; [| exact n].
      destruct (Rle_lt_dec (ip u u) 0) as [l | p]; [exact l |].
      pose proof (Rmult_lt_0_compat (t - s) (ip u u) ltac:(linarith) p) as m.
      assert (e : (t - s) * ip u u = t * ip u u - s * ip u u) by cring_paths.
      rewrite e in m. linarith. }
    assert (fg : E1 (ray_le s) v = E1 (ray_le s) (E2 (ray_le t) v)).
    { apply (group_eq_of_op_inv (op := plus)). rewrite <- (modulehom_minus (R := R) (E1 (ray_le s))).
      exact (z v). }
    rewrite <- (projmeasure_sq ip E1 _ ms v), fg, (projmeasure_sq ip E1 _ ms (E2 (ray_le t) v)).
    rewrite <- (projmeasure_sq ip E2 _ mt v).
    exact (projmeasure_le ip E1 _ ms _).
  Qed.

  (** Hence [q¹_v((−∞, r]) ≤ q²_v((−∞, t])] for all [r < t], when the
      ray projections of [[0, 1)] commute. *)
  Lemma projmeasure_dist_le
      (c : forall s t, 0 ≤ s -> s < 1 -> 0 ≤ t -> t < 1 ->
           forall x, E1 (ray_le s) (E2 (ray_le t) x) = E2 (ray_le t) (E1 (ray_le s) x))
      (r t : R) (rt : r < t) (v : V)
    : ip (E1 (ray_le r) v) v ≤ ip (E2 (ray_le t) v) v.
  Proof.
    destruct (Rle_lt_dec 0 r) as [r0 | rn].
    - destruct (Rle_lt_dec 1 t) as [t1 | t1].
      + refine (Rle_trans _ _ _ (projmeasure_le ip E1 _ (borel_ray_le r) v) _).
        refine (Rle_trans _ (ip (E2 (ray_le 1) v) v) _ _ _); [rewrite (hi2 v); exact (Rle_refl _) |].
        exact (measure_mono (fun W => ip (E2 W v) v) _ _ (borel_ray_le 1) (borel_ray_le t)
                 (fun z l => Rle_trans _ _ _ l t1)).
      + refine (projmeasure_ray_cross r t r0 rt (Rlt_le_incl _ _ t1) _ v).
        exact (c r t r0 ltac:(linarith) ltac:(linarith) t1).
    - rewrite (lo1 r rn v), (inner_zero_l ip).
      exact (measure_nonneg (mu := fun W => ip (E2 W v) v) _ (borel_ray_le t)).
  Qed.

End Cross.

(** * 3. Uniqueness *)

(** Two projection-valued measures with full mass on [[0, 1]] and the
    same [∫ λ dP = T], whose ray projections over [[0, 1)] commute, are
    equal on the Borel sets. *)
Theorem projmeasure_unique_comm `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}
    {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R) `{!IsInnerProduct V ip}
    (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (E1 E2 : (R -> HProp) -> V -> V) `{!IsProjMeasure ip E1} `{!IsProjMeasure ip E2}
    (h1 : forall v, ip (T v) v = integral (fun U => of_real (ip (E1 U v) v)) (fun z => clamp 0 1 z))
    (h2 : forall v, ip (T v) v = integral (fun U => of_real (ip (E2 U v) v)) (fun z => clamp 0 1 z))
    (lo1 : forall s, s < 0 -> forall v, E1 (ray_le s) v = 0)
    (lo2 : forall s, s < 0 -> forall v, E2 (ray_le s) v = 0)
    (hi1 : forall v, E1 (ray_le 1) v = v) (hi2 : forall v, E2 (ray_le 1) v = v)
    (c : forall s t, 0 ≤ s -> s < 1 -> 0 ≤ t -> t < 1 ->
         forall x, E1 (ray_le s) (E2 (ray_le t) x) = E2 (ray_le t) (E1 (ray_le s) x))
    (U : R -> HProp) (mU : measurable_R U) (x : V)
  : E1 U x = E2 U x.
Proof.
  pose proof (fun s t s0 s1 t0 t1 x => (c t s t0 t1 s0 s1 x)^) as c'.
  assert (d : forall v r, ip (E1 (ray_le r) v) v = ip (E2 (ray_le r) v) v).
  { intros v r. apply Rle_antisym.
    - refine (Un_cv_ge_const _ _ _ (distribution_right_continuous (fun W => ip (E2 W v) v) r) _).
      intros n. pose proof (Rinv_pos _ (INR_S_pos n)).
      exact (projmeasure_dist_le ip T E1 E2 h1 h2 lo1 hi2 c r (r + / INR (S n)) ltac:(linarith) v).
    - refine (Un_cv_ge_const _ _ _ (distribution_right_continuous (fun W => ip (E1 W v) v) r) _).
      intros n. pose proof (Rinv_pos _ (INR_S_pos n)).
      exact (projmeasure_dist_le ip T E2 E1 h2 h1 lo2 hi1 c' r (r + / INR (S n)) ltac:(linarith) v). }
  assert (m : forall v, ip (E1 U v) v = ip (E2 U v) v).
  { intros v.
    refine (measure_unique_choice (fun W => ip (E1 W v) v) (fun W => ip (E2 W v) v)
              is_ray borel_is_ray _ _ U (generated_ray_borel U mU)).
    - intros W [r p]. rewrite p. exact (d v r).
    - exact (projmeasure_mass_top ip E1 v @ (projmeasure_mass_top ip E2 v)^). }
  apply (inner_ext ip). intros y.
  rewrite (projmeasure_polar ip E1 U mU), (projmeasure_polar ip E2 U mU), !m. reflexivity.
Qed.
