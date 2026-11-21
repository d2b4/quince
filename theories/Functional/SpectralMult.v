(** Multiplicativity of the spectral operators of a self-adjoint
    operator. For [T] self-adjoint with [0 ≤ T ≤ I] on a real Hilbert
    space and Borel sets [A], [B], [P(A ∩ B) = P(A) P(B)]
    ([spec_op_mult]), so each [P(B)] is idempotent ([spec_op_idem]) and,
    being self-adjoint, an orthogonal projection, and the [P(B)]
    commute ([spec_op_comm]). The route: [P((−∞, t])] for
    [0 ≤ t < 1] is the weak limit of [r_n(T)] for the ramps [r_n] from
    [t] down to [0] at [t + 1/(n+1)] ([cfc_ray_ramp]), so it absorbs
    any [f(T)] with [f = 1] up to some [c > t] ([spec_form_ray_absorb]),
    by the multiplicativity of the continuous calculus. This gives
    [P((−∞, s]) P((−∞, t]) = P((−∞, min(s, t)])], first for [s < t] and
    then, by right continuity, for [s = t] ([spec_form_ray_ray]). The
    π-λ theorem on the rays ([spec_form_ext_ray]) extends it to Borel
    sets, once in each set ([spec_form_mult_ray], [spec_form_mult]).

    Original. This is the step of van Neerven, Functional Analysis
    (arXiv 2112.11166v8), proof of Theorem 9.16, p. 319, read for this
    file: [P_B² = P_B], so [P_B] is a projection, orthogonal by
    self-adjointness. The differences: a real Hilbert space,
    [0 ≤ T ≤ I] and the Borel sets of [R] in place of a normal [T] and
    those of [σ(T)]; and the route. Van Neerven derives
    [P_B² = 1_B(T) 1_B(T) = P_B] from the multiplicativity of the
    bounded Borel calculus, (9.5) and (9.6) on p. 318, which integrate
    bounded Borel functions against [P_{x,y}]. This file uses only the
    values [P_{x,y}(U)]: the identity is proved on rays from the
    continuous calculus and extended by the π-λ theorem, and (9.5) and
    (9.6) are not stated.

    Contents:
    1. Rays
    2. Products of rays
    3. Borel sets
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Operations.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import Lattice.
From Quince.Hierarchy Require Import BoundedLattice.
From Quince.Hierarchy Require Import Subsets.
From Quince.Hierarchy Require Import Projective.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Hierarchy Require Import CFieldTactic.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Order.
From Quince.Reals Require Import Inequalities.
From Quince.Reals Require Import MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module.
From Quince.Algebra Require Import ModuleHom.
From Quince.Topology Require Import Hilbert.
From Quince.Topology Require Import LinearFunctional.
From Quince.Analysis Require Import Sequences.
From Quince.Analysis Require Import LimitAlgebra.
From Quince.Analysis Require Import LimitOrder.
From Quince.Analysis Require Import ExtremeValue.
From Quince.Measure Require Import SigmaAlgebra.
From Quince.Measure Require Import FiniteMeasure.
From Quince.Measure Require Import MeasureUnique.
From Quince.Measure Require Import Borel.
From Quince.Probability Require Import DistributionFunction.
From Quince.Probability Require Import DistributionUnique.
From Quince.Probability Require Import Ramp.
From Quince.Functional Require Import SelfAdjoint.
From Quince.Functional Require Import PositiveOperator.
From Quince.Functional Require Import ContinuousCalculus.
From Quince.Functional Require Import ContinuousCalculusMult.
From Quince.Functional Require Import PositiveFunctional.
From Quince.Functional Require Import SpectralMeasure.
From Quince.Functional Require Import RampRep.
From Quince.Functional Require Import SpectralMass.
From Quince.Functional Require Import SpectralForm.
From Quince.Functional Require Import SpectralAdditive.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section Spectral.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  Context `{HasTrChoice 0 nat}.

  Local Notation fT := (cfc ip T sT h0 h1).
  Local Notation Q := (spec_fun ip T sT h0 h1).
  Local Notation mass := (spec_mass ip T sT h0 h1).
  Local Notation form := (spec_form ip T sT h0 h1).
  Local Notation P := (spec_op ip T sT h0 h1).

  (** * 1. Rays *)

  (** The ramps from [t] down to [0] at [min(t + 1/(n+1), c)]. *)
  Definition ray_ramp (t c : R) (n : nat) : R -> R := ramp t (Rmin (t + / INR (S n)) c).

  (** [⟨f(T) x, y⟩] by polarisation of [v ↦ ⟨f(T) v, v⟩]. *)
  Lemma cfc_polar (f : R -> R) (hf : continuous_on f 0 1) (x y : V)
    : ip (fT f hf x) y = (Q (x + y) f - Q (x - y) f) / 4.
  Proof.
    rewrite (spec_fun_plus ip T sT h0 h1 f hf x y), (spec_fun_plus ip T sT h0 h1 f hf x (- y)).
    rewrite (spec_fun_neg ip T sT h0 h1 f hf y), (spec_fun_cross_neg ip T sT h0 h1 f hf x y).
    cfield_paths. intros e. pose proof (Rle_of_eq _ _ e). linarith.
  Qed.

  Section Ray.

  Context (t c : R) (t0 : 0 ≤ t) (tc : t < c) (c1 : c ≤ 1).

  Lemma ray_ramp_end (n : nat) : (t < Rmin (t + / INR (S n)) c) * (Rmin (t + / INR (S n)) c ≤ c).
  Proof.
    pose proof (Rinv_pos _ (INR_S_pos n)) as hn. split.
    - refine (Rmin_case (fun y => t < y) _ _ _ _); cbn; linarith.
    - exact (Rmin_r _ _).
  Qed.

  (** On the diagonal, [⟨r_n(T) v, v⟩ → q_v((−∞, t])]. *)
  Lemma spec_fun_ray_ramp (v : V)
    : Un_cv (fun n => Q v (ray_ramp t c n)) (mass v (ray_le t)).
  Proof.
    refine (Un_cv_squeeze (fun _ => mass v (ray_le t)) _
              (fun n => distribution_function (mass v) (t + / INR (S n))) _
              (Un_cv_const _) (distribution_right_continuous (mass v) t) _ _).
    - intros n. destruct (ray_ramp_end n) as [l r].
      exact (fst (ramprep_squeeze (mass v) (Q v) t _ t0 l (Rle_trans _ _ _ r c1))).
    - intros n. destruct (ray_ramp_end n) as [l r].
      refine (Rle_trans _ _ _ (snd (ramprep_squeeze (mass v) (Q v) t _ t0 l (Rle_trans _ _ _ r c1))) _).
      exact (distribution_mono (mass v) _ _ (Rmin_l _ _)).
  Qed.

  (** [⟨r_n(T) x, y⟩ → ⟨P((−∞, t]) x, y⟩]: the projection of a ray is
      the weak limit of the ramps. *)
  Theorem cfc_ray_ramp (x y : V)
    : Un_cv (fun n => ip (fT (ray_ramp t c n) (continuous_on_ramp _ _) x) y) (form (ray_le t) x y).
  Proof.
    pose proof (CV_scal (/ 4) _ _ (CV_minus _ _ _ _ (spec_fun_ray_ramp (x + y)) (spec_fun_ray_ramp (x - y)))) as l.
    assert (e : form (ray_le t) x y = / 4 * (mass (x + y) (ray_le t) - mass (x - y) (ray_le t)))
      by (unfold spec_form; cring_paths).
    rewrite e. refine (Un_cv_ext _ _ _ (fun n => _) l). cbn beta.
    rewrite cfc_polar. cring_paths.
  Qed.

  (** A ramp of the sequence times a function equal to [1] up to [c] is
      the ramp. *)
  Lemma ray_ramp_mult (f : R -> R) (hf1 : forall z, z ≤ c -> f z = 1) (n : nat)
    : (fun z => ray_ramp t c n z * f z) = ray_ramp t c n.
  Proof.
    destruct (ray_ramp_end n) as [l r]. apply path_forall. intros z. unfold ray_ramp.
    destruct (Rle_lt_dec z (Rmin (t + / INR (S n)) c)) as [zb | bz].
    - rewrite (hf1 z (Rle_trans _ _ _ zb r)). cring_paths.
    - rewrite (ramp_right _ _ l z (Rlt_le_incl _ _ bz)). cring_paths.
  Qed.

  (** [P((−∞, t]) f(T) = P((−∞, t])] when [f = 1] up to [c > t]. *)
  Theorem spec_form_ray_absorb (f : R -> R) (hf : continuous_on f 0 1)
      (hf1 : forall z, z ≤ c -> f z = 1) (x y : V)
    : form (ray_le t) (fT f hf x) y = form (ray_le t) x y.
  Proof.
    refine (UL_sequence _ _ _ (cfc_ray_ramp (fT f hf x) y) _).
    refine (Un_cv_ext _ _ _ (fun n => _) (cfc_ray_ramp x y)). cbn beta.
    pose proof (ray_ramp_mult f hf1 n) as p.
    pose (hm := transport (fun g => continuous_on g 0 1) p^ (continuous_on_ramp t (Rmin (t + / INR (S n)) c))).
    rewrite <- (cfc_mult ip T sT h0 h1 _ f _ hf hm x).
    exact (ap (fun w => ip w y) (cfc_path ip T sT h0 h1 _ _ p^ _ hm x)).
  Qed.

  End Ray.

  (** * 2. Products of rays *)

  Local Notation Pr t := (P (ray_le t) (borel_ray_le t)).

  Lemma spec_form_ray_below (s : R) (s0 : s < 0) (x y : V) : form (ray_le s) x y = 0.
  Proof.
    pose proof (ramprep_below (mass (x + y)) (Q (x + y)) s s0) as a.
    pose proof (ramprep_below (mass (x - y)) (Q (x - y)) s s0) as b.
    unfold distribution_function in a, b. unfold spec_form. rewrite a, b. cring_paths.
  Qed.

  Lemma spec_form_ray_above (t : R) (t1 : 1 ≤ t) (x y : V) : form (ray_le t) x y = ip x y.
  Proof.
    assert (e : forall v, mass v (ray_le t) = mass v ⊤).
    { intros v. apply Rle_antisym.
      - exact (ramprep_le_top (mass v) (Q v) _ (borel_ray_le t)).
      - rewrite <- (ramprep_one (mass v) (Q v)). exact (distribution_mono (mass v) _ _ t1). }
    rewrite <- (spec_form_top ip T sT h0 h1 x y). unfold spec_form. rewrite !e. reflexivity.
  Qed.

  Lemma spec_op_ray_above (t : R) (t1 : 1 ≤ t) (x : V) : Pr t x = x.
  Proof.
    apply (inner_ext ip). intros y. rewrite (spec_op_spec ip T sT h0 h1).
    exact (spec_form_ray_above t t1 x y).
  Qed.

  (** [⟨P(B) P(A) x, y⟩ = ⟨P(A) x, P(B) y⟩]. *)
  Lemma spec_form_op_swap (A B : R -> HProp) (mA : measurable_R A) (mB : measurable_R B) (x y : V)
    : form B (P A mA x) y = form A x (P B mB y).
  Proof.
    rewrite <- (spec_op_spec ip T sT h0 h1 B mB), (selfadjoint_spec_op ip T sT h0 h1 B mB).
    exact (spec_op_spec ip T sT h0 h1 A mA _ _).
  Qed.

  (** Right continuity: [⟨P((−∞, t + 1/(n+1)]) a, b⟩ → ⟨P((−∞, t]) a, b⟩]. *)
  Lemma spec_form_ray_right (t : R) (a b : V)
    : Un_cv (fun n => form (ray_le (t + / INR (S n))) a b) (form (ray_le t) a b).
  Proof.
    pose proof (CV_scal (/ 4) _ _ (CV_minus _ _ _ _ (distribution_right_continuous (mass (a + b)) t)
                                    (distribution_right_continuous (mass (a - b)) t))) as l.
    assert (e : form (ray_le t) a b = / 4 * (mass (a + b) (ray_le t) - mass (a - b) (ray_le t)))
      by (unfold spec_form; cring_paths).
    rewrite e. refine (Un_cv_ext _ _ _ (fun n => _) l). cbn beta.
    unfold spec_form, distribution_function. cring_paths.
  Qed.

  (** [P((−∞, s]) P((−∞, t]) = P((−∞, s])] for [s < t]. *)
  Theorem spec_form_ray_lt (s t : R) (st : s < t) (x y : V)
    : form (ray_le s) (Pr t x) y = form (ray_le s) x y.
  Proof.
    destruct (Rle_lt_dec 0 s) as [s0 | s0];
      [| rewrite !(spec_form_ray_below s s0); reflexivity].
    destruct (Rle_lt_dec 1 t) as [t1 | t1].
    { rewrite (spec_op_ray_above t t1 x). reflexivity. }
    rewrite (spec_form_op_swap (ray_le t) (ray_le s) (borel_ray_le t) (borel_ray_le s)).
    assert (t0 : 0 ≤ t) by linarith.
    refine (UL_sequence _ _ _ (cfc_ray_ramp t 1 t0 t1 (Rle_refl 1) x (Pr s y)) _).
    refine (Un_cv_ext _ _ _ (fun n => _) (Un_cv_const (form (ray_le s) x y))). cbn beta.
    rewrite <- (selfadjoint_spec_op ip T sT h0 h1 _ (borel_ray_le s)), (spec_op_spec ip T sT h0 h1).
    refine (spec_form_ray_absorb s t s0 st (Rlt_le_incl _ _ t1) _ _ _ x y)^.
    intros z zt. exact (ramp_left t _ (fst (ray_ramp_end t 1 t0 t1 (Rle_refl 1) n)) z zt).
  Qed.

  (** [P((−∞, t])² = P((−∞, t])], from the case [s < t] and right
      continuity. *)
  Theorem spec_form_ray_self (t : R) (x y : V)
    : form (ray_le t) (Pr t x) y = form (ray_le t) x y.
  Proof.
    rewrite (spec_form_op_swap (ray_le t) (ray_le t) (borel_ray_le t) (borel_ray_le t)).
    refine (UL_sequence _ _ _ (spec_form_ray_right t x (Pr t y)) _).
    refine (Un_cv_ext _ _ _ (fun n => _) (Un_cv_const (form (ray_le t) x y))). cbn beta.
    pose proof (Rinv_pos _ (INR_S_pos n)) as hn.
    rewrite <- (spec_form_op_swap (ray_le (t + / INR (S n))) (ray_le t) (borel_ray_le _) (borel_ray_le t)).
    assert (lt : t < t + / INR (S n)) by linarith.
    exact (spec_form_ray_lt t _ lt x y)^.
  Qed.

  Theorem spec_form_ray_ray (s t : R) (x y : V)
    : form (ray_le s) (Pr t x) y = form (ray_le s ⊓ ray_le t) x y.
  Proof.
    destruct (Rle_lt_dec s t) as [st | ts].
    - assert (p : ray_le s ⊓ ray_le t = ray_le s).
      { apply path_subset; [exact (subset_meet_l _ _) |].
        intros z zs. exact (zs, Rle_trans _ _ _ zs st). }
      rewrite p. destruct (Rle_lt_dec t s) as [ts | st'].
      + destruct (Rle_antisym _ _ st ts). exact (spec_form_ray_self s x y).
      + exact (spec_form_ray_lt s t st' x y).
    - assert (p : ray_le s ⊓ ray_le t = ray_le t).
      { apply path_subset; [exact (subset_meet_r _ _) |].
        intros z zt. exact (Rle_trans _ _ _ zt (Rlt_le_incl _ _ ts), zt). }
      rewrite p, (spec_form_op_swap (ray_le t) (ray_le s) _ (borel_ray_le s)).
      rewrite (spec_form_sym ip T sT h0 h1 _ (borel_ray_le t)), (spec_form_ray_lt t s ts y x).
      exact (spec_form_sym ip T sT h0 h1 _ (borel_ray_le t) y x).
  Qed.

  (** * 3. Borel sets *)

  (** Two forms, one restricted to [W], that agree on the rays and on
      the whole line agree on every Borel set: the π-λ theorem applied
      to the sums of finite measures on both sides. *)
  Lemma spec_form_ext_ray (W : R -> HProp) (mW : measurable_R W) (a b c d : V)
      (hr : forall s, form (ray_le s) a b = form (ray_le s ⊓ W) c d)
      (ht : form ⊤ a b = form (⊤ ⊓ W) c d)
      (U : R -> HProp) (mU : measurable_R U)
    : form U a b = form (U ⊓ W) c d.
  Proof.
    pose (mu := fun U => mass (a + b) U + mass (c - d) (U ⊓ W)).
    pose (nu := fun U => mass (a - b) U + mass (c + d) (U ⊓ W)).
    assert (fmu : IsFiniteMeasure mu).
    { pose proof (isfinitemeasure_restrict W mW (mass (c - d))). exact (isfinitemeasure_plus _ _). }
    assert (fnu : IsFiniteMeasure nu).
    { pose proof (isfinitemeasure_restrict W mW (mass (c + d))). exact (isfinitemeasure_plus _ _). }
    assert (hc : forall S, is_ray S -> mu S = nu S).
    { intros S [s p]. rewrite p. specialize (hr s). unfold spec_form in hr. unfold mu, nu. linarith. }
    assert (htop : mu ⊤ = nu ⊤) by (unfold spec_form in ht; unfold mu, nu; linarith).
    pose proof (measure_unique_choice mu nu is_ray borel_is_ray hc htop U (generated_ray_borel U mU)) as e.
    unfold mu, nu in e. unfold spec_form. linarith.
  Qed.

  (** [P(A) P((−∞, t]) = P(A ∩ (−∞, t])]. *)
  Lemma spec_form_mult_ray (t : R) (A : R -> HProp) (mA : measurable_R A) (x y : V)
    : form A (Pr t x) y = form (A ⊓ ray_le t) x y.
  Proof.
    refine (spec_form_ext_ray (ray_le t) (borel_ray_le t) _ _ _ _ (fun s => spec_form_ray_ray s t x y) _ A mA).
    rewrite (spec_form_top ip T sT h0 h1), (spec_op_spec ip T sT h0 h1), meet_top_l. reflexivity.
  Qed.

  (** [⟨P(A) P(B) x, y⟩ = ⟨P(A ∩ B) x, y⟩]. *)
  Theorem spec_form_mult (A B : R -> HProp) (mA : measurable_R A) (mB : measurable_R B) (x y : V)
    : form A (P B mB x) y = form (A ⊓ B) x y.
  Proof.
    refine (spec_form_ext_ray B mB _ _ _ _ _ _ A mA).
    - intros s. rewrite (spec_form_op_swap B (ray_le s) mB (borel_ray_le s)).
      rewrite (spec_form_sym ip T sT h0 h1 B mB), (spec_form_mult_ray s B mB y x), (meet_comm B).
      exact (spec_form_sym ip T sT h0 h1 _ (measurable_meet _ _ (borel_ray_le s) mB) y x).
    - rewrite (spec_form_top ip T sT h0 h1), (spec_op_spec ip T sT h0 h1), meet_top_l. reflexivity.
  Qed.

  (** Multiplicativity: [P(A ∩ B) = P(A) P(B)]. *)
  Theorem spec_op_mult (A B : R -> HProp) (mA : measurable_R A) (mB : measurable_R B) (x : V)
    : P (A ⊓ B) (measurable_meet A B mA mB) x = P A mA (P B mB x).
  Proof.
    apply (inner_ext ip). intros y. rewrite !(spec_op_spec ip T sT h0 h1).
    exact (spec_form_mult A B mA mB x y)^.
  Qed.

  (** Each [P(B)] is idempotent; with [selfadjoint_spec_op] it is an
      orthogonal projection. *)
  Corollary spec_op_idem (B : R -> HProp) (mB : measurable_R B) (x : V)
    : P B mB (P B mB x) = P B mB x.
  Proof.
    apply (inner_ext ip). intros y. rewrite !(spec_op_spec ip T sT h0 h1).
    rewrite (spec_form_mult B B mB mB x y), meet_idem. reflexivity.
  Qed.

  (** The projections commute. *)
  Corollary spec_op_comm (A B : R -> HProp) (mA : measurable_R A) (mB : measurable_R B) (x : V)
    : P A mA (P B mB x) = P B mB (P A mA x).
  Proof.
    apply (inner_ext ip). intros y. rewrite !(spec_op_spec ip T sT h0 h1).
    rewrite (spec_form_mult A B mA mB x y), (spec_form_mult B A mB mA x y), meet_comm. reflexivity.
  Qed.

End Spectral.

(** * 4. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} `{HasTrChoice 0 nat}.

  Context {V : Type} `{Plus V, Zero V, Neg V, Scalar R V} (ip : V -> V -> R)
    `{!IsHilbert V ip}.

  Context (T : V -> V) `{!IsModuleHom (R := R) T} (sT : IsSelfAdjoint ip T)
    (h0 : IsPositiveOp ip T) (h1 : IsPositiveOp ip (fun w => w - T w)).

  Local Notation P := (spec_op ip T sT h0 h1).

  (** The ramps toward [(−∞, 0]] take the value [1] at [0]. *)
  Example ray_ramp_zero (n : nat) : ray_ramp 0 1 n 0 = 1
    := ramp_left 0 _ (fst (ray_ramp_end 0 1 (Rle_refl 0) Rlt_0_1 (Rle_refl 1) n)) 0 (Rle_refl 0).

  (** Disjoint Borel sets have orthogonal ranges. *)
  Example spec_op_orthogonal (A B : R -> HProp) (mA : measurable_R A) (mB : measurable_R B)
      (d : A ⊓ B = ⊥) (x y : V)
    : ip (P A mA x) (P B mB y) = 0.
  Proof.
    rewrite <- (selfadjoint_spec_op ip T sT h0 h1 B mB), (spec_op_spec ip T sT h0 h1).
    rewrite (spec_form_mult ip T sT h0 h1 B A mB mA), meet_comm, d.
    exact (spec_form_bot ip T sT h0 h1 x y).
  Qed.

  (** [‖P(B) x‖² = q_x(B)]. *)
  Example spec_op_norm_sq (B : R -> HProp) (mB : measurable_R B) (x : V)
    : ip (P B mB x) (P B mB x) = spec_mass ip T sT h0 h1 x B.
  Proof.
    rewrite <- (selfadjoint_spec_op ip T sT h0 h1 B mB), (spec_op_idem ip T sT h0 h1).
    exact (spec_op_diag ip T sT h0 h1 B mB x).
  Qed.

End Examples.
