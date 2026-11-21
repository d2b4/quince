(** The limit of the damped identity: [∫ |f̂(t)|² G(t / (n + 1)) dt] tends to
    [∫ (Re f)² + ∫ (Im f)²] ([plancherel_damped_cv]), by [Fourier/PlancherelDamped] and GaussL2's
    [pairing_cv] at the Gaussian. The smoothing is an average of translates ([smooth_re_average],
    [smooth_im_average]). Most lemmas take their own levels, and the average stays abstract, because
    the levels of the smoothing and of the pairing cannot be merged (pitfalls.md, Universes).

    Original, the second step of [Fourier/Plancherel].

    Contents:
    1. The limit

    Layer: Fourier.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences LimitAlgebra Continuity Complex ComplexModulus.
From Quince.Measure Require Import MeasurableMap Borel ExtendedReal ExtendedArith ExtendedSeries
  Measure MeasurableReal Integral Integrable IntegralLinear LpIntegrable LebesgueBorel
  ComplexIntegral ShearedPlane.
From Quince.Fourier Require Import Transform Gaussian GaussKernel GaussApprox GaussL2
  PlancherelDamped Inversion.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

Section PlancherelLimit.

  Local Notation en n := (/ INR (S n)).

  (** * 1. The limit *)

  (** The sum of two limits of integrals, with every function abstract, so that each hypothesis can
      sit at its own universe levels (pitfalls.md, Universes). *)
  Local Lemma sum_limit `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (u v : nat -> R -> R) (k : nat -> R) (A B : R)
    (iu : forall n, IsIntegrable lebesgue (u n)) (iv : forall n, IsIntegrable lebesgue (v n))
    (hk : forall n, k n = integral lebesgue (fun x => u n x + v n x))
    (cu : Un_cv (fun n => integral lebesgue (u n)) A)
    (cv : Un_cv (fun n => integral lebesgue (v n)) B)
    : Un_cv k (A + B).
  Proof.
    refine (transport (fun z => Un_cv z _) (path_forall _ _ (fun n => _)) (CV_plus _ _ _ _ cu cv)).
    rewrite hk. pose proof (iu n). pose proof (iv n).
    exact (integral_plus lebesgue (u n) (v n))^.
  Qed.


  (** A smoothing integral at two universe levels, by a third above both. *)
  Local Lemma kernel_relevel `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch1 : HasTrChoice 0 nat} `{ch2 : HasTrChoice 0 nat} (w : R -> R)
    (m1 m2 : IsMeasurableMap w) (e x : R) (he : 0 < e)
    : integral lebesgue (fun s => w s * gauss_kernel e (x - s))
      = integral lebesgue (fun s => w s * gauss_kernel e (x - s)).
  Proof.
    pose proof (measurable_kernel_at e x he (HasTrChoice0 := ch1)) as k1.
    pose proof (measurable_kernel_at e x he (HasTrChoice0 := ch2)) as k2.
    exact (integral_relevel (HasTrChoice0 := ch1) _
             (measurable_real_mult w _ (IsMeasurableMap0 := m1) (IsMeasurableMap1 := k1))
           @ (integral_relevel (HasTrChoice0 := ch2) _
                (measurable_real_mult w _ (IsMeasurableMap0 := m2) (IsMeasurableMap1 := k2)))^).
  Qed.

  (** The smoothing as an average of translates. *)
  Local Lemma smooth_re_average `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch1 : HasTrChoice 0 nat} `{ch2 : HasTrChoice 0 nat}
    `{ch3 : HasTrChoice 0 nat} (f : R -> C) (m1 m2 m3 : IsMeasurableMap (fun s => Re (f s)))
    (e x : R) (he : 0 < e)
    : Re (gauss_smooth f e x) = integral lebesgue (fun u => Re (f (x - e * u)) * gaussian u).
  Proof.
    exact (gauss_smooth_re f e x
           @ kernel_relevel (ch1 := ch1) (ch2 := ch2) (fun s => Re (f s)) m1 m2 e x he
           @ integral_kernel_shift (HasTrChoice0 := ch3) (IsMeasurableMap0 := m3)
               (fun s => Re (f s)) e x he).
  Qed.

  Local Lemma smooth_im_average `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch1 : HasTrChoice 0 nat} `{ch2 : HasTrChoice 0 nat}
    `{ch3 : HasTrChoice 0 nat} (f : R -> C) (m1 m2 m3 : IsMeasurableMap (fun s => Im (f s)))
    (e x : R) (he : 0 < e)
    : Im (gauss_smooth f e x) = integral lebesgue (fun u => Im (f (x - e * u)) * gaussian u).
  Proof.
    exact (gauss_smooth_im f e x
           @ kernel_relevel (ch1 := ch1) (ch2 := ch2) (fun s => Im (f s)) m1 m2 e x he
           @ integral_kernel_shift (HasTrChoice0 := ch3) (IsMeasurableMap0 := m3)
               (fun s => Im (f s)) e x he).
  Qed.

  Local Notation cl ch := (choice_lift (ch := ch)).

  (** The same [IsCIntegrable], at another universe level. *)
  Lemma cintegrable_lift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) (I : IsCIntegrable lebesgue f)
    : IsCIntegrable lebesgue f.
  Proof.
    pose proof (cintegrable_re lebesgue (IsCIntegrable := I)) as ir.
    pose proof (cintegrable_im lebesgue (IsCIntegrable := I)) as ii.
    split; exact (integrable_lift _ _).
  Qed.

  (** Every hypothesis has its own universe levels, and the density and the average are abstract. *)
  Local Lemma damped_cv_aux `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (f : R -> C) (k : nat -> R) (G : R -> R)
    (ir : IsIntegrable lebesgue (fun x => Re (f x)))
    (ii : IsIntegrable lebesgue (fun x => Im (f x)))
    (r : IsLp lebesgue 2 (fun x => Re (f x))) (i : IsLp lebesgue 2 (fun x => Im (f x)))
    (iG1 iG2 iG3 iG4 : IsIntegrable lebesgue G)
    (mG1 mG2 mG3 mG4 mG5 mG6 mG7 mG8 : IsMeasurableMap G)
    (ng : forall u, 0 ≤ G u) (o1 o2 : integral lebesgue G = 1) (SR SI : nat -> R -> R)
    (hR : forall n x, SR n x = integral lebesgue (fun u => Re (f (x - en n * u)) * G u))
    (hI : forall n x, SI n x = integral lebesgue (fun u => Im (f (x - en n * u)) * G u))
    (hk : forall n, k n = integral lebesgue (fun x => Re (f x) * SR n x + Im (f x) * SI n x))
    : Un_cv k (integral lebesgue (fun x => Re (f x) * Re (f x))
               + integral lebesgue (fun x => Im (f x) * Im (f x))).
  Proof.
    refine (sum_limit (HasTrChoice0 := cl ch) (fun n x => Re (f x) * SR n x)
              (fun n x => Im (f x) * SI n x) _ _ _ _ _ hk
              (pairing_cv (ch := cl ch) (fun x => Re (f x)) G
                 (I := integrable_lift _ ir (HasTrChoice0 := cl ch)) (L := r)
                 iG1 mG1 mG2 mG3 ng o1 SR hR)
              (pairing_cv (ch := cl ch) (fun x => Im (f x)) G
                 (I := integrable_lift _ ii (HasTrChoice0 := cl ch)) (L := i)
                 iG2 mG4 mG5 mG6 ng o2 SI hI)).
    - intros n.
      exact (integrable_pairing (HasTrChoice0 := cl ch) (fun x => Re (f x)) G
               (IsLp0 := r) (IsIntegrable0 := integrable_lift _ ir (HasTrChoice0 := cl ch))
               iG3 mG7 mG8 ng (en n) (SR n) (hR n)).
    - intros n.
      exact (integrable_pairing (HasTrChoice0 := cl ch) (fun x => Im (f x)) G
               (IsLp0 := i) (IsIntegrable0 := integrable_lift _ ii (HasTrChoice0 := cl ch))
               iG4 mG7 mG8 ng (en n) (SI n) (hI n)).
  Qed.

  Local Notation lm i ch := (integrable_measurable lebesgue
    (IsIntegrable := integrable_lift _ i (HasTrChoice0 := cl ch))).

  Local Lemma pair_path (a b z1 z2 w1 w2 : R) (q1 : z1 = w1) (q2 : z2 = w2)
    : a * z1 + b * z2 = a * w1 + b * w2.
  Proof. destruct q1, q2. reflexivity. Qed.

  (** [plancherel_damped] with the smoothing abstract, so that the outer integral does not fix the
      levels of the smoothing. *)
  Local Lemma plancherel_damped_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      `{HasTrChoice 0 nat} (f : R -> C) `{!IsCIntegrable lebesgue f}
    (e : R) (he : 0 < e) (SR SI : R -> R)
    (hR : forall x, Re (gauss_smooth f e x) = SR x) (hI : forall x, Im (gauss_smooth f e x) = SI x)
    : integral lebesgue (fun t => C_norm_sq (fourier_transform f t) * gaussian (e * t))
      = integral lebesgue (fun x => Re (f x) * SR x + Im (f x) * SI x).
  Proof.
    refine (plancherel_damped f e he @ ap _ (path_forall _ _ (fun x => _))).
    exact (pair_path _ _ _ _ _ _ (hR x) (hI x)).
  Qed.

  Theorem plancherel_damped_cv `{lem : ExcludedMiddle} `{ua : Univalence}
      `{ch : HasTrChoice 0 nat} (f : R -> C)
    `{I : !IsCIntegrable lebesgue f}
    `{r : !IsLp lebesgue 2 (fun x => Re (f x))} `{i : !IsLp lebesgue 2 (fun x => Im (f x))}
    : Un_cv (fun n => integral lebesgue
               (fun t => C_norm_sq (fourier_transform f t) * gaussian (en n * t)))
        (integral lebesgue (fun x => Re (f x) * Re (f x))
         + integral lebesgue (fun x => Im (f x) * Im (f x))).
  Proof.
    pose proof (cintegrable_re lebesgue (IsCIntegrable := I)) as ir.
    pose proof (cintegrable_im lebesgue (IsCIntegrable := I)) as ii.
    pose proof (fun n => Rinv_pos _ (INR_S_pos n)) as ep.
    pose proof (integrable_measurable lebesgue (IsIntegrable := ir)) as mr.
    pose proof (integrable_measurable lebesgue (IsIntegrable := ii)) as mi.
    refine (damped_cv_aux (ch := cl ch) f _ gaussian ir ii r i
              integrable_gaussian integrable_gaussian integrable_gaussian integrable_gaussian
              measurable_gaussian measurable_gaussian measurable_gaussian measurable_gaussian
              measurable_gaussian measurable_gaussian measurable_gaussian measurable_gaussian
              gaussian_nonneg integral_gaussian integral_gaussian
              (fun n x => Re (gauss_smooth f (en n) x))
              (fun n x => Im (gauss_smooth f (en n) x))
              (fun n x => smooth_re_average (ch1 := cl ch) (ch2 := cl ch) (ch3 := cl ch) f
                 (lm ir ch) (lm ir ch) (lm ir ch) (en n) x (ep n))
              (fun n x => smooth_im_average (ch1 := cl ch) (ch2 := cl ch) (ch3 := cl ch) f
                 (lm ii ch) (lm ii ch) (lm ii ch) (en n) x (ep n))
              (fun n => _)).
    refine (plancherel_damped_abs (HasTrChoice0 := cl ch) f (en n) (ep n) _ _
              (fun x => _) (fun x => _)
              (IsCIntegrable0 := cintegrable_lift f I (HasTrChoice0 := cl ch))).
    - exact (smooth_re_average (ch1 := cl ch) (ch2 := cl ch) (ch3 := cl ch) f
               (lm ir ch) (lm ir ch) (lm ir ch) (en n) x (ep n)
             @ (smooth_re_average (ch1 := cl ch) (ch2 := cl ch) (ch3 := cl ch) f
                  (lm ir ch) (lm ir ch) (lm ir ch) (en n) x (ep n))^).
    - exact (smooth_im_average (ch1 := cl ch) (ch2 := cl ch) (ch3 := cl ch) f
               (lm ii ch) (lm ii ch) (lm ii ch) (en n) x (ep n)
             @ (smooth_im_average (ch1 := cl ch) (ch2 := cl ch) (ch3 := cl ch) f
                  (lm ii ch) (lm ii ch) (lm ii ch) (en n) x (ep n))^).
  Qed.

End PlancherelLimit.
