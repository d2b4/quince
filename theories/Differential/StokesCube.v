(** Stokes's theorem for one singular cube. A [k]-cube in [R]ⁿ is a map
    [c : R^k -> R^n] with its Jacobian [J] passed beside it, and the
    integral of a [k]-form [w] over it is
    [∫_{[0,1]^k} (c* w) (t) (e₀, …, e_(k-1)) dt] ([cube_integral]).
    Its face [face c i ρ] is [c ∘ vec_insert k i ρ], whose Jacobian is
    [J] with column [i] removed ([face_jacobian]); on the standard basis
    the pullback along the face is the pullback along [c] on
    [e without i] ([pullback_face]). For [c] of class [C²] and [w] of
    class [C¹] on all of [R]ⁿ, the partials of [c* w] come from
    Differential/PullbackPartials, and Differential/PullbackExtDeriv's [pullback_ext_deriv_on] turns
    [∫_c d w] into the integral of [d (c* w)] over the unit cube, and
    StokesBox's [stokes_unit_cube] gives
    [∫_c d w = Σᵢ (-1)^i (∫_{face c i 1} w - ∫_{face c i 0} w)]
    ([stokes_cube]). Each face integral is finite, as the coefficients
    of [c* w] have continuous partials and so are continuous.

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), section 5.1, p. 63 (the integral over a cube),
    section 5.2, pp. 66–67 (faces), and Theorem 5.11, p. 70; Hulak,
    Ramos and de Queiroz, "Stokes' Theorem for Smooth Singular Cubes in
    Lean 4", arXiv 2605.01028v1, section 2, for the shape: cubes smooth
    on all of [R^(k+1)], faces indexed from [0].

    Contents:
    1. Faces and the integral over a cube
    2. Continuous coefficients
    3. Stokes's theorem for a cube
    4. Examples

    Layer: Differential.
    Dependencies: StokesBox, VecInsert, PullbackPartials,
    PullbackExtDeriv, Pullback,
    ExtDeriv, Forms; Tensor KroneckerProduct, IteratedPartialsOpen,
    WedgeOne; Measure BoxContinuous, LebesgueVec, VecSigma, IndicatorReal,
    IntegralLinear, Integrable, Measure; Topology SupContinuous,
    SupMetric, MetricLimit, Space; Analysis PartialIncrement, OpenVec; Algebra
    FreeModule, Matrix, MatrixRing; Combinatorics ListSum;
    Reals Axioms, Derived, Ring, Inequalities, Dist, Pow; Hierarchy List, FinSets,
    FinNat, Operations, Notations, Projective; HoTT Basics, Types,
    Truncations, ExcludedMiddle, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets FinNat Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Inequalities Dist Pow.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import FreeModule Matrix MatrixRing.
From Quince.Analysis Require Import OpenVec PartialIncrement.
From Quince.Topology Require Import Space MetricLimit RealMetric SupMetric SupContinuous.
From Quince.Measure Require Import Measure Integrable IntegralLinear IndicatorReal VecSigma LebesgueVec
  BoxContinuous.
From Quince.Tensor Require Import IteratedPartialsOpen WedgeOne KroneckerProduct.
From Quince.Differential Require Import Forms ExtDeriv Pullback PullbackExtDeriv PullbackPartials
  VecInsert StokesBox.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance BoxContinuous.open_vec.

(** * 1. Faces and the integral over a cube *)

Definition face {n k : nat} (c : fvec (R := R) k.+1 -> fvec (R := R) n) (i : Fin k.+1) (e : R)
  : fvec (R := R) k -> fvec (R := R) n
  := fun t => c (vec_insert k i e t).

Definition face_jacobian {n k : nat} (J : fvec (R := R) k.+1 -> matrix (R := R) n k.+1)
  (i : Fin k.+1) (e : R) : fvec (R := R) k -> matrix (R := R) n k
  := fun t r q => J (vec_insert k i e t) r (fskip k i q).

Definition cube_integral `{Univalence} `{ExcludedMiddle} {n k : nat}
  (c : fvec (R := R) k -> fvec (R := R) n) (J : fvec (R := R) k -> matrix (R := R) n k)
  (w : form n k) : R
  := integral (lebesgue_vec k)
       (fun t => rind (unit_cube k) t * pullback c J w t (fun q => fbasis k q)).

Lemma pullback_face `{Funext} {n k : nat} (c : fvec (R := R) k.+1 -> fvec (R := R) n)
  (J : fvec (R := R) k.+1 -> matrix (R := R) n k.+1) (w : form n k) (i : Fin k.+1) (e : R)
  (t : fvec (R := R) k)
  : pullback (face c i e) (face_jacobian J i e) w t (fun q => fbasis k q)
    = pullback c J w (vec_insert k i e t) (fun q => fbasis k.+1 (fskip k i q)).
Proof.
  unfold pullback, face. apply ap. apply path_forall. intro q. apply path_forall. intro r.
  rewrite !matrix_apply_basis. reflexivity.
Qed.

(** * 2. Continuous coefficients *)

Section Coefficients.

  Context `{Funext}.

  Lemma continuous_vec_insert (k : nat) (i : Fin k.+1) (e : R)
    : IsContinuous (vec_insert k i e).
  Proof.
    apply (continuous_of_continuous_at sup_dist). intro x.
    apply (snd (continuous_at_metric_iff sup_dist sup_dist _ x)).
    intros r pr. refine (tr (r; (pr, fun y hy => _))).
    refine (Rle_lt_trans _ _ _ (sup_dist_le _ _ (sup_dist x y) (sup_dist_nonneg x y) _) hy).
    refine (fskip_cases k i _ _ _).
    - rewrite !vec_insert_at, Rdist_eq. exact (sup_dist_nonneg x y).
    - intro q. rewrite !vec_insert_skip. exact (coord_le_sup_dist x y q).
  Qed.

  (** A form with continuous partials on all of [R]ⁿ has continuous
      coefficients. *)
  Lemma iscontinuous_form_coeff `{ExcludedMiddle} {n k : nat} (w : form n k)
    (P : list (Fin n) -> form n k) (hP : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w P)
    (v : Fin k -> fvec (R := R) n)
    : IsContinuous (fun y : Fin n -> R => w y v).
  Proof.
    refine (iscontinuous_of_partials _ (fun y j => P [j] y v) _
              (fun y => snd (hP v) nil (leq_refl 1) y tt)).
    intros y j.
    exact (transport (fun G => rpartial G y j _) (path_forall _ _ (fun z => fst (fst (hP v)) z tt))
             (snd (fst (hP v)) nil (leq_refl 1) y tt j)).
  Qed.

End Coefficients.

(** * 3. Stokes's theorem for a cube *)

Section Cube.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** The integral over the unit cube of a difference on two faces. *)
  Lemma integral_face_minus {k : nat} (f : (Fin k.+1 -> R) -> R) `{!IsContinuous f}
    (i : Fin k.+1)
    : integral (lebesgue_vec k)
        (fun t => rind (unit_cube k) t * (f (vec_insert k i 1 t) - f (vec_insert k i 0 t)))
      = integral (lebesgue_vec k) (fun t => rind (unit_cube k) t * f (vec_insert k i 1 t))
        - integral (lebesgue_vec k) (fun t => rind (unit_cube k) t * f (vec_insert k i 0 t)).
  Proof.
    pose proof (ismeasure_lebesgue_vec k).
    pose proof (continuous_vec_insert k i 1). pose proof (continuous_vec_insert k i 0).
    pose proof (continuous_compose (vec_insert k i 1) f) as c1.
    pose proof (continuous_compose (vec_insert k i 0) f) as c0.
    pose proof (integrable_box_continuous k (fun t => f (vec_insert k i 1 t)) (IsContinuous0 := c1)
                  (fun _ => 0) (fun _ => 1) (fun _ => Rlt_le_incl _ _ Rlt_0_1)) as I1.
    pose proof (integrable_box_continuous k (fun t => f (vec_insert k i 0 t)) (IsContinuous0 := c0)
                  (fun _ => 0) (fun _ => 1) (fun _ => Rlt_le_incl _ _ Rlt_0_1)) as I0.
    pose proof (integrable_opp _ _ (IsIntegrable0 := I0)).
    rewrite <- (integral_opp (lebesgue_vec k)), <- (integral_plus (lebesgue_vec k) _ _).
    apply ap, path_forall. intro t. ring_paths.
  Qed.

  (** Sjamaar's Theorem 5.11 for one cube [c] of class [C²] on all of
      [R^(k+1)], its Jacobian read from its partials, and a form [w] of
      class [C¹]. *)
  Theorem stokes_cube {n k : nat} (c : fvec (R := R) k.+1 -> fvec (R := R) n)
    (Pc : Fin n -> list (Fin k.+1) -> fvec (R := R) k.+1 -> R)
    (hPc : forall r, prod (IsIteratedPartialsOn (fun _ => Build_HProp Unit) 2 (fun t => c t r) (Pc r))
                          (PartialsContinuousOn (fun _ => Build_HProp Unit) 2 (Pc r)))
    (w : form n k) (Pw : list (Fin n) -> form n k)
    (hw : IsFormOn (fun _ => Build_HProp Unit) w)
    (hPw : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w Pw)
    : let J := fun t r q => Pc r [q] t in
      cube_integral c J (ext_deriv (fun l => Pw [l]))
      = sum_fin k.+1 (fun i => pow (- 1) (fin_to_nat i)
          * (cube_integral (face c i 1) (face_jacobian J i 1) w
             - cube_integral (face c i 0) (face_jacobian J i 0) w)).
  Proof.
    intro J. unfold cube_integral.
    set (P := pullback_partials c Pc w Pw).
    pose proof (isformpartialson_pullback _ isopenvec_full _ isopenvec_full c (fun _ _ => tt)
                  Pc hPc w Pw hw hPw) as hP.
    transitivity (integral (lebesgue_vec k.+1)
                    (fun t => rind (unit_cube k.+1) t
                              * ext_deriv (fun j => P [j]) t (fun q => fbasis k.+1 q))).
    { apply ap, path_forall. intro t. apply ap.
      exact (ap10 (pullback_ext_deriv_on _ isopenvec_full _ isopenvec_full c (fun _ _ => tt)
                     Pc hPc w Pw hw hPw P hP t tt)^ _). }
    rewrite (stokes_unit_cube (pullback c J w) P
               (isformon_pullback _ _ c J (fun _ _ => tt) w hw) hP).
    apply sum_fin_ext. intro i. apply ap.
    pose proof (iscontinuous_form_coeff _ P hP (fun l => fbasis k.+1 (fskip k i l))) as cw.
    refine (integral_face_minus (fun y => pullback c J w y (fun l => fbasis k.+1 (fskip k i l)))
              (IsContinuous0 := cw) i @ _).
    rewrite !(path_forall _ _ (fun t => ap (fun r => rind (unit_cube k) t * r)
                                          (pullback_face c J w i _ t))).
    reflexivity.
  Qed.

End Cube.

(** * 4. Examples *)

(** The face [t₀ = 1] of the identity square is the segment
    [s ↦ (1, s)]. *)
Example face_identity_square (s : R)
  : face (fun t : fvec (R := R) 2 => t) (inl (inr tt)) 1 (fun _ => s)
    = vec_insert 1 (inl (inr tt)) 1 (fun _ => s).
Proof. reflexivity. Qed.

(** On the identity cube the face Jacobian is the identity with
    column [i] removed. *)
Example face_jacobian_identity (t : fvec (R := R) 1)
  : face_jacobian (n := 2) (fun _ r q => kronecker 2 r q) (inr tt) 0 t (inr tt) (inr tt) = 0.
Proof. exact (kronecker_inr_inl _). Qed.
