(** Radial integrals on a star-shaped open set. An open [U ⊆ R]ⁿ is
    star-shaped about [x₀] when it holds [x₀] and every segment from
    [x₀] to a point of [U] ([IsStarShaped]). For [c] continuous on [U]
    the radial integral [∫₀¹ tᵐ c (x₀ + t (x - x₀)) dt] exists at each
    [x] of [U] ([radial_integrable]), and when [c] has continuous
    partials [Dc] on [U], differentiating under the integral sign gives
    [∂ⱼ (∫₀¹ tᵐ c (x₀ + t (x - x₀)) dt) = ∫₀¹ tᵐ⁺¹ ∂ⱼ c (x₀ + t (x - x₀)) dt]
    ([radial_partial]). The integral is used as a relation,
    [is_integral] (Analysis/IntegralRel), so no integrability proof is
    carried.

    Original. This is the analytic half of the operator [K] of the
    Poincaré lemma (Differential/HomotopyOp), following Sjamaar,
    *Manifolds and Differential Forms*, revised edition (2017), the
    operator [κ] of Lemma 10.7 (p. 128) specialised to the contraction
    [(x, t) ↦ x₀ + t (x - x₀)].

    Contents:
    1. Star-shaped sets and radial integrals
    2. The partials of a radial integral

    Layer: Analysis.
    Dependencies: Integral, IntegralLinear, IntegralRel,
    IntegralContinuous, ExtremeValue, ParamContinuity, ParamDerivative,
    JointContinuity, JointContinuityVec, Continuity, Derivatives,
    ChainRule, FrechetDerivative, ContinuityVec, OpenVec, OpenSubsets,
    PartialIncrement; LinearAlgebra DotProduct; Combinatorics ListSum;
    Algebra Module, FreeModule; Numbers Linarith; Reals Axioms, Derived,
    Ring, Order, Inequalities, Abs, AbsTriangle, Dist, MinMax, Pow;
    Hierarchy FinSets, Operations, Notations; HoTT Basics, Types,
    Truncations, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs AbsTriangle Dist MinMax
  Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Continuity Derivatives ChainRule Integral IntegralLinear
  IntegralRel IntegralContinuous ExtremeValue ParamContinuity ParamDerivative JointContinuity
  JointContinuityVec FrechetDerivative ContinuityVec OpenVec OpenSubsets PartialIncrement.

Local Open Scope hierarchy_scope.

(** * 1. Star-shaped sets and radial integrals *)

(** As GammaNat's [continuity_pt_pow], without the exponential's imports. *)
Local Lemma continuity_pt_npow (m : nat) (x : R) : continuity_pt (fun y => pow y m) x.
Proof.
  destruct m as [| m].
  - exact (continuity_pt_const 1 x).
  - exact (derivable_continuous_pt _ x _ (derivable_pt_lim_pow x m)).
Qed.

(** The point at time [t] on the segment from [x0] to [x]. *)
Definition radial_point {n : nat} (x0 x : fvec (R := R) n) (t : R) : fvec (R := R) n
  := x0 + scalar t (x - x0).

Example radial_point_coord {n : nat} (x0 x : fvec (R := R) n) (t : R) (i : Fin n)
  : radial_point x0 x t i = x0 i + t * (x i - x0 i) := idpath.

Definition IsStarShaped {n : nat} (U : fvec (R := R) n -> HProp) (x0 : fvec (R := R) n) : Type
  := prod (U x0) (forall x, U x -> forall t, 0 ≤ t -> t ≤ 1 -> U (radial_point x0 x t)).

(** The whole space is star-shaped about any point. *)
Example isstarshaped_full {n : nat} (x0 : fvec (R := R) n)
  : IsStarShaped (fun _ => Build_HProp Unit) x0
  := (tt, fun _ _ _ _ _ => tt).

Section Radial.

  Context `{ExcludedMiddle} `{Funext} {n : nat} (U : fvec (R := R) n -> HProp)
    (x0 : fvec (R := R) n) (sU : IsStarShaped U x0).

  Lemma continuity_pt_radial_point (x : fvec (R := R) n) (i : Fin n) (t0 : R)
    : continuity_pt (fun t => radial_point x0 x t i) t0.
  Proof.
    exact (continuity_pt_plus _ _ t0 (continuity_pt_const _ t0)
             (continuity_pt_mult _ _ t0 (continuity_pt_id t0) (continuity_pt_const _ t0))).
  Qed.

  Lemma radial_continuous_on (c : fvec (R := R) n -> R) (m : nat)
    (cc : forall y, U y -> continuous_at_vec (fun z (_ : Fin 1) => c z) y)
    (x : fvec (R := R) n) (ux : U x)
    : continuous_on (fun t => pow t m * c (radial_point x0 x t)) 0 1.
  Proof.
    intros t h0 h1.
    exact (continuity_pt_mult _ _ t (continuity_pt_npow m t)
             (continuity_pt_compose_vec c (radial_point x0 x) t
                (fun i => continuity_pt_radial_point x i t) (cc _ (snd sU x ux t h0 h1)))).
  Qed.

  Lemma radial_integrable (c : fvec (R := R) n -> R) (m : nat)
    (cc : forall y, U y -> continuous_at_vec (fun z (_ : Fin 1) => c z) y)
    (x : fvec (R := R) n) (ux : U x)
    : Riemann_integrable (fun t => pow t m * c (radial_point x0 x t)) 0 1.
  Proof.
    refine (continuity_implies_RiemannInt _ 0 1 _ (radial_continuous_on c m cc x ux)).
    linarith.
  Qed.

  (** * 2. The partials of a radial integral *)

  (** For [c] with continuous partials [Dc] on [U], and [Kc] its
      radial integral with weight [tᵐ] at each point of [U], the
      partial of [Kc] along [j] at [x] is the radial integral of
      [∂ⱼ c] with weight [tᵐ⁺¹]. *)
  Theorem radial_partial (oU : IsOpenVec U) (c : fvec (R := R) n -> R)
    (Dc : fvec (R := R) n -> fvec (R := R) n)
    (hD : forall y, U y -> forall j, rpartial c y j (Dc y j))
    (hcD : forall y, U y -> continuous_at_vec Dc y) (m : nat) (Kc : fvec (R := R) n -> R)
    (hK : forall y, U y -> is_integral (fun t => pow t m * c (radial_point x0 y t)) 0 1 (Kc y))
    (x : fvec (R := R) n) (ux : U x) (j : Fin n) (I : R)
    (hI : is_integral (fun t => pow t m.+1 * Dc (radial_point x0 x t) j) 0 1 I)
    : rpartial Kc x j I.
  Proof.
    pose proof (fun y uy => continuous_of_partials_on U oU (fun z (_ : Fin 1) => c z)
                   (fun z _ l => Dc z l) (fun z uz _ l => hD z uz l) (fun z uz _ => hcD z uz) y uy)
      as cc.
    refine (Trunc_rec _ (oU x ux)). intros [r [pr hr]].
    (** The steps [s eⱼ] with [|s| < rho] stay in [U]. *)
    set (rho := Rmin 1 r).
    assert (prho : 0 < rho) by exact (Rmin_pos _ _ Rlt_0_1 pr).
    assert (uball : forall s, Rabs s < rho -> U (x + scalar s (fbasis n j))).
    { intros s hs. apply hr. rewrite dot_scalar_basis.
      pose proof (Rabs_pos s) as h0. pose proof (Rmin_l 1 r) as h1. pose proof (Rmin_r 1 r) as h2.
      pose proof (Rle_abs (s * s)) as e0. rewrite Rabs_mult in e0. unfold rho in hs.
      assert (e1 : Rabs s * Rabs s ≤ Rabs s * 1)
        by (apply Rmult_le_compat_l; [exact h0 | linarith]).
      assert (e2 : Rabs s * 1 = Rabs s) by ring_paths. linarith. }
    (** Clamping the parameter makes every slice integrable, as
        [param_derivative] asks; near [0] the clamp is the identity. *)
    assert (ph : 0 < rho / 2) by (apply Rdiv_pos; [exact prho | linarith]).
    set (cl := fun s => clamp (- (rho / 2)) (rho / 2) s).
    assert (hcl : forall s, Rabs (cl s) < rho).
    { intro s. assert (lh : - (rho / 2) ≤ rho / 2) by linarith.
      pose proof (clamp_lo (- (rho / 2)) (rho / 2) s). pose proof (clamp_hi _ _ s lh).
      refine (Rle_lt_trans _ (rho / 2) _ (Rabs_le _ _ _ _) _); unfold cl; linarith. }
    assert (hcl' : forall s, Rabs s < rho / 2 -> cl s = s).
    { intros s hs. destruct (Rabs_def2 _ _ hs) as [a b]. apply clamp_id; linarith. }
    set (F := fun s t => pow t m * c (radial_point x0 (x + scalar (cl s) (fbasis n j)) t)).
    set (g := fun s t => pow t m.+1 * Dc (radial_point x0 (x + scalar s (fbasis n j)) t) j).
    pose proof (fun s => radial_integrable c m cc _ (uball _ (hcl s))) as pf.
    (** The slices' derivatives: the step [s eⱼ] moves the point at
        time [t] by [s t eⱼ]. *)
    assert (hd : forall t s, 0 ≤ t -> t ≤ 1 -> Rdist s 0 < rho / 2
                 -> derivable_pt_lim (fun s' => F s' t) s (g s t)).
    { intros t s h0 h1 hs. rewrite Rdist_0_r in hs.
      assert (hs' : Rabs s < rho) by linarith.
      set (q := radial_point x0 (x + scalar s (fbasis n j)) t).
      assert (uq : U q) by exact (snd sU _ (uball s hs') t h0 h1).
      assert (key : forall s', radial_point x0 (x + scalar s' (fbasis n j)) t
                               = q + scalar ((s' - s) * t) (fbasis n j)).
      { intro s'. apply path_forall; intro i.
        change (x0 i + t * ((x i + s' * fbasis n j i) - x0 i)
                = (x0 i + t * ((x i + s * fbasis n j i) - x0 i)) + ((s' - s) * t) * fbasis n j i).
        ring_paths. }
      assert (hf : derivable_pt_lim (fun s' => (s' - s) * t) s t).
      { pose proof (derivable_pt_lim_mult _ _ s _ _
                      (derivable_pt_lim_minus _ _ s _ _ (derivable_pt_lim_id s)
                         (derivable_pt_lim_const s s))
                      (derivable_pt_lim_const t s)) as e.
        refine (transport (derivable_pt_lim _ s) _ e). ring_paths. }
      assert (hg : derivable_pt_lim (fun u => c (q + scalar u (fbasis n j))) ((s - s) * t) (Dc q j)).
      { refine (transport (fun z => derivable_pt_lim _ z _) _ (hD q uq j)). ring_paths. }
      pose proof (derivable_pt_lim_scal (pow t m) _ s _ (derivable_pt_lim_comp _ _ s _ _ hf hg)) as e.
      assert (pd : 0 < rho / 2 - Rabs s) by linarith.
      refine (derivable_pt_lim_local _ _ s _ _ pd _ (transport (derivable_pt_lim _ s) _ e)).
      - intros s' hs2. unfold F. rewrite hcl'.
        + cbn beta. rewrite key. reflexivity.
        + pose proof (Rabs_triang (s' - s) s) as tr.
          assert (es : s' - s + s = s') by ring_paths. rewrite es in tr.
          change (Rabs (s' - s) < rho / 2 - Rabs s) in hs2. linarith.
      - unfold g. fold q. change (pow t m * (Dc q j * t) = t * pow t m * Dc q j). ring_paths. }
    (** The derivative is jointly continuous. *)
    assert (hg2 : forall t, 0 ≤ t -> t ≤ 1 -> cont2_at g 0 t).
    { intros t h0 h1. unfold g.
      refine (cont2_mult _ _ 0 t (cont2_comp (fun t => pow t m.+1) (fun _ t => t) 0 t
                                    (cont2_snd 0 t) (continuity_pt_npow _ _))
                (cont2_compose_vec (fun z => Dc z j)
                   (fun s t => radial_point x0 (x + scalar s (fbasis n j)) t) 0 t _ _)).
      - intro i. change (cont2_at (fun s t => x0 i + t * ((x i + s * fbasis n j i) + - x0 i)) 0 t).
        refine (cont2_plus _ _ 0 t (cont2_const _ 0 t) (cont2_mult _ _ 0 t (cont2_snd 0 t) _)).
        refine (cont2_plus _ _ 0 t (cont2_plus _ _ 0 t (cont2_const _ 0 t) _) (cont2_const _ 0 t)).
        exact (cont2_mult _ _ 0 t (cont2_fst 0 t) (cont2_const _ 0 t)).
      - refine (continuous_at_vec_coord Dc _ j (hcD _ (snd sU _ (uball 0 _) t h0 h1))).
        rewrite Rabs_R0. exact prho. }
    assert (pg : Riemann_integrable (g 0) 0 1).
    { refine (continuity_implies_RiemannInt _ 0 1 _
                (fun t h0 h1 => cont2_slice_snd g 0 t (hg2 t h0 h1))).
      linarith. }
    assert (cd : (0 : R) ≤ 1) by linarith.
    pose proof (param_derivative F g 0 1 0 (rho / 2) cd ph hd hg2 pf pg) as hp.
    assert (x00 : x + scalar 0 (fbasis n j) = x)
      by (apply path_forall; intro i; change (x i + 0 * fbasis n j i = x i); ring_paths).
    assert (eI : RiemannInt (g 0) 0 1 pg = I).
    { refine (RiemannInt_unique _ 0 1 I pg (is_integral_ext _ _ 0 1 I _ hI)).
      intro t. unfold g. rewrite x00. reflexivity. }
    rewrite eI in hp.
    (** Near [0] the clamped integrals are [Kc]'s values. *)
    refine (derivable_pt_lim_local _ _ 0 I (rho / 2) ph _ hp).
    intros s hs. rewrite Rdist_0_r in hs.
    refine (RiemannInt_unique _ 0 1 _ (pf s) (is_integral_ext _ _ 0 1 _ _
              (hK _ (uball s ltac:(linarith))))).
    intro t. unfold F. rewrite (hcl' s hs). reflexivity.
  Qed.

End Radial.
