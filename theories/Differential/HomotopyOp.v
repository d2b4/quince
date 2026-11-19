(** The homotopy operator of the Poincaré lemma. On an open [U ⊆ R]ⁿ
    star-shaped about [x₀], a [(k+1)]-form [w] gives the [k]-form

      [(K w) x v = ∫₀¹ tᵏ w (x₀ + t (x - x₀)) (x - x₀, v₁, …, v_k) dt],

    with [x - x₀] in the first slot (Differential/VecPrepend's
    [fprepend]). [K] is a relation, [IsHomotopyOp],
    so no integrability proof is carried; for [w] of class [C¹] on [U]
    it exists ([homotopy_op_exists]), and its partial along [j] at [x]
    is

      [∫₀¹ tᵏ (t (∂ⱼ w) (x₀ + t (x - x₀)) (x - x₀, v) + w (x₀ + t (x - x₀)) (eⱼ, v)) dt]

    ([homotopy_op_partials], whose integral exists by
    [homotopy_op_partials_exist]). The proof expands the first slot in
    the standard basis, [(K w) x v = Σₗ (x - x₀)ₗ ∫₀¹ tᵏ w (…) (eₗ, v) dt],
    and differentiates each radial integral under the integral sign
    (Analysis/RadialIntegral.radial_partial).

    Original, following Sjamaar, *Manifolds and Differential Forms*,
    revised edition (2017): the operator [κ] of Lemma 10.7 (p. 128)
    composed with the pullback along the contraction
    [φ (x, t) = x₀ + t (x - x₀)] of Theorem 10.17 (p. 131) and
    Exercise 10.3 (p. 136); the radial form of [κ φ*] is worked out
    here.

    Contents:
    1. The operator [K]
    2. The partials of [K w]
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Analysis Require Import Derivatives Integral IntegralLinear IntegralRel RadialIntegral OpenVec
  PartialIncrement FrechetDerivative ContinuityVec LineDerivative.
From Quince.Tensor Require Import Multilinear.
From Quince.Differential Require Import Forms FormPartials FormSums VecPrepend PullbackPartials.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The operator [K] *)

(** [Kw] is [K w] on [U]: at each [x] of [U] and each [v], [Kw x v] is
    the integral [∫₀¹ tᵏ w (x₀ + t (x - x₀)) (x - x₀, v) dt]. *)
Definition IsHomotopyOp {n k : nat} (U : fvec (R := R) n -> HProp) (x0 : fvec (R := R) n)
  (w : form n k.+1) (Kw : form n k) : Type
  := forall x, U x -> forall v,
     is_integral (fun t => pow t k * w (radial_point x0 x t) (fprepend (x - x0) v)) 0 1 (Kw x v).

Section Operator.

  (** The first partials of [w] are continuous on [U]. *)
  Lemma continuous_at_form_partial_on `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (w : form n k.+1)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
      (j : Fin n) (u : Fin k.+1 -> fvec (R := R) n)
    (y : fvec (R := R) n) (uy : U y)
    : continuous_at_vec (fun z (_ : Fin 1) => P [j] z u) y.
  Proof. exact (continuous_at_vec_coord _ y j (snd (hP u) nil _ y uy)). Qed.

  Lemma homotopy_op_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
      : {Kw : form n k & IsHomotopyOp U x0 w Kw}.
  Proof.
    pose proof (integral_choice (fun xv : fvec (R := R) n * (Fin k -> fvec (R := R) n) => U (fst xv))
                  (fun xv t => pow t k * w (radial_point x0 (fst xv) t)
                                 (fprepend (fst xv - x0) (snd xv))) 0 1
                  (fun xv u => radial_integrable U x0 sU _ k
                                 (fun y uy => continuous_at_form_coeff_on U oU w P hP _ y uy)
                                 (fst xv) u)) as [I hI].
    exists (fun x v => I (x, v)). intros x ux v. exact (hI (x, v) ux).
  Qed.

  (** The integrand of [K w]'s partial along [j] at [x] is integrable. *)
  Lemma homotopy_op_partial_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
      (x : fvec (R := R) n) (ux : U x)
    (v : Fin k -> fvec (R := R) n) (j : Fin n)
    : Riemann_integrable
        (fun t => pow t k * (t * P [j] (radial_point x0 x t) (fprepend (x - x0) v)
                             + w (radial_point x0 x t) (fprepend (fbasis n j) v))) 0 1.
  Proof.
    pose proof (Riemann_integrable_plus _ _ 0 1
      (radial_integrable U x0 sU _ k.+1
         (fun y uy => (continuous_at_form_partial_on U w P hP) j (fprepend (x - x0) v) y uy) x ux)
      (radial_integrable U x0 sU _ k
         (fun y uy => continuous_at_form_coeff_on U oU w P hP (fprepend (fbasis n j) v) y uy)
         x ux)) as p.
    refine (transport (fun f => Riemann_integrable f 0 1) _ p).
    apply path_forall; intro t.
    change (t * pow t k * P [j] (radial_point x0 x t) (fprepend (x - x0) v)
            + pow t k * w (radial_point x0 x t) (fprepend (fbasis n j) v)
            = pow t k * (t * P [j] (radial_point x0 x t) (fprepend (x - x0) v)
                         + w (radial_point x0 x t) (fprepend (fbasis n j) v))).
    cring_paths.
  Qed.

  (** The integrals that give [K w]'s partials exist. *)
  Lemma homotopy_op_partials_exist `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
    : {Q : Fin n -> form n k & forall x, U x -> forall v j,
         is_integral (fun t => pow t k * (t * P [j] (radial_point x0 x t) (fprepend (x - x0) v)
                                          + w (radial_point x0 x t) (fprepend (fbasis n j) v)))
           0 1 (Q j x v)}.
  Proof.
    destruct (integral_choice
                (fun xvj : fvec (R := R) n * (Fin k -> fvec (R := R) n) * Fin n => U (fst (fst xvj)))
                (fun xvj t => let x := fst (fst xvj) in let v := snd (fst xvj) in
                   let j := snd xvj in
                   pow t k * (t * P [j] (radial_point x0 x t) (fprepend (x - x0) v)
                              + w (radial_point x0 x t) (fprepend (fbasis n j) v))) 0 1
                (fun xvj ux => (homotopy_op_partial_integrable U oU x0 sU w P hP) _ ux _ _)) as [I hI].
    exists (fun j x v => I (x, v, j)). intros x ux v j. exact (hI (x, v, j) ux).
  Qed.

  (** * 2. The partials of [K w] *)

  (** The partial of [K w] along [j] at [x]. *)
  Theorem homotopy_op_partials `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
      (hw : IsFormOn U w) (Kw : form n k) (hK : IsHomotopyOp U x0 w Kw)
    (x : fvec (R := R) n) (ux : U x) (v : Fin k -> fvec (R := R) n) (j : Fin n) (q : R)
    (hq : is_integral (fun t => pow t k * (t * P [j] (radial_point x0 x t) (fprepend (x - x0) v)
                                           + w (radial_point x0 x t) (fprepend (fbasis n j) v)))
            0 1 q)
    : rpartial (fun y => Kw y v) x j q.
  Proof.
    (** The coefficients [y ↦ w y (eₗ, v)] are of class [C¹] on [U];
        their radial integrals [Kc (l, ·)] have partials [J l] at [x]. *)
    set (u := fun l => fprepend (fbasis n l) v).
    assert (cc : forall l y, U y -> continuous_at_vec (fun z (_ : Fin 1) => w z (u l)) y)
      by (intros l y uy; exact (continuous_at_form_coeff_on U oU w P hP (u l) y uy)).
    assert (hD : forall l y, U y -> forall i, rpartial (fun z => w z (u l)) y i (P [i] y (u l))).
    { intros l y uy i.
      exact (rpartial_eq_on U oU (fun z => P nil z (u l)) _ y uy i _
               (fun z uz => fst (fst (hP (u l))) z uz) (snd (fst (hP (u l))) nil _ y uy i)). }
    assert (hcD : forall l y, U y -> continuous_at_vec (fun z i => P [i] z (u l)) y)
      by (intros l y uy; exact (snd (hP (u l)) nil _ y uy)).
    destruct (integral_choice (fun ly : Fin n * fvec (R := R) n => U (snd ly))
                (fun ly t => pow t k * w (radial_point x0 (snd ly) t) (u (fst ly))) 0 1
                (fun ly uy => radial_integrable U x0 sU _ k (cc (fst ly)) (snd ly) uy)) as [Kc hKc].
    pose proof (fun l => radial_integrable U x0 sU (fun z => P [j] z (u l)) k.+1
                  (fun y uy => (continuous_at_form_partial_on U w P hP) j (u l) y uy) x ux) as pJ.
    set (J := fun l => RiemannInt _ 0 1 (pJ l)).
    assert (dKc : forall l, rpartial (fun y => Kc (l, y)) x j (J l)).
    { intro l.
      exact (radial_partial U x0 sU oU (fun z => w z (u l)) (fun z i => P [i] z (u l))
               (hD l) (hcD l) k (fun y => Kc (l, y)) (fun y uy => hKc (l, y) uy) x ux j (J l)
               (RiemannInt_is_integral _ 0 1 (pJ l))). }
    (** On [U], [K w y v = Σₗ (y - x₀)ₗ Kc (l, y)]. *)
    assert (h01 : (0 : R) ≤ 1) by linarith.
    assert (eK : forall y, U y -> Kw y v = sum_fin n (fun l => (y - x0) l * Kc (l, y))).
    { intros y uy.
      pose proof (fun l => radial_integrable U x0 sU _ k (cc l) y uy) as pl.
      destruct (is_integral_sum_fin n
                  (fun l t => (y - x0) l * (pow t k * w (radial_point x0 y t) (u l)))
                  0 1 (fun l => (y - x0) l * Kc (l, y)) h01
                  (fun l => Riemann_integrable_scal _ _ 0 1 (pl l))
                  (fun l => is_integral_scal _ _ 0 1 _ (pl l) (hKc (l, y) uy))) as [pg hg].
      pose proof (radial_integrable U x0 sU _ k
                    (fun z uz => continuous_at_form_coeff_on U oU w P hP (fprepend (y - x0) v) z uz)
                    y uy) as pf.
      refine (is_integral_unique _ 0 1 _ _ pf (hK y uy v)
                (is_integral_ext_on _ _ 0 1 _ pg pf _ hg)).
      intros t h0 h1. cbn beta.
      destruct (hw _ (snd sU y uy t h0 h1)) as [mw aw].
      rewrite (multilinear_fprepend (w (radial_point x0 y t)) (y - x0) v), sum_fin_mult_l.
      apply sum_fin_ext; intro l. unfold u. cring_paths. }
    (** The product rule, term by term. *)
    assert (x00 : x + scalar 0 (fbasis n j) = x)
      by (apply path_forall; intro i; change (x i + 0 * fbasis n j i = x i); cring_paths).
    assert (hS : rpartial (fun y => sum_fin n (fun l => (y - x0) l * Kc (l, y))) x j
                   (sum_fin n (fun l => fbasis n j l * Kc (l, x) + (x - x0) l * J l))).
    { refine (derivable_pt_lim_sum_fin n
                (fun l s => (x + scalar s (fbasis n j) - x0) l * Kc (l, x + scalar s (fbasis n j)))
                _ 0 _).
      intro l.
      assert (hf : derivable_pt_lim (fun s => (x + scalar s (fbasis n j) - x0) l) 0 (fbasis n j l)).
      { change (derivable_pt_lim (fun s => x l + s * fbasis n j l + - x0 l) 0 (fbasis n j l)).
        pose proof (derivable_pt_lim_plus _ _ 0 _ _
                      (derivable_pt_lim_plus _ _ 0 _ _ (derivable_pt_lim_const (x l) 0)
                         (derivable_pt_lim_mult _ _ 0 _ _ (derivable_pt_lim_id 0)
                            (derivable_pt_lim_const (fbasis n j l) 0)))
                      (derivable_pt_lim_const (- x0 l) 0)) as e.
        refine (transport (derivable_pt_lim _ 0) _ e). cring_paths. }
      pose proof (derivable_pt_lim_mult _ _ 0 _ _ hf (dKc l)) as e.
      refine (transport (derivable_pt_lim _ 0) _ e). cbn beta. rewrite x00. reflexivity. }
    refine (rpartial_eq_on U oU _ _ x ux j _ (fun z uz => (eK z uz)^)
              (transport (rpartial _ x j) _ hS)).
    (** The value is [q]: both are integrals of one integrand on [[0, 1]]. *)
    pose proof (fun l => radial_integrable U x0 sU _ k (cc l) x ux) as pl.
    destruct (is_integral_sum_fin n
                (fun l t => fbasis n j l * (pow t k * w (radial_point x0 x t) (u l))
                            + (x - x0) l * (pow t k.+1 * P [j] (radial_point x0 x t) (u l)))
                0 1 (fun l => fbasis n j l * Kc (l, x) + (x - x0) l * J l) h01
                (fun l => Riemann_integrable_plus _ _ 0 1 (Riemann_integrable_scal _ _ 0 1 (pl l))
                            (Riemann_integrable_scal _ _ 0 1 (pJ l)))
                (fun l => is_integral_plus _ _ 0 1 _ _ (Riemann_integrable_scal _ _ 0 1 (pl l))
                            (Riemann_integrable_scal _ _ 0 1 (pJ l))
                            (is_integral_scal _ _ 0 1 _ (pl l) (hKc (l, x) ux))
                            (is_integral_scal _ _ 0 1 _ (pJ l) (RiemannInt_is_integral _ 0 1 (pJ l)))))
      as [pg hg].
    pose proof (homotopy_op_partial_integrable U oU x0 sU w P hP x ux v j) as pf.
    refine (is_integral_unique _ 0 1 _ _ pf (is_integral_ext_on _ _ 0 1 _ pg pf _ hg) hq).
    intros t h0 h1. cbn beta.
    pose proof (snd sU x ux t h0 h1) as ut.
    destruct (hw _ ut) as [mw aw].
    destruct (isformon_partials U oU 1 w P hw hP [j] _ _ ut) as [mp ap].
    rewrite (multilinear_fprepend (P [j] (radial_point x0 x t)) (x - x0) v).
    rewrite (multilinear_fprepend (w (radial_point x0 x t)) (fbasis n j) v).
    rewrite !sum_fin_mult_l, <- sum_fin_plus, sum_fin_mult_l.
    apply sum_fin_ext; intro l. unfold u. change (pow t k.+1) with (t * pow t k). cring_paths.
  Qed.

End Operator.

(** * 3. Examples *)

Example ishomotopyop_at {n k : nat} (U : fvec (R := R) n -> HProp) (x0 : fvec (R := R) n)
  (w : form n k.+1) (Kw : form n k)
  : IsHomotopyOp U x0 w Kw
    = forall x, U x -> forall v,
      is_integral (fun t => pow t k * w (x0 + scalar t (x - x0)) (fprepend (x - x0) v)) 0 1 (Kw x v)
  := idpath.

(** [K] sends the zero form to the zero form. *)
Example ishomotopyop_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n k : nat} (U : fvec (R := R) n -> HProp)
  (x0 : fvec (R := R) n)
  : IsHomotopyOp (k := k) U x0 (fun _ _ => 0) (fun _ _ => 0).
Proof.
  intros x ux v. assert (h01 : (0 : R) ≤ 1) by linarith.
  pose proof (Riemann_integrable_const 0 0 1 h01) as p.
  refine (is_integral_ext (fun _ => 0) _ 0 1 0 _
            (transport (is_integral _ 0 1) _ (RiemannInt_is_integral _ 0 1 p))).
  - intro t. cring_paths.
  - refine (RiemannInt_const 0 0 1 p @ _). change (0 * (1 - 0) = 0 :> R). cring_paths.
Qed.
