(** The partials of [K w] are forms. An integral over [[0, 1]] of a
    family of multilinear alternating maps is multilinear and
    alternating ([integral_isform]). So the integrals of
    Differential/HomotopyOp's [homotopy_op_partials] are forms on [U]
    ([homotopy_op_partials_isform]), and any [Q] that gives [K w]'s
    partials on [U] takes those integrals as values
    ([homotopy_op_partials_value]): the expansion of [d (K w)] by
    Differential/ExtDerivExpand applies to it.

    Original.

    Contents:
    1. Integrals of forms
    2. The partials of [K w] as forms
    3. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Analysis Require Import Derivatives Integral IntegralLinear IntegralRel RadialIntegral OpenVec
  PartialIncrement.
From Quince.Tensor Require Import Multilinear Alternating.
From Quince.Differential Require Import Forms FormPartials VecPrepend PrependAlternating HomotopyOp.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Integrals of forms *)

Section IntegralForm.

  (** [I u = ∫₀¹ F t u dt], with each [F t] multilinear and alternating
      on [[0, 1]], is multilinear and alternating. *)
  Lemma integral_isform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (F : R -> (Fin k -> fvec (R := R) n) -> R)
    (I : (Fin k -> fvec (R := R) n) -> R)
    (hF : forall t, 0 ≤ t -> t ≤ 1
          -> IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) (F t) * IsAlternating (F t))
    (pF : forall u, Riemann_integrable (fun t => F t u) 0 1)
    (hI : forall u, is_integral (fun t => F t u) 0 1 (I u))
    : IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) I * IsAlternating I.
  Proof.
    split; [constructor |].
    - intros u i x y.
      refine (is_integral_unique _ 0 1 _ _ (pF _) (hI _) _).
      refine (is_integral_ext_on _ _ 0 1 _ (Riemann_integrable_plus _ _ 0 1 (pF _) (pF _)) (pF _) _
                (is_integral_plus _ _ 0 1 _ _ (pF _) (pF _) (hI _) (hI _))).
      intros t h0 h1. exact (multilinear_plus (IsMultilinear := fst (hF t h0 h1)) u i x y)^.
    - intros u i r x.
      refine (is_integral_unique _ 0 1 _ _ (pF _) (hI _) _).
      refine (is_integral_ext_on _ _ 0 1 _ (Riemann_integrable_scal r _ 0 1 (pF _)) (pF _) _
                (is_integral_scal r _ 0 1 _ (pF _) (hI _))).
      intros t h0 h1. exact (multilinear_scalar (IsMultilinear := fst (hF t h0 h1)) u i r x)^.
    - intros u a b nab e.
      assert (h01 : (0 : R) ≤ 1) by linarith.
      refine (is_integral_unique _ 0 1 _ _ (pF _) (hI _) _).
      refine (is_integral_ext_on _ _ 0 1 _ (Riemann_integrable_const 0 0 1 h01) (pF _) _
                is_integral_zero).
      intros t h0 h1. exact (snd (hF t h0 h1) u a b nab e)^.
  Qed.

End IntegralForm.

(** * 2. The partials of [K w] as forms *)

Section Partials.

  (** The integrand of [K w]'s partial along [j] at [x]. *)
  Definition homotopy_op_partial_integrand
      {n k : nat} (x0 : fvec (R := R) n) (w : form n k.+1) (P : list (Fin n) -> form n k.+1)
      (j : Fin n) (x : fvec (R := R) n)
    (v : Fin k -> fvec (R := R) n) (t : R) : R
    := pow t k * (t * P [j] (radial_point x0 x t) (fprepend (x - x0) v)
                  + w (radial_point x0 x t) (fprepend (fbasis n j) v)).

  Lemma homotopy_op_partials_isform `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1) (hw : IsFormOn U w)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P) (Q : Fin n -> form n k)
    (hQ : forall x, U x -> forall v j,
            is_integral (homotopy_op_partial_integrand x0 w P j x v) 0 1 (Q j x v))
    (j : Fin n) : IsFormOn U (Q j).
  Proof.
    intros x ux.
    refine (integral_isform (fun t u => (homotopy_op_partial_integrand x0 w P) j x u t) (Q j x) _
              (fun u => homotopy_op_partial_integrable U oU x0 sU w P hP x ux u j)
              (fun u => hQ x ux u j)).
    intros t h0 h1.
    pose proof (snd sU x ux t h0 h1) as ut.
    destruct (hw _ ut) as [mw aw].
    destruct (isformon_partials U oU 1 w P hw hP [j] _ _ ut) as [mp ap].
    unfold homotopy_op_partial_integrand. split; [constructor |].
    - intros u i a b.
      pose proof (multilinear_plus (IsMultilinear := multilinear_fprepend_fixed
                    (P [j] (radial_point x0 x t)) (x - x0)) u i a b) as e1.
      pose proof (multilinear_plus (IsMultilinear := multilinear_fprepend_fixed
                    (w (radial_point x0 x t)) (fbasis n j)) u i a b) as e2.
      cbn beta in e1, e2. rewrite e1, e2. cring_paths.
    - intros u i r a.
      pose proof (multilinear_scalar (IsMultilinear := multilinear_fprepend_fixed
                    (P [j] (radial_point x0 x t)) (x - x0)) u i r a) as e1.
      pose proof (multilinear_scalar (IsMultilinear := multilinear_fprepend_fixed
                    (w (radial_point x0 x t)) (fbasis n j)) u i r a) as e2.
      cbn beta in e1, e2. rewrite e1, e2. change (scalar r ?y) with (r * y). cring_paths.
    - intros u a b nab e.
      rewrite (alternating_fprepend_fixed (P [j] (radial_point x0 x t)) (x - x0) u a b nab e),
        (alternating_fprepend_fixed (w (radial_point x0 x t)) (fbasis n j) u a b nab e).
      cring_paths.
  Qed.

  (** A [Q] that gives [K w]'s partials on [U] has the integrals as values. *)
  Lemma homotopy_op_partials_value `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
      (x0 : fvec (R := R) n) (sU : IsStarShaped U x0) (w : form n k.+1) (hw : IsFormOn U w)
      (P : list (Fin n) -> form n k.+1) (hP : IsFormPartialsOn U 1 w P)
      (Kw : form n k) (hK : IsHomotopyOp U x0 w Kw)
    (Q : Fin n -> form n k)
    (hQ : forall x, U x -> forall v j, rpartial (fun y => Kw y v) x j (Q j x v))
    : forall x, U x -> forall v j,
      is_integral (homotopy_op_partial_integrand x0 w P j x v) 0 1 (Q j x v).
  Proof.
    intros x ux v j.
    destruct (homotopy_op_partials_exist U oU x0 sU w P hP) as [Q' hQ'].
    pose proof (homotopy_op_partials U oU x0 sU w P hP hw Kw hK x ux v j _ (hQ' x ux v j)) as d.
    rewrite (uniqueness_limite _ _ _ _ (hQ x ux v j) d). exact (hQ' x ux v j).
  Qed.

End Partials.

(** * 3. Examples *)

(** At [t = 0] the integrand is read at [x₀ + 0 (x - x₀)]. *)
Example homotopy_op_partial_integrand_at {n k : nat} (x0 : fvec (R := R) n) (w : form n k.+1)
  (P : list (Fin n) -> form n k.+1) (j : Fin n) (x : fvec (R := R) n)
  (v : Fin k -> fvec (R := R) n)
  : homotopy_op_partial_integrand x0 w P j x v 0
    = pow 0 k * (0 * P [j] (radial_point x0 x 0) (fprepend (x - x0) v)
                 + w (radial_point x0 x 0) (fprepend (fbasis n j) v))
  := idpath.
