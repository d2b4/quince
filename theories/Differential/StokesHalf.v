(** Stokes's theorem on the half-space. For a compactly supported [C¹] [n]-form
    [w] on [R^(n+1)], [∫_{x₀ ≤ 0} d w = ∫ w(0, t)] on [e₁, …, eₙ]
    ([stokes_halfspace]), with no sign, and [∫ d w = 0] ([stokes_compact_support]).
    Over a box containing the support, [Differential/StokesBoxGeneral] leaves only
    the face [x₀ = 0] ([Differential/CompactSupportForm]).

    Original, following Sjamaar, *Manifolds and Differential Forms*, revised edition
    (2017), Theorem 9.9, step 1 (p. 119), and Michor, *Topics in Differential Geometry*
    (2008), author's PDF, 10.11 (p. 129). Sjamaar's half-space is [t_n ≥ 0], and has
    the sign [(-1)ⁿ]; Michor's [x₀ ≤ 0], kept here, has none.

    Contents:
    1. The two boxes
    2. The theorems

    Layer: Differential.
    Dependencies: Forms, FormPartials, ExtDeriv, ExtDerivExpand, VecInsert, VecPrepend,
    PrependAlternating, HalfSpace, StokesBoxGeneral, CompactSupportForm; Tensor WedgeOne;
    Measure SigmaAlgebra, MeasurableMap, Borel, MeasurableReal, Measure, Integrable, Integral,
    IndicatorReal, VecSigma, VecGrid, LebesgueVec, BoxContinuous; Topology Space,
    RealMetric, CompactBox; Algebra FreeModule, Module; Combinatorics ListSum, FiniteSum;
    Reals Axioms, Derived, Ring, Order, Inequalities, Abs, Pow; Hierarchy List, FinSets,
    Operations, Notations, Projective; HoTT Basics, Types, Truncations, ExcludedMiddle,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Projective.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs Dist Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import Space RealMetric CompactBox.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel MeasurableReal Measure Integrable Integral
  IndicatorReal VecSigma VecGrid LebesgueVec BoxContinuous.
From Quince.Tensor Require Import WedgeOne.
From Quince.Differential Require Import Forms FormPartials ExtDeriv ExtDerivExpand VecInsert VecPrepend
  PrependAlternating HalfSpace StokesBoxGeneral CompactSupportForm.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance BoxContinuous.open_vec.

(** * 1. The two boxes *)

Section Stokes.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat} {n : nat}
    (w : form n.+1 n) (P : list (Fin n.+1) -> form n.+1 n)
    (hw : IsFormOn (fun _ => Build_HProp Unit) w)
    (hP : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w P)
    (r : R) (hr : forall x, (vec_box (fun _ => - r) (fun _ => r) x -> Empty) -> forall v, w x v = 0)
    (s : R) (h1 : r + 1 ≤ s) (h2 : - r + 1 ≤ s).

  Local Notation ext_deriv_vanishes := (ext_deriv_vanishes w P hw hP r hr s h1 h2).
  Local Notation face_hi := (face_hi w r hr s h1 h2).
  Local Notation face_lo := (face_lo w r hr s h1 h2).
  Local Notation slice_vanishes := (slice_vanishes w r hr s h1 h2).

  Theorem stokes_compact_box
    : integral (lebesgue_vec n.+1)
        (fun x => ext_deriv (fun j => P (j :: nil)) x (fun i => fbasis n.+1 i)) = 0.
  Proof.
    pose proof (ismeasure_lebesgue_vec n).
    assert (hab : forall j : Fin n.+1, (fun _ => - s) j ≤ (fun _ => s) j).
    { intro j. cbn beta. pose proof (s_pos r s h1 h2). linarith. }
    transitivity (integral (lebesgue_vec n.+1)
        (fun x => rind (vec_box (fun _ => - s) (fun _ => s)) x
                  * ext_deriv (fun j => P (j :: nil)) x (fun i => fbasis n.+1 i))).
    { apply ap, path_forall. intro x.
      destruct (LEM (vec_box (fun _ => - s) (fun _ => s) x) _) as [p | p].
      - rewrite (rind_in _ _ p). ring_paths.
      - rewrite (rind_out _ _ p), (ext_deriv_vanishes x p). ring_paths. }
    rewrite (stokes_box w P hw hP _ _ hab).
    refine (sum_fin_ext _ _ (fun _ => 0) (fun i => _) @ sum_fin_zero _).
    assert (e : (fun t => rind (vec_box (fun q : Fin n => - s) (fun q : Fin n => s)) t
                  * (w (vec_insert n i s t) (fun l => fbasis n.+1 (fskip n i l))
                     - w (vec_insert n i (- s) t) (fun l => fbasis n.+1 (fskip n i l))))
                = fun _ => 0).
    { apply path_forall. intro t. rewrite (face_hi _ t), (face_lo _ t). ring_paths. }
    cbn beta. rewrite e, integral_zero; [| exact _]. ring_paths.
  Qed.

  (** The box [[-s, 0] × [-s, s]ⁿ]; only its face [x₀ = 0] carries [w]. *)
  Theorem stokes_half_box
    : integral (lebesgue_vec n.+1)
        (fun x => rind (halfspace n) x * ext_deriv (fun j => P (j :: nil)) x (fun i => fbasis n.+1 i))
      = integral (lebesgue_vec n) (fun t => w (fprepend 0 t) (fun q => fbasis n.+1 (fskip n fin_zero q))).
  Proof.
    pose proof (ismeasure_lebesgue_vec n).
    pose proof (s_pos r s h1 h2) as ps.
    pose (b := fprepend (0 : R) (fun _ : Fin n => s)).
    assert (b0 : b fin_zero = 0) by exact (fprepend_zero _ _).
    assert (bq : forall q, b (fskip n fin_zero q) = s) by exact (fprepend_skip _ _).
    assert (hab : forall j : Fin n.+1, (fun _ => - s) j ≤ b j).
    { refine (fskip_cases n fin_zero _ _ _).
      - cbn beta. rewrite b0. linarith.
      - intro q. cbn beta. rewrite bq. linarith. }
    transitivity (integral (lebesgue_vec n.+1)
        (fun x => rind (vec_box (fun _ => - s) b) x
                  * ext_deriv (fun j => P (j :: nil)) x (fun i => fbasis n.+1 i))).
    { apply ap, path_forall. intro x.
      destruct (LEM (vec_box (fun _ => - s) b x) _) as [p | p].
      - assert (hx : halfspace n x).
        { pose proof (snd (p fin_zero)) as c. rewrite b0 in c. exact c. }
        rewrite (rind_in _ _ p), (rind_in _ _ hx). reflexivity.
      - rewrite (rind_out _ _ p).
        destruct (LEM (halfspace n x) _) as [hx | hx].
        + refine (ap _ (ext_deriv_vanishes x (fun hb => p _)) @ _ @ _); [| reflexivity | ring_paths].
          refine (fskip_cases n fin_zero _ _ _).
          * refine (fst (hb fin_zero), _). rewrite b0. exact hx.
          * intro q. refine (fst (hb _), _). rewrite bq. exact (snd (hb _)).
        + rewrite (rind_out _ _ hx). reflexivity. }
    assert (z : forall q : Fin n, pow (- 1) (fin_to_nat (fskip n fin_zero q))
              * integral (lebesgue_vec n)
                  (fun t => rind (vec_box (fun _ => - s) (fun l => b (fskip n (fskip n fin_zero q) l))) t
                     * (w (vec_insert n (fskip n fin_zero q) (b (fskip n fin_zero q)) t)
                          (fun l => fbasis n.+1 (fskip n (fskip n fin_zero q) l))
                        - w (vec_insert n (fskip n fin_zero q) (- s) t)
                          (fun l => fbasis n.+1 (fskip n (fskip n fin_zero q) l)))) = 0).
    { intro q. rewrite bq.
      assert (e : forall t, rind (vec_box (fun _ : Fin n => - s) (fun l => b (fskip n (fskip n fin_zero q) l))) t
                    * (w (vec_insert n (fskip n fin_zero q) s t)
                         (fun l => fbasis n.+1 (fskip n (fskip n fin_zero q) l))
                       - w (vec_insert n (fskip n fin_zero q) (- s) t)
                         (fun l => fbasis n.+1 (fskip n (fskip n fin_zero q) l))) = 0).
      { intro t. rewrite (face_hi _ t), (face_lo _ t). ring_paths. }
      rewrite (path_forall _ _ e), integral_zero; [ring_paths | exact _]. }
    rewrite (stokes_box w P hw hP _ _ hab), sum_fin_first.
    rewrite (sum_fin_ext _ _ (fun _ => 0) z), sum_fin_zero.
    rewrite Fin.path_nat_fin_zero, pow_0.
    assert (eb : (fun q => b (fskip n fin_zero q)) = fun _ => s) by exact (path_forall _ _ bq).
    rewrite eb, b0.
    assert (e : forall t, rind (vec_box (fun q : Fin n => - s) (fun _ => s)) t
                  * (w (vec_insert n fin_zero 0 t) (fun l => fbasis n.+1 (fskip n fin_zero l))
                     - w (vec_insert n fin_zero (- s) t) (fun l => fbasis n.+1 (fskip n fin_zero l)))
                = w (fprepend 0 t) (fun q => fbasis n.+1 (fskip n fin_zero q))).
    { intro t. rewrite (face_lo _ t), vec_insert_first.
      destruct (LEM (vec_box (fun q : Fin n => - s) (fun _ => s) t) _) as [p | p].
      - rewrite (rind_in _ _ p). ring_paths.
      - rewrite (rind_out _ _ p), (slice_vanishes t p). ring_paths. }
    rewrite (path_forall _ _ e). ring_paths.
  Qed.

End Stokes.

(** * 2. The theorems *)

Section Theorems.

  Context `{Univalence} `{ExcludedMiddle} `{HasTrChoice 0 nat}.

  (** Sjamaar's step 1, with Michor's half-space. *)
  Theorem stokes_halfspace {n : nat} (w : form n.+1 n) (P : list (Fin n.+1) -> form n.+1 n)
    (hw : IsFormOn (fun _ => Build_HProp Unit) w)
    (hP : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w P) (hs : HasCompactSupport w)
    : integral (lebesgue_vec n.+1)
        (fun x => rind (halfspace n) x * ext_deriv (fun j => P (j :: nil)) x (fun i => fbasis n.+1 i))
      = integral (lebesgue_vec n) (fun t => w (fprepend 0 t) (fun q => fbasis n.+1 (fskip n fin_zero q))).
  Proof.
    strip_truncations. destruct hs as [r hr].
    destruct (le_abs_both r) as [a1 a2].
    exact (stokes_half_box w P hw hP r hr (Rabs r + 1) (Rplus_le_compat_r _ _ 1 a1)
             (Rplus_le_compat_r _ _ 1 a2)).
  Qed.

  (** The interior case: no boundary, no term. *)
  Theorem stokes_compact_support {n : nat} (w : form n.+1 n) (P : list (Fin n.+1) -> form n.+1 n)
    (hw : IsFormOn (fun _ => Build_HProp Unit) w)
    (hP : IsFormPartialsOn (fun _ => Build_HProp Unit) 1 w P) (hs : HasCompactSupport w)
    : integral (lebesgue_vec n.+1)
        (fun x => ext_deriv (fun j => P (j :: nil)) x (fun i => fbasis n.+1 i)) = 0.
  Proof.
    strip_truncations. destruct hs as [r hr].
    destruct (le_abs_both r) as [a1 a2].
    exact (stokes_compact_box w P hw hP r hr (Rabs r + 1) (Rplus_le_compat_r _ _ 1 a1)
             (Rplus_le_compat_r _ _ 1 a2)).
  Qed.

End Theorems.
