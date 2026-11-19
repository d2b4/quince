(** Stokes's theorem in one chart with boundary. Let [Vc] be open in the half-space
    [x₀ ≤ 0], [a] an [n]-form read on [Vc] and [Da] its exterior derivative there
    ([IsHalfExtDeriv]). If [a] vanishes on [Vc] off the closed ball [|x - c|² ≤ s],
    and on the larger ball [|x - c|² < r], whose part in the half-space lies in [Vc],
    one form [F] on an open [W] extends [a], then
    [∫_{Vc} Da = ∫_{Vc ∩ {x₀ = 0}} a] ([stokes_half_chart]).

    Differential/FormCutoff's [χ F], with [χ] a plateau between [s] and [r], is a
    form on all of [Rⁿ⁺¹] with compact support, so Differential/StokesHalf's
    [stokes_halfspace] applies to it. The two sides of that theorem are the two sides
    here. Where [|x - c|²] is near [s] or below, [χ] is [1] and [χ F] is [F], so its
    derivative is [Da] ([ishalfextderiv_value]). Beyond, [a] vanishes on [Vc] near
    [x], so the partials of any extension vanish at [x], on the boundary as well
    ([halfextension_partial_eq]), and [Da] and [d (χ F)] are both [0].

    Original, following Sjamaar, *Manifolds and Differential Forms*, revised edition
    (2017), proof of Theorem 9.9, step 2, p. 120, the third equality
    [∫_{Uᵢ ∩ Hⁿ} d ψᵢ*(α) = ∫_{Uᵢ ∩ ∂Hⁿ} ψᵢ*(α)]: "the third equality uses step 1". Read on the
    rendered page. The half-space is Michor's, so no sign appears. Here the form is
    supported where one extension serves, which a partition of unity fine enough can
    arrange; Sjamaar's [αᵢ = λᵢ α] is supported in a chart, and its smoothness on
    [Uᵢ ∩ Hⁿ] is taken as given.

    Contents:
    1. Where the derivative vanishes
    2. The two integrands
    3. The theorem

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Notations Projective CRingTactic.
From Quince.Reals Require Import Axioms Derived.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteSum.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives OpenVec.
From Quince.Topology Require Import RealMetric.
From Quince.Measure Require Import Borel Integrable IndicatorReal VecSigma LebesgueVec.
From Quince.Tensor Require Import IteratedPartialsOpen WedgeOne.
From Quince.Differential Require Import SmoothPlateau FormCutoff HalfSpace HalfExtDeriv Forms
  FormPartials ExtDeriv ExtDerivExpand VecPrepend StokesHalf.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

#[local] Existing Instance open_R.
#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance BoxContinuous.open_vec.

Section Chart.

  Context {n : nat} (Vc : fvec (R := R) n.+1 -> HProp) (a : form n.+1 n) (Da : form n.+1 n.+1)
    (W : fvec (R := R) n.+1 -> HProp) (oW : IsOpenVec W) (F : form n.+1 n)
    (P : list (Fin n.+1) -> form n.+1 n) (hF : IsFormOn W F) (c : fvec (R := R) n.+1) (s r : R)
    (hW : forall x, dot (x - c) (x - c) < r -> W x)
    (hsupp : forall x v, Vc x -> s < dot (x - c) (x - c) -> a x v = 0).

  Local Notation u x := (dot (x - c) (x - c)).
  Local Notation full := (fun _ : fvec (R := R) n.+1 => Build_HProp Unit).
  Local Notation bas := (fun i : Fin n.+1 => fbasis n.+1 i).

  (** * 1. Where the derivative vanishes *)

  Lemma ext_deriv_basis_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (U : fvec (R := R) n.+1 -> HProp) (D : Fin n.+1 -> form n.+1 n)
    (hD : forall j, IsFormOn U (D j)) (x : fvec (R := R) n.+1) (ux : U x)
    (h : forall j v, D j x v = 0)
    : ext_deriv D x bas = 0.
  Proof.
    rewrite (ext_deriv_basis _ _ hD x ux).
    refine (sum_fin_ext _ _ (fun _ => 0) (fun i => _) @ sum_fin_zero _).
    rewrite (h i). cring_paths.
  Qed.

  (** Past [s], every extension's partials vanish at a point of [Vc]. *)
  Lemma extension_partial_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (oV : IsOpenHalf Vc) (x : fvec (R := R) n.+1) (vx : Vc x) (hs : s < u x)
    (W' : fvec (R := R) n.+1 -> HProp) (F' : form n.+1 n) (P' : list (Fin n.+1) -> form n.+1 n)
    (hE : IsHalfExtension Vc a x W' F' P') (j : Fin n.+1) (v : Fin n -> fvec (R := R) n.+1)
    : P' (j :: nil) x v = 0.
  Proof.
    pose proof (far_open c s x hs) as h. strip_truncations. destruct h as [t [pt ht]].
    exact (halfextension_partial_eq Vc a oV x vx W' F' P' hE j v (fun _ => 0) 0 t pt
             (fun k hk ak => (hsupp _ v ak (ht k hk))^) (derivable_pt_lim_const 0 _)).
  Qed.

  Lemma da_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (oV : IsOpenHalf Vc) (hDa : IsHalfExtDeriv Vc a Da) (x : fvec (R := R) n.+1) (vx : Vc x)
    (hs : s < u x)
    : Da x bas = 0.
  Proof.
    pose proof (hDa x vx) as h. strip_truncations. destruct h as [W' [F' [P' [hE e]]]].
    rewrite e.
    destruct hE as [[oW' wx] [[hF' hP'] ea]].
    refine (ext_deriv_basis_zero W' (fun j => P' (j :: nil))
              (fun j => isformon_partials W' oW' 1 F' P' hF' hP' (j :: nil) (leq_refl 1)) x wx _).
    intros j v. exact (extension_partial_zero oV x vx hs W' F' P' ((oW', wx), ((hF', hP'), ea)) j v).
  Qed.

  (** * 2. The two integrands *)

  Context (a0 b0 : R) (hsa : s < a0) (hab : a0 < b0) (hbr : b0 < r)
    (Q : list (Fin n.+1) -> fvec (R := R) n.+1 -> R) (cQ : PartialsContinuousOn full 1 Q).

  Local Notation G := (cut_form c a0 b0 F).
  Local Notation D := (cut_partials c a0 b0 F P Q).

  Lemma far_of_r `{ua : Univalence} (x : fvec (R := R) n.+1) (hx : r ≤ u x) : far_set c b0 x.
  Proof. exact (Rlt_le_trans _ _ _ hbr hx). Qed.

  Lemma isformon_d `{lem : ExcludedMiddle} `{ua : Univalence}
      (hP : IsFormPartialsOn W 1 F P) (hQ : IsIteratedPartialsOn full 1 (ball_plateau c a0 b0) Q)
      (j : Fin n.+1) : IsFormOn full (D (j :: nil)).
  Proof.
    exact (isformon_partials full isopenvec_full 1 G D
             (cut_isformon c a0 b0 r hbr W hW F hF)
             (cut_ispartials c a0 b0 r hbr W oW hW F P Q cQ hP hQ) (j :: nil) (leq_refl 1)).
  Qed.

  Lemma d_far `{lem : ExcludedMiddle} `{ua : Univalence}
      (hP : IsFormPartialsOn W 1 F P) (hQ : IsIteratedPartialsOn full 1 (ball_plateau c a0 b0) Q)
      (x : fvec (R := R) n.+1) (hx : far_set c b0 x)
    : ext_deriv (fun j => D (j :: nil)) x bas = 0.
  Proof.
    exact (ext_deriv_basis_zero full (fun j => D (j :: nil)) (isformon_d hP hQ) x tt
             (fun j v => cut_partials_far c a0 b0 F P Q hQ x hx j nil v)).
  Qed.

  (** The derivative of the cut-off is [Da] on [Vc]. *)
  Lemma d_on_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      (oV : IsOpenHalf Vc) (hP : IsFormPartialsOn W 1 F P)
      (hFa : forall z v, W z -> Vc z -> F z v = a z v)
      (hQ : IsIteratedPartialsOn full 1 (ball_plateau c a0 b0) Q)
      (hDa : IsHalfExtDeriv Vc a Da) (x : fvec (R := R) n.+1) (vx : Vc x)
    : ext_deriv (fun j => D (j :: nil)) x bas = Da x bas.
  Proof.
    destruct (Rle_lt_dec a0 (u x)) as [h | h].
    - assert (hs : s < u x) by exact (Rlt_le_trans _ _ _ hsa h).
      rewrite (da_zero oV hDa x vx hs).
      refine (ext_deriv_basis_zero full (fun j => D (j :: nil)) (isformon_d hP hQ) x tt (fun j v => _)).
      destruct (in_domain_or_far c b0 r hbr W hW x) as [wx | fx].
      + change (Q (j :: nil) x * F x v + ball_plateau c a0 b0 x * P (j :: nil) x v = 0).
        rewrite (hFa x v wx vx), (hsupp x v vx hs),
          (extension_partial_zero oV x vx hs W F P ((oW, wx), ((hF, hP), hFa)) j v).
        cring_paths.
      + exact (cut_partials_far c a0 b0 F P Q hQ x fx j nil v).
    - assert (wx : W x) by (apply hW; linarith).
      rewrite (ishalfextderiv_value Vc a oV Da hDa x vx W F P ((oW, wx), ((hF, hP), hFa))).
      refine (ap (fun f => f bas) (ext_deriv_at _ _ x (fun j => path_forall _ _ (fun v => _)))).
      exact (cut_partials_near c a0 b0 hab F P Q hQ x h j nil v).
  Qed.

  Lemma integrand_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      (oV : IsOpenHalf Vc) (hP : IsFormPartialsOn W 1 F P)
      (hFa : forall z v, W z -> Vc z -> F z v = a z v)
      (hV : forall x, dot (x - c) (x - c) < r -> halfspace n x -> Vc x)
      (hQ : IsIteratedPartialsOn full 1 (ball_plateau c a0 b0) Q)
      (hDa : IsHalfExtDeriv Vc a Da) (x : fvec (R := R) n.+1)
    : rind Vc x * Da x bas = rind (halfspace n) x * ext_deriv (fun j => D (j :: nil)) x bas.
  Proof.
    destruct (LEM (Vc x) _) as [vx | nvx].
    - rewrite (rind_in _ x vx), (rind_in _ x (fst oV x vx)), (d_on_chart oV hP hFa hQ hDa x vx). reflexivity.
    - rewrite (rind_out _ x nvx).
      destruct (Rle_lt_dec r (u x)) as [h | h].
      + rewrite (d_far hP hQ x (far_of_r x h)). cring_paths.
      + rewrite (rind_out (halfspace n) x (fun hx => nvx (hV x h hx))). cring_paths.
  Qed.

  Lemma integrand_boundary `{lem : ExcludedMiddle} `{ua : Univalence}
      (hFa : forall z v, W z -> Vc z -> F z v = a z v)
      (hV : forall x, dot (x - c) (x - c) < r -> halfspace n x -> Vc x) (t : fvec (R := R) n)
    : G (fprepend 0 t) (fun q => fbasis n.+1 (fskip n fin_zero q))
      = rind (fun t' => Vc (fprepend 0 t')) t
        * a (fprepend 0 t) (fun q => fbasis n.+1 (fskip n fin_zero q)).
  Proof.
    set (y := fprepend 0 t). set (v := fun q => fbasis n.+1 (fskip n fin_zero q)).
    destruct (LEM (Vc y) _) as [vy | nvy].
    - rewrite (rind_in (fun t' => Vc (fprepend 0 t')) t vy).
      assert (e1 : 1 * a y v = a y v) by cring_paths. rewrite e1.
      destruct (Rle_lt_dec (u y) s) as [h | h].
      + assert (hn : near_set c a0 y) by exact (Rle_lt_trans _ _ _ h hsa).
        rewrite (cut_form_near c a0 b0 hab F y hn v).
        apply hFa; [apply hW | exact vy].
        exact (Rlt_trans _ _ _ hn (Rlt_trans _ _ _ hab hbr)).
      + rewrite (hsupp y v vy h).
        destruct (in_domain_or_far c b0 r hbr W hW y) as [wy | fy].
        * unfold cut_form. rewrite (hFa y v wy vy), (hsupp y v vy h). cring_paths.
        * exact (cut_form_far c a0 b0 F y fy v).
    - rewrite (rind_out (fun t' => Vc (fprepend 0 t')) t nvy).
      assert (e1 : 0 * a y v = 0) by cring_paths. rewrite e1.
      destruct (Rle_lt_dec r (u y)) as [h | h].
      + exact (cut_form_far c a0 b0 F y (far_of_r y h) v).
      + apply Empty_rec, nvy. apply (hV y h). change (fprepend (0 : R) t fin_zero ≤ 0).
        rewrite fprepend_zero. exact (Rle_refl 0).
  Qed.

End Chart.

(** * 3. The theorem *)

Section OneChart.

  Context `{HasTrChoice 0 nat}.

  (** Sjamaar's third equality, for a form supported where one extension serves. *)
  Theorem stokes_half_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (Vc : fvec (R := R) n.+1 -> HProp)
    (oV : IsOpenHalf Vc) (a : form n.+1 n) (Da : form n.+1 n.+1)
    (hDa : IsHalfExtDeriv Vc a Da)
    (W : fvec (R := R) n.+1 -> HProp) (oW : IsOpenVec W) (F : form n.+1 n)
    (P : list (Fin n.+1) -> form n.+1 n) (hF : IsFormOn W F)
    (hP : IsFormPartialsOn W 1 F P) (hFa : forall z v, W z -> Vc z -> F z v = a z v)
    (c : fvec (R := R) n.+1) (s r : R) (hsr : s < r)
    (hW : forall x, dot (x - c) (x - c) < r -> W x)
    (hV : forall x, dot (x - c) (x - c) < r -> halfspace n x -> Vc x)
    (hsupp : forall x v, Vc x -> s < dot (x - c) (x - c) -> a x v = 0)
    : integral (lebesgue_vec n.+1) (fun x => rind Vc x * Da x (fun i => fbasis n.+1 i))
      = integral (lebesgue_vec n)
          (fun t => rind (fun t' => Vc (fprepend 0 t')) t
                    * a (fprepend 0 t) (fun q => fbasis n.+1 (fskip n fin_zero q))).
  Proof.
    set (a0 := s + (r - s) / 3). set (b0 := s + (r - s) / 3 + (r - s) / 3).
    assert (hsa : s < a0) by (unfold a0; linarith).
    assert (hab : a0 < b0) by (unfold a0, b0; linarith).
    assert (hbr : b0 < r) by (unfold b0; linarith).
    pose proof (ball_plateau_smooth c a0 b0 hab) as hs. strip_truncations.
    destruct hs as [Q hQ]. destruct (hQ 1%nat) as [hQ1 cQ1].
    refine (ap (integral _) (path_forall _ _ (fun x => _)) @ _ @
              ap (integral _) (path_forall _ _ (fun t => _))).
    - exact (integrand_chart Vc a Da W oW F P hF c s r hW hsupp a0 b0 hsa hab hbr Q cQ1 oV hP
               hFa hV hQ1 hDa x).
    - exact (stokes_halfspace (cut_form c a0 b0 F) (cut_partials c a0 b0 F P Q)
               (cut_isformon c a0 b0 r hbr W hW F hF)
               (cut_ispartials c a0 b0 r hbr W oW hW F P Q cQ1 hP hQ1)
               (cut_compact c a0 b0 r hab hbr F)).
    - exact (integrand_boundary Vc a W F c s r hW hsupp a0 b0 hsa hab hbr hFa hV t).
  Qed.

End OneChart.
