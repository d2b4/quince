(** Differential forms on an atlas with boundary, as families of readings. A form
    ([half_form]) is a form on [Rⁿ⁺¹] for each chart; it is a form on the atlas ([IsHalfForm]) when
    each reading is alternating and multilinear on [Vcᵢ], and two readings are related by the half
    Jacobian of the transition, boundary points included. It is smooth ([IsSmoothHalfForm]) when near
    each point of [Vcᵢ] its reading is the restriction of a form with smooth coefficients on an open
    set of [Rⁿ⁺¹]. Sums and multiples by functions, smooth on the atlas
    ([IsHalfSmoothFunction]), keep all of this. Support is read through the charts
    ([IsHalfSupportedIn]). A tangent space of derivations, as [Differential/ManifoldForm] uses
    without boundary, is not built here: the integral and Stokes's theorem ask only the readings.

    Original. Michor, *Topics in Differential Geometry* (2008), author's PDF, 10.8 (p. 128), for
    charts with boundary and smooth maps as local restrictions; Sjamaar, *Manifolds and
    Differential Forms*, revised edition (2017), Theorem 9.9, for forms on a manifold with boundary.

    Contents:
    1. Forms through the charts
    2. Smooth functions and smooth forms
    3. Sums and multiples
    4. Support

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Update Subsets CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule MatrixRing.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Topology Require Import Space Compact.
From Quince.Tensor Require Import Multilinear Alternating.
From Quince.Differential Require Import CkOn SmoothOn Atlas Forms HalfJacobian HalfAtlas
  HalfHull.

Local Open Scope hierarchy_scope.

(** * 1. Forms through the charts *)

(** A pointwise multiple of a form on [U] is a form on [U]. *)
Lemma isformon_scale `{ua : Univalence}
    `{Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (c : fvec (R := R) n -> R)
  (w : form n k) (hw : IsFormOn U w) : IsFormOn U (fun y v => c y * w y v).
Proof.
  intros y uy. destruct (hw y uy) as [hm ha]. split.
  - constructor.
    + intros v i a b.
      refine (ap (mult (c y)) (multilinear_plus (f := w y) v i a b) @ _). cring_paths.
    + intros v i t a.
      refine (ap (mult (c y)) (multilinear_scalar (f := w y) v i t a) @ _).
      change (c y * (t * w y (update v i a)) = t * (c y * w y (update v i a))). cring_paths.
  - intros v a b q e. cbn beta. rewrite (alternating_eq (w y) v a b q e). cring_paths.
Qed.

Lemma isformon_sum `{ua : Univalence}
    `{Funext} {n k : nat} (U : fvec (R := R) n -> HProp) (a b : form n k)
  (ha : IsFormOn U a) (hb : IsFormOn U b) : IsFormOn U (fun y v => a y v + b y v).
Proof.
  intros y uy. destruct (ha y uy) as [ma aa], (hb y uy) as [mb ab]. split.
  - constructor.
    + intros v i s t.
      refine (ap011 plus (multilinear_plus (f := a y) v i s t)
                (multilinear_plus (f := b y) v i s t) @ _). cring_paths.
    + intros v i c s.
      refine (ap011 plus (multilinear_scalar (f := a y) v i c s)
                (multilinear_scalar (f := b y) v i c s) @ _).
      change (c * a y (update v i s) + c * b y (update v i s)
              = c * (a y (update v i s) + b y (update v i s))).
      cring_paths.
  - intros v s t q e. cbn beta.
    rewrite (alternating_eq (a y) v s t q e), (alternating_eq (b y) v s t q e). cring_paths.
Qed.

Section HalfForm.

  Context `{Funext} {M : Type} `{Open M} {n : nat} {I : Type} (Uc : I -> M -> HProp)
    (phi : I -> M -> fvec (R := R) n.+1) (psi : I -> fvec (R := R) n.+1 -> M)
    (Vc : I -> fvec (R := R) n.+1 -> HProp).

  Local Notation vec := (fvec (R := R) n.+1).
  Local Notation dom := (half_transition_dom Uc psi Vc).
  Local Notation tau := (half_transition_map phi psi).

  Definition half_form (k : nat) : Type := I -> form n.+1 k.

  (** The readings agree through the transitions, [ω_α = (u_β ∘ u_α⁻¹)^* ω_β], at boundary points
      through the half Jacobian. *)
  Definition IsHalfForm {k : nat} (w : half_form k) : Type
    := prod (forall i, IsFormOn (Vc i) (w i))
         (forall i j y, dom i j y -> forall J, HasHalfJacobian (dom i j) (tau i j) y J
            -> forall v : Fin k -> vec, w i y v = w j (tau i j y) (fun a => matrix_apply J (v a))).

  Example ishalfform_zero `{ua : Univalence} {k : nat} : IsHalfForm (k := k) (fun _ _ _ => 0).
  Proof.
    refine (fun i y _ => _, fun _ _ _ _ _ _ _ => idpath). split.
    - constructor; intros; cbn beta; [cring_paths | change (0 = r * 0 :> R); cring_paths].
    - intros v a b q e. reflexivity.
  Qed.

  (** * 2. Smooth functions and smooth forms *)

  Definition IsHalfSmoothFunction `{lem : ExcludedMiddle} `{ua : Univalence} (f : M -> R) : Type
    := forall i, IsSmoothHalfFun (Vc i) (fun y => f (psi i y)).

  Example ishalfsmoothfunction_const `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : R) : IsHalfSmoothFunction (fun _ => c)
    := fun i => issmoothhalffun_const (Vc i) c.

  Lemma ishalfsmoothfunction_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : M -> R) (hf : IsHalfSmoothFunction f)
    (hg : IsHalfSmoothFunction g) : IsHalfSmoothFunction (fun z => f z * g z).
  Proof. exact (fun i => issmoothhalffun_mult (Vc i) _ _ (hf i) (hg i)). Qed.

  Lemma ishalfsmoothfunction_one_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (g : M -> R) (hg : IsHalfSmoothFunction g)
    : IsHalfSmoothFunction (fun z => 1 - g z).
  Proof. exact (fun i => issmoothhalffun_one_minus (Vc i) _ (hg i)). Qed.

  (** Near each point of the chart's image, the reading is the restriction of a form on an open set
      of [Rⁿ⁺¹] with smooth coefficients. *)
  Definition IsHalfSmoothAt `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (a : form n.+1 k) (B : vec -> HProp) (y : vec)
    (W : vec -> HProp) (F : form n.+1 k) : Type
    := prod (prod (IsOpenVec W) (W y))
         (prod (prod (IsFormOn W F) (forall v, IsSmoothOn W (fun z => F z v)))
            (forall z v, W z -> B z -> F z v = a z v)).

  Definition IsSmoothHalfForm `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : half_form k) : Type
    := forall i y, Vc i y -> merely {W : vec -> HProp & {F : form n.+1 k
         & IsHalfSmoothAt (w i) (Vc i) y W F}}.

  Example issmoothhalfform_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} : IsSmoothHalfForm (k := k) (fun _ _ _ => 0).
  Proof.
    intros i y _. refine (tr ((fun _ => Build_HProp Unit); ((fun _ _ => 0); ((isopenvec_full, tt), _)))).
    refine ((fun _ _ => _, fun v => issmoothon_const _ isopenvec_full 0), fun _ _ _ _ => idpath).
    split.
    - constructor; intros; cbn beta; [cring_paths | change (0 = r * 0 :> R); cring_paths].
    - intros v a b q e. reflexivity.
  Qed.

  (** * 3. Sums and multiples *)

  Definition hform_plus {k : nat} (a b : half_form k) : half_form k
    := fun i y v => a i y v + b i y v.

  (** The multiple by a function on [M], read through each chart. *)
  Definition hform_mult {k : nat} (f : M -> R) (w : half_form k) : half_form k
    := fun i y v => f (psi i y) * w i y v.

  Example hform_plus_at {k : nat} (a b : half_form k) (i : I) (y : vec) (v : Fin k -> vec)
    : hform_plus a b i y v = a i y v + b i y v
    := idpath.

  Example hform_mult_at {k : nat} (f : M -> R) (w : half_form k) (i : I) (y : vec)
    (v : Fin k -> vec)
    : hform_mult f w i y v = f (psi i y) * w i y v
    := idpath.

  Lemma ishalfform_plus `{ua : Univalence}
      {k : nat} (a b : half_form k) (ha : IsHalfForm a) (hb : IsHalfForm b)
    : IsHalfForm (hform_plus a b).
  Proof.
    refine (fun i => isformon_sum (Vc i) _ _ (fst ha i) (fst hb i), _).
    intros i j y hy J hJ v. unfold hform_plus.
    rewrite (snd ha i j y hy J hJ v), (snd hb i j y hy J hJ v). reflexivity.
  Qed.

  (** The two charts name one point. *)
  Lemma half_psi_tau `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc}
      (i j : I) (y : vec) (hy : dom i j y) : psi j (tau i j y) = psi i y.
  Proof. exact (hchart_left (IsHalfChart := hatlas_chart j) _ (snd hy)). Qed.

  Lemma ishalfform_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsHalfAtlas Uc phi psi Vc} {k : nat} (f : M -> R) (w : half_form k) (hw : IsHalfForm w)
    : IsHalfForm (hform_mult f w).
  Proof.
    refine (fun i => isformon_scale (Vc i) _ _ (fst hw i), _).
    intros i j y hy J hJ v. unfold hform_mult.
    rewrite (snd hw i j y hy J hJ v), (half_psi_tau i j y hy). reflexivity.
  Qed.

  Lemma issmoothhalfform_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (a b : half_form k) (ha : IsSmoothHalfForm a)
    (hb : IsSmoothHalfForm b) : IsSmoothHalfForm (hform_plus a b).
  Proof.
    intros i y vy. pose proof (ha i y vy) as h1. pose proof (hb i y vy) as h2. strip_truncations.
    destruct h1 as [W [F [[oW wy] [[fF sF] eF]]]], h2 as [W' [G [[oW' wy'] [[fG sG] eG]]]].
    pose proof (isopenvec_meet W W' oW oW') as oV.
    refine (tr (W ⊓ W'; (fun z v => F z v + G z v; ((oV, (wy, wy')), ((_, _), _))))).
    - exact (isformon_sum _ F G (fun z hz => fF z (fst hz)) (fun z hz => fG z (snd hz))).
    - intro v. exact (issmoothon_plus _ oV _ _ (issmoothon_subset W _ (fun z hz => fst hz) _ (sF v))
                        (issmoothon_subset W' _ (fun z hz => snd hz) _ (sG v))).
    - intros z v [wz wz'] vz. unfold hform_plus.
      rewrite (eF z v wz vz), (eG z v wz' vz). reflexivity.
  Qed.

  Lemma issmoothhalfform_mult `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (f : M -> R) (hf : IsHalfSmoothFunction f)
    (w : half_form k) (hw : IsSmoothHalfForm w) : IsSmoothHalfForm (hform_mult f w).
  Proof.
    intros i y vy. pose proof (hf i y vy) as h1. pose proof (hw i y vy) as h2. strip_truncations.
    destruct h1 as [W [G [[oW wy] [sG eG]]]], h2 as [W' [F [[oW' wy'] [[fF sF] eF]]]].
    pose proof (isopenvec_meet W W' oW oW') as oV.
    refine (tr (W ⊓ W'; (fun z v => G z * F z v; ((oV, (wy, wy')), ((_, _), _))))).
    - exact (isformon_scale _ G F (fun z hz => fF z (snd hz))).
    - intro v. exact (issmoothon_mult _ oV _ _ (issmoothon_subset W _ (fun z hz => fst hz) _ sG)
                        (issmoothon_subset W' _ (fun z hz => snd hz) _ (sF v))).
    - intros z v [wz wz'] vz. unfold hform_mult.
      rewrite (eG z wz vz), (eF z v wz' vz). reflexivity.
  Qed.

  (** * 4. Support *)

  (** Every reading vanishes at the points of the chart whose point of [M] is off [O]. *)
  Definition IsHalfSupportedIn {k : nat} (w : half_form k) (O : M -> HProp) : Type
    := forall i y, Vc i y -> ~ O (psi i y) -> forall v, w i y v = 0.

  Definition IsCompactlySupportedHalf {k : nat} (w : half_form k) : Type
    := merely {K : M -> HProp & prod (IsCompact K) (IsHalfSupportedIn w K)}.

  Example ishalfsupportedin_zero {k : nat} (O : M -> HProp)
    : IsHalfSupportedIn (k := k) (fun _ _ _ => 0) O
    := fun _ _ _ _ _ => idpath.

  (** A multiple vanishes where the function does. *)
  Lemma ishalfsupportedin_mult `{ua : Univalence}
      {k : nat} (f : M -> R) (w : half_form k) (O : M -> HProp)
    (hf : forall z, ~ O z -> f z = 0) : IsHalfSupportedIn (hform_mult f w) O.
  Proof.
    intros i y _ ny v. unfold hform_mult. rewrite (hf _ ny). cring_paths.
  Qed.

End HalfForm.
