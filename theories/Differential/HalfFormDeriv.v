(** The derivative of a reading on a half-open set. A reading with smooth coefficients near each
    point of a half-open set ([IsSmoothHalfReading]) has one derivative there ([half_ext_deriv]),
    since the partials do not depend on the extension. The derivative is additive
    ([half_ext_deriv_plus]), vanishes where the reading does ([half_ext_deriv_vanish]), and is again
    a reading with smooth coefficients ([issmoothhalfreading_half_ext_deriv]). Chart by chart on an
    atlas with boundary it is [half_d], in [Differential/HalfAtlasExtDeriv].

    Original, the case with boundary of [Differential/ExtDeriv]. Michor, *Topics in Differential
    Geometry* (2008), author's PDF, 10.11 (p. 129), uses [d] on an [(m-1)]-form on a manifold with
    boundary.

    Contents:
    1. A reading with smooth coefficients
    2. The derivative of a reading
    3. Sums, and where it vanishes

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.Tensor Require Import Multilinear Alternating.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec Derivatives.
From Quince.Topology Require Import Hausdorff.
From Quince.Differential Require Import SmoothOn Forms ExtDeriv FormSums ChartExtDeriv HalfSpace
  HalfExtDeriv HalfForm.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Reading.

  Context `{Funext} {n k : nat}.

  Local Notation vec := (fvec (R := R) n.+1).

  (** * 1. A reading with smooth coefficients *)

  Definition IsSmoothHalfReading `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (a : form n.+1 k) : Type
    := forall y, A y -> merely {W : vec -> HProp & {F : form n.+1 k & IsHalfSmoothAt a A y W F}}.

  Example issmoothhalfreading_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) : IsSmoothHalfReading A (fun _ _ => 0).
  Proof.
    intros y _. refine (tr ((fun _ => Build_HProp Unit); ((fun _ _ => 0); ((isopenvec_full, tt), _)))).
    refine ((fun _ _ => _, fun v => issmoothon_const _ isopenvec_full 0), fun _ _ _ _ => idpath).
    split.
    - constructor; intros; cbn beta; [cring_paths | change (0 = r * 0 :> R); cring_paths].
    - intros v a b q e. reflexivity.
  Qed.

  Definition smooth_at_partials `{lem : ExcludedMiddle} `{ua : Univalence}
      {a : form n.+1 k} {A : vec -> HProp} {y : vec} {W : vec -> HProp}
    {F : form n.+1 k} (h : IsHalfSmoothAt a A y W F) : list (Fin n.+1) -> form n.+1 k
    := form_family W (fst (fst h)) F (snd (fst (snd h))).

  Lemma ishalfextension_smooth_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {a : form n.+1 k} {A : vec -> HProp} {y : vec} {W : vec -> HProp}
    {F : form n.+1 k} (h : IsHalfSmoothAt a A y W F)
    : IsHalfExtension A a y W F (smooth_at_partials h).
  Proof.
    destruct h as [[oW wy] [[hF sF] eF]].
    exact ((oW, wy), ((hF, isformpartialson_form_family W oW F sF 1), eF)).
  Qed.

  (** * 2. The derivative of a reading *)

  (** The value at [y], the one that every extension gives. *)
  Definition HalfDerivValue `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (a : form n.+1 k) (y : vec) : Type
    := {d : (Fin k.+1 -> vec) -> R
        & forall W F P, IsHalfExtension A a y W F P -> d = ext_deriv (fun j => P [j]) y}.

  Lemma ishprop_halfderivvalue `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (a : form n.+1 k) (y : vec)
    (h : merely {W : vec -> HProp & {F : form n.+1 k & IsHalfSmoothAt a A y W F}})
    : IsHProp (HalfDerivValue A a y).
  Proof.
    apply hprop_allpath. intros [d hd] [d' hd'].
    apply path_sigma_hprop. cbn. strip_truncations. destruct h as [W [F h]].
    exact (hd _ _ _ (ishalfextension_smooth_at h) @ (hd' _ _ _ (ishalfextension_smooth_at h))^).
  Qed.

  Definition half_deriv_value `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (oA : IsOpenHalf A) (a : form n.+1 k)
    (ha : IsSmoothHalfReading A a) (y : vec) (ay : A y) : HalfDerivValue A a y
    := @Trunc_rec (-1) _ _ (ishprop_halfderivvalue A a y (ha y ay))
         (fun c : {W : vec -> HProp & {F : form n.+1 k & IsHalfSmoothAt a A y W F}} =>
            (ext_deriv (fun j => smooth_at_partials c.2.2 [j]) y;
             fun W F P hE => ext_deriv_at _ _ y (fun j =>
               halfextension_partials_unique A a oA y ay _ W _ F _ P
                 (ishalfextension_smooth_at c.2.2) hE j)))
         (ha y ay).

  (** [d a] on [A], and [0] off it. *)
  Definition half_ext_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (oA : IsOpenHalf A) (a : form n.+1 k)
    (ha : IsSmoothHalfReading A a) : form n.+1 k.+1
    := fun y => match LEM (A y) _ with
       | inl ay => (half_deriv_value A oA a ha y ay).1
       | inr _ => fun _ => 0
       end.

  Section Derivative.

    Context (A : vec -> HProp) (a : form n.+1 k).

    Local Notation Da oA ha := (half_ext_deriv A oA a ha).

    Lemma half_ext_deriv_value `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a)
        (y : vec) (ay : A y) (W : vec -> HProp) (F : form n.+1 k)
      (P : list (Fin n.+1) -> form n.+1 k) (hE : IsHalfExtension A a y W F P)
      : (Da oA ha) y = ext_deriv (fun j => P [j]) y.
    Proof.
      unfold half_ext_deriv. destruct (LEM (A y) _) as [ay' | ny]; [|destruct (ny ay)].
      exact ((half_deriv_value A oA a ha y ay').2 W F P hE).
    Qed.

    Example half_ext_deriv_off `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a)
        (y : vec) (ny : ~ A y) (v : Fin k.+1 -> vec) : (Da oA ha) y v = 0.
    Proof.
      unfold half_ext_deriv. destruct (LEM (A y) _) as [ay | _]; [destruct (ny ay) | reflexivity].
    Qed.

    Theorem ishalfextderiv_half_ext_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a) : IsHalfExtDeriv A a (Da oA ha).
    Proof.
      intros y ay. refine (Trunc_functor (-1) _ (ha y ay)). intros [W [F h]].
      exact (W; (F; (smooth_at_partials h; (ishalfextension_smooth_at h,
               (half_ext_deriv_value oA ha) y ay W F _ (ishalfextension_smooth_at h))))).
    Qed.

    Theorem isformon_half_ext_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a) : IsFormOn A (Da oA ha).
    Proof.
      intros y ay. refine (Trunc_rec _ (ha y ay)).
      intros [W [F h]].
      rewrite (half_ext_deriv_value oA ha y ay W F _ (ishalfextension_smooth_at h)).
      destruct (ishalfextension_smooth_at h) as [[oW wy] [[hF hP] _]].
      exact (isformon_ext_deriv_partials W oW F _ hF hP y wy).
    Qed.

    (** * 3. Sums, and where it vanishes *)

    (** Where [a] vanishes near [y] on [A], so does [d a]. *)
    Theorem half_ext_deriv_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a) (y : vec) (ay : A y) (r : R) (pr : 0 < r)
      (hz : forall h v, dot h h < r -> A (y + h) -> a (y + h) v = 0) (v : Fin k.+1 -> vec)
      : (Da oA ha) y v = 0.
    Proof.
      pose proof (ha y ay) as c. strip_truncations. destruct c as [W [F h]].
      pose proof (ishalfextension_smooth_at h) as hE.
      rewrite (half_ext_deriv_value oA ha y ay W F _ hE).
      assert (e : ext_deriv (fun j => smooth_at_partials h [j]) y = ext_deriv (fun _ _ _ => 0) y).
      { refine (ext_deriv_at _ _ y _). intro j. apply path_forall; intro u.
        exact (halfextension_partial_eq A a oA y ay W F _ hE j u (fun _ => 0) 0 r pr
                 (fun k hk ak => (hz k u hk ak)^) (derivable_pt_lim_const 0 0)). }
      exact (ap10 e v @ ext_deriv_const_zero y v).
    Qed.

  End Derivative.

  Theorem half_ext_deriv_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (oA : IsOpenHalf A) (a b c : form n.+1 k)
    (ha : IsSmoothHalfReading A a) (hb : IsSmoothHalfReading A b) (hc : IsSmoothHalfReading A c)
    (e : forall y v, A y -> c y v = a y v + b y v) (y : vec) (ay : A y) (v : Fin k.+1 -> vec)
    : half_ext_deriv A oA c hc y v
      = half_ext_deriv A oA a ha y v + half_ext_deriv A oA b hb y v.
  Proof.
    pose proof (ha y ay) as ca. pose proof (hb y ay) as cb. pose proof (hc y ay) as cc.
    strip_truncations. destruct ca as [Wa [Fa ha']], cb as [Wb [Fb hb']], cc as [Wc [Fc hc']].
    pose proof (ishalfextension_smooth_at ha') as Ea.
    pose proof (ishalfextension_smooth_at hb') as Eb.
    pose proof (ishalfextension_smooth_at hc') as Ec.
    rewrite (half_ext_deriv_value A a oA ha y ay Wa Fa _ Ea),
      (half_ext_deriv_value A b oA hb y ay Wb Fb _ Eb),
      (half_ext_deriv_value A c oA hc y ay Wc Fc _ Ec).
    refine (_ @ ext_deriv_plus _ _ y v).
    refine (ap10 (ext_deriv_at _ _ y _) v). intro j. apply path_forall; intro u.
    destruct Ea as [[oWa wa] [[_ Pa] ea]], Eb as [[oWb wb] [[_ Pb] eb]].
    pose proof (oWa y wa) as ra. pose proof (oWb y wb) as rb. strip_truncations.
    destruct ra as [ra [pa ra']], rb as [rb [pb rb']].
    refine (halfextension_partial_eq A c oA y ay Wc Fc _ Ec j u (fun z => Fa z u + Fb z u) _
              (Rmin ra rb) (Rmin_pos _ _ pa pb) (fun h hh ah => _) _).
    - pose proof (Rmin_l ra rb) as a1. pose proof (Rmin_r ra rb) as a2.
      rewrite (ea _ u (ra' h ltac:(linarith)) ah), (eb _ u (rb' h ltac:(linarith)) ah).
      exact (e _ u ah)^.
    - refine (derivable_pt_lim_plus _ _ 0 _ _ _ _).
      + exact (rpartial_eq_on Wa oWa (fun z => _ nil z u) _ y wa j _ (fst (fst (Pa u)))
                 (snd (fst (Pa u)) nil (leq_refl 1) y wa j)).
      + exact (rpartial_eq_on Wb oWb (fun z => _ nil z u) _ y wb j _ (fst (fst (Pb u)))
                 (snd (fst (Pb u)) nil (leq_refl 1) y wb j)).
  Qed.

  (** Readings that agree on [A] have the one derivative there. *)
  Theorem half_ext_deriv_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : vec -> HProp) (oA : IsOpenHalf A) (a b : form n.+1 k)
    (ha : IsSmoothHalfReading A a) (hb : IsSmoothHalfReading A b)
    (e : forall y v, A y -> a y v = b y v) (y : vec) (ay : A y) (v : Fin k.+1 -> vec)
    : half_ext_deriv A oA a ha y v = half_ext_deriv A oA b hb y v.
  Proof.
    pose proof (ha y ay) as c. strip_truncations. destruct c as [W [F h]].
    pose proof (ishalfextension_smooth_at h) as hE.
    rewrite (half_ext_deriv_value A a oA ha y ay W F _ hE).
    rewrite (half_ext_deriv_value A b oA hb y ay W F (smooth_at_partials h)
               (fst hE, (fst (snd hE), fun z u wz az => snd (snd hE) z u wz az @ e z u az))).
    reflexivity.
  Qed.

End Reading.

Section ReadingSmooth.

  Context `{Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp) (a : form n.+1 k).

  Local Notation Da oA ha := (half_ext_deriv A oA a ha).

  Theorem issmoothhalfreading_half_ext_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a) : IsSmoothHalfReading A (Da oA ha).
  Proof.
    intros y ay. refine (Trunc_functor (-1) _ (ha y ay)). intros [W [F h]].
    pose proof (ishalfextension_smooth_at h) as hE.
    destruct h as [[oW wy] [[hF sF] eF]]. cbn in hE.
    refine (W; (ext_deriv (fun j => form_family W oW F sF [j]); ((oW, wy), ((_, _), _)))).
    - exact (isformon_ext_deriv_partials W oW F _ hF (isformpartialson_form_family W oW F sF 1)).
    - intro v. refine (issmoothon_ext_deriv W oW _ (fun j v' => _) v).
      exact (issmoothon_form_family_partial W oW F sF j v').
    - intros z v wz az.
      refine (ap10 (half_ext_deriv_value A a oA ha z az W F _ _)^ v).
      exact ((oW, wz), ((hF, isformpartialson_form_family W oW F sF 1), eF)).
  Qed.

End ReadingSmooth.
