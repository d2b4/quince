(** The exterior derivative on an atlas with boundary. A reading with smooth coefficients near each
    point of a half-open set ([IsSmoothHalfReading]) has one derivative there ([half_ext_deriv]),
    since the partials do not depend on the extension. Chart by chart this is [half_d], Michor's
    [d] on a manifold with boundary: it is natural under the transitions ([half_d_transition]), so
    a form on the atlas ([ishalfform_half_d]), it is smooth ([issmoothhalfform_half_d]), additive
    ([half_d_plus]), and it vanishes where the form does ([ishalfsupportedin_half_d]).

    Original, the case with boundary of [Differential/ManifoldExtDeriv]. Michor, *Topics in
    Differential Geometry* (2008), author's PDF, 10.11 (p. 129), uses [d] on an [(m-1)]-form on a
    manifold with boundary, and that "[dω] again has compact support".

    Contents:
    1. A reading with smooth coefficients
    2. The derivative of a reading
    3. Sums, and where it vanishes
    4. The derivative on an atlas with boundary
    5. Naturality under the transitions

    Layer: Differential.
    Dependencies: HalfSpace, HalfJacobian, HalfAtlas, HalfExtDeriv, HalfForm, Forms, ExtDeriv,
    FormSums, Pullback, PullbackExtDeriv, PullbackPartials, ChartExtDeriv, CkOn, C1On, SmoothOn, Atlas,
    ClosedBall, BumpCover; Topology Space, Compact, FilterLimit, Hausdorff; Analysis OpenVec,
    OpenSubsets, Derivatives, FunctionLimits, PartialIncrement, FrechetPartials; LinearAlgebra
    DotProduct; Algebra FreeModule, Matrix, MatrixRing; Numbers Linarith; Reals Axioms, Ring;
    Hierarchy List, FinSets, Operations, Notations, Subsets; HoTT Basics, Types, Truncations,
    ExcludedMiddle, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Subsets.
From Quince.Reals Require Import Axioms Ring MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing.
From Quince.Tensor Require Import Multilinear Alternating IteratedPartialsOpen.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import OpenVec OpenSubsets Derivatives FunctionLimits PartialIncrement
  FrechetDerivative.
From Quince.Topology Require Import Space Compact FilterLimit Hausdorff.
From Quince.Differential Require Import CkOn C1On SmoothOn Atlas Forms ExtDeriv FormSums Pullback
  PullbackExtDeriv PullbackPartials ChartExtDeriv HalfSpace HalfJacobian HalfAtlas HalfExtDeriv HalfForm
  SmoothPlateau SmoothLocal.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Reading.

  Context `{ExcludedMiddle} `{Funext} {n k : nat}.

  Local Notation vec := (fvec (R := R) n.+1).

  (** * 1. A reading with smooth coefficients *)

  Definition IsSmoothHalfReading (A : vec -> HProp) (a : form n.+1 k) : Type
    := forall y, A y -> merely {W : vec -> HProp & {F : form n.+1 k & IsHalfSmoothAt a A y W F}}.

  Example issmoothhalfreading_zero (A : vec -> HProp) : IsSmoothHalfReading A (fun _ _ => 0).
  Proof.
    intros y _. refine (tr ((fun _ => Build_HProp Unit); ((fun _ _ => 0); ((isopenvec_full, tt), _)))).
    refine ((fun _ _ => _, fun v => issmoothon_const _ isopenvec_full 0), fun _ _ _ _ => idpath).
    split.
    - constructor; intros; cbn beta; [ring_paths | change (0 = r * 0 :> R); ring_paths].
    - intros v a b q e. reflexivity.
  Qed.

  Definition smooth_at_partials {a : form n.+1 k} {A : vec -> HProp} {y : vec} {W : vec -> HProp}
    {F : form n.+1 k} (h : IsHalfSmoothAt a A y W F) : list (Fin n.+1) -> form n.+1 k
    := form_family W (fst (fst h)) F (snd (fst (snd h))).

  Lemma ishalfextension_smooth_at {a : form n.+1 k} {A : vec -> HProp} {y : vec} {W : vec -> HProp}
    {F : form n.+1 k} (h : IsHalfSmoothAt a A y W F)
    : IsHalfExtension A a y W F (smooth_at_partials h).
  Proof.
    destruct h as [[oW wy] [[hF sF] eF]].
    exact ((oW, wy), ((hF, isformpartialson_form_family W oW F sF 1), eF)).
  Qed.

  (** Being a form at a point is a proposition, so an extension may be chosen. *)
  Local Lemma ishprop_form_at {l : nat} (f : (Fin l -> vec) -> R)
    : IsHProp (prod (IsMultilinear (R := R) (M := fun _ => vec) f) (IsAlternating f)).
  Proof.
    assert (hm : IsHProp (IsMultilinear (R := R) (M := fun _ => vec) f)).
    { apply hprop_allpath. intros [a b] [a' b'].
      assert (e1 : a = a') by apply path_ishprop. assert (e2 : b = b') by apply path_ishprop.
      destruct e1, e2. reflexivity. }
    unfold IsAlternating. exact _.
  Qed.

  (** * 2. The derivative of a reading *)

  (** The value at [y], the one that every extension gives. *)
  Definition HalfDerivValue (A : vec -> HProp) (a : form n.+1 k) (y : vec) : Type
    := {d : (Fin k.+1 -> vec) -> R
        & forall W F P, IsHalfExtension A a y W F P -> d = ext_deriv (fun j => P [j]) y}.

  Lemma ishprop_halfderivvalue (A : vec -> HProp) (a : form n.+1 k) (y : vec)
    (h : merely {W : vec -> HProp & {F : form n.+1 k & IsHalfSmoothAt a A y W F}})
    : IsHProp (HalfDerivValue A a y).
  Proof.
    apply hprop_allpath. intros [d hd] [d' hd'].
    apply path_sigma_hprop. cbn. strip_truncations. destruct h as [W [F h]].
    exact (hd _ _ _ (ishalfextension_smooth_at h) @ (hd' _ _ _ (ishalfextension_smooth_at h))^).
  Qed.

  Definition half_deriv_value (A : vec -> HProp) (oA : IsOpenHalf A) (a : form n.+1 k)
    (ha : IsSmoothHalfReading A a) (y : vec) (ay : A y) : HalfDerivValue A a y
    := @Trunc_rec (-1) _ _ (ishprop_halfderivvalue A a y (ha y ay))
         (fun c : {W : vec -> HProp & {F : form n.+1 k & IsHalfSmoothAt a A y W F}} =>
            (ext_deriv (fun j => smooth_at_partials c.2.2 [j]) y;
             fun W F P hE => ext_deriv_at _ _ y (fun j =>
               halfextension_partials_unique A oA a y ay _ W _ F _ P
                 (ishalfextension_smooth_at c.2.2) hE j)))
         (ha y ay).

  (** [d a] on [A], and [0] off it. *)
  Definition half_ext_deriv (A : vec -> HProp) (oA : IsOpenHalf A) (a : form n.+1 k)
    (ha : IsSmoothHalfReading A a) : form n.+1 k.+1
    := fun y => match LEM (A y) _ with
       | inl ay => (half_deriv_value A oA a ha y ay).1
       | inr _ => fun _ => 0
       end.

  Section Derivative.

    Context (A : vec -> HProp) (oA : IsOpenHalf A) (a : form n.+1 k)
      (ha : IsSmoothHalfReading A a).

    Local Notation Da := (half_ext_deriv A oA a ha).

    Lemma half_ext_deriv_value (y : vec) (ay : A y) (W : vec -> HProp) (F : form n.+1 k)
      (P : list (Fin n.+1) -> form n.+1 k) (hE : IsHalfExtension A a y W F P)
      : Da y = ext_deriv (fun j => P [j]) y.
    Proof.
      unfold half_ext_deriv. destruct (LEM (A y) _) as [ay' | ny]; [|destruct (ny ay)].
      exact ((half_deriv_value A oA a ha y ay').2 W F P hE).
    Qed.

    Example half_ext_deriv_off (y : vec) (ny : ~ A y) (v : Fin k.+1 -> vec) : Da y v = 0.
    Proof.
      unfold half_ext_deriv. destruct (LEM (A y) _) as [ay | _]; [destruct (ny ay) | reflexivity].
    Qed.

    Theorem ishalfextderiv_half_ext_deriv : IsHalfExtDeriv A a Da.
    Proof.
      intros y ay. refine (Trunc_functor (-1) _ (ha y ay)). intros [W [F h]].
      exact (W; (F; (smooth_at_partials h; (ishalfextension_smooth_at h,
               half_ext_deriv_value y ay W F _ (ishalfextension_smooth_at h))))).
    Qed.

    Theorem isformon_half_ext_deriv : IsFormOn A Da.
    Proof.
      intros y ay. refine (@Trunc_rec (-1) _ _ (ishprop_form_at (Da y)) _ (ha y ay)).
      intros [W [F h]].
      rewrite (half_ext_deriv_value y ay W F _ (ishalfextension_smooth_at h)).
      destruct (ishalfextension_smooth_at h) as [[oW wy] [[hF hP] _]].
      exact (isformon_ext_deriv_partials W oW F _ hF hP y wy).
    Qed.

    (** * 3. Sums, and where it vanishes *)

    (** Where [a] vanishes near [y] on [A], so does [d a]. *)
    Theorem half_ext_deriv_vanish (y : vec) (ay : A y) (r : R) (pr : 0 < r)
      (hz : forall h v, dot h h < r -> A (y + h) -> a (y + h) v = 0) (v : Fin k.+1 -> vec)
      : Da y v = 0.
    Proof.
      pose proof (ha y ay) as c. strip_truncations. destruct c as [W [F h]].
      pose proof (ishalfextension_smooth_at h) as hE.
      rewrite (half_ext_deriv_value y ay W F _ hE).
      assert (e : ext_deriv (fun j => smooth_at_partials h [j]) y = ext_deriv (fun _ _ _ => 0) y).
      { refine (ext_deriv_at _ _ y _). intro j. apply path_forall; intro u.
        exact (halfextension_partial_eq A oA a y ay W F _ hE j u (fun _ => 0) 0 r pr
                 (fun k hk ak => (hz k u hk ak)^) (derivable_pt_lim_const 0 0)). }
      rewrite e.
      assert (e0 : ext_deriv (n := n.+1) (k := k) (fun _ _ _ => 0) y v
                   = ext_deriv (fun _ _ _ => 0) y v + ext_deriv (fun _ _ _ => 0) y v).
      { refine (_ @ ext_deriv_plus (fun _ _ _ => 0) (fun _ _ _ => 0) y v).
        refine (ap (fun D => ext_deriv D y v) _).
        apply path_forall; intro j. apply path_forall; intro z. apply path_forall; intro u.
        change (0 = 0 + 0 :> R). ring_paths. }
      set (x := ext_deriv (n := n.+1) (k := k) (fun _ _ _ => 0) y v) in *.
      refine (_ @ ap (fun t => t - x) e0^ @ _).
      - change (x = (x + x) - x). ring_paths.
      - change (x - x = 0). ring_paths.
    Qed.

  End Derivative.

  Theorem half_ext_deriv_plus (A : vec -> HProp) (oA : IsOpenHalf A) (a b c : form n.+1 k)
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
    rewrite (half_ext_deriv_value A oA a ha y ay Wa Fa _ Ea),
      (half_ext_deriv_value A oA b hb y ay Wb Fb _ Eb),
      (half_ext_deriv_value A oA c hc y ay Wc Fc _ Ec).
    refine (_ @ ext_deriv_plus _ _ y v).
    refine (ap10 (ext_deriv_at _ _ y _) v). intro j. apply path_forall; intro u.
    destruct Ea as [[oWa wa] [[_ Pa] ea]], Eb as [[oWb wb] [[_ Pb] eb]].
    pose proof (oWa y wa) as ra. pose proof (oWb y wb) as rb. strip_truncations.
    destruct ra as [ra [pa ra']], rb as [rb [pb rb']].
    refine (halfextension_partial_eq A oA c y ay Wc Fc _ Ec j u (fun z => Fa z u + Fb z u) _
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
  Theorem half_ext_deriv_ext (A : vec -> HProp) (oA : IsOpenHalf A) (a b : form n.+1 k)
    (ha : IsSmoothHalfReading A a) (hb : IsSmoothHalfReading A b)
    (e : forall y v, A y -> a y v = b y v) (y : vec) (ay : A y) (v : Fin k.+1 -> vec)
    : half_ext_deriv A oA a ha y v = half_ext_deriv A oA b hb y v.
  Proof.
    pose proof (ha y ay) as c. strip_truncations. destruct c as [W [F h]].
    pose proof (ishalfextension_smooth_at h) as hE.
    rewrite (half_ext_deriv_value A oA a ha y ay W F _ hE).
    rewrite (half_ext_deriv_value A oA b hb y ay W F (smooth_at_partials h)
               (fst hE, (fst (snd hE), fun z u wz az => snd (snd hE) z u wz az @ e z u az))).
    reflexivity.
  Qed.

End Reading.

Section ReadingSmooth.

  Context `{ExcludedMiddle} `{Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp)
    (oA : IsOpenHalf A) (a : form n.+1 k) (ha : IsSmoothHalfReading A a).

  Local Notation Da := (half_ext_deriv A oA a ha).

  Theorem issmoothhalfreading_half_ext_deriv : IsSmoothHalfReading A Da.
  Proof.
    intros y ay. refine (Trunc_functor (-1) _ (ha y ay)). intros [W [F h]].
    pose proof (ishalfextension_smooth_at h) as hE.
    destruct h as [[oW wy] [[hF sF] eF]]. cbn in hE.
    refine (W; (ext_deriv (fun j => form_family W oW F sF [j]); ((oW, wy), ((_, _), _)))).
    - exact (isformon_ext_deriv_partials W oW F _ hF (isformpartialson_form_family W oW F sF 1)).
    - intro v. refine (issmoothon_ext_deriv W oW _ (fun j v' => _) v).
      exact (issmoothon_form_family_partial W oW F sF j v').
    - intros z v wz az.
      refine (ap10 (half_ext_deriv_value A oA a ha z az W F _ _)^ v).
      exact ((oW, wz), ((hF, isformpartialson_form_family W oW F sF 1), eF)).
  Qed.

End ReadingSmooth.

Section HalfD.

  Context `{ExcludedMiddle} `{Funext} {M : Type} `{Open M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
    (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp)
    `{A : !IsHalfAtlas Uc phi psi Vc}.

  Local Notation vec := (fvec (R := R) n.+1).
  Local Notation dom := (half_transition_dom Uc psi Vc).
  Local Notation tau := (half_transition_map phi psi).
  Local Notation oV i := (hchart_open_cod (IsHalfChart := hatlas_chart i)).

  (** * 4. The derivative on an atlas with boundary *)

  (** Michor's [d], chart by chart. *)
  Definition half_d {k : nat} (w : half_form (I := I) (n := n) k) (hs : IsSmoothHalfForm Vc w)
    : half_form (I := I) (n := n) k.+1
    := fun i => half_ext_deriv (Vc i) (oV i) (w i) (hs i).

  Example half_d_at {k : nat} (w : half_form (I := I) (n := n) k) (hs : IsSmoothHalfForm Vc w) (i : I)
    : half_d w hs i = half_ext_deriv (Vc i) (oV i) (w i) (hs i)
    := idpath.

  Theorem issmoothhalfform_half_d {k : nat} (w : half_form (I := I) (n := n) k)
    (hs : IsSmoothHalfForm Vc w) : IsSmoothHalfForm Vc (half_d w hs).
  Proof. exact (fun i => issmoothhalfreading_half_ext_deriv (Vc i) (oV i) (w i) (hs i)). Qed.

  (** [d (a + b) = d a + d b], on each chart's image. *)
  Theorem half_d_plus {k : nat} (a b c : half_form (I := I) (n := n) k) (ha : IsSmoothHalfForm Vc a)
    (hb : IsSmoothHalfForm Vc b) (hc : IsSmoothHalfForm Vc c)
    (e : forall i y v, Vc i y -> c i y v = a i y v + b i y v) (i : I) (y : vec) (vy : Vc i y)
    (v : Fin k.+1 -> vec)
    : half_d c hc i y v = half_d a ha i y v + half_d b hb i y v.
  Proof.
    exact (half_ext_deriv_plus (Vc i) (oV i) (a i) (b i) (c i) (ha i) (hb i) (hc i) (e i) y vy v).
  Qed.

  (** [d w] vanishes off a closed set off which [w] does. *)
  Theorem ishalfsupportedin_half_d {k : nat} (w : half_form (I := I) (n := n) k)
    (hs : IsSmoothHalfForm Vc w) (K : M -> HProp) (cK : closed K)
    (hK : IsHalfSupportedIn psi Vc w K) : IsHalfSupportedIn psi Vc (half_d w hs) K.
  Proof.
    intros i y vy nk v.
    pose proof (snd (@hchart_open_image _ _ _ (Uc i) (phi i) (psi i) (Vc i) (hatlas_chart i)
                       (fun x => Build_HProp (~ K x)) cK) y (vy, nk)) as h.
    strip_truncations. destruct h as [r [pr hr]].
    refine (half_ext_deriv_vanish (Vc i) (oV i) (w i) (hs i) y vy r pr _ v).
    intros h u hh ah.
    exact (hK i _ ah (snd (hr h hh (fst (oV i) _ ah))) u).
  Qed.

  (** * 5. Naturality under the transitions *)

  Section Transition.

    Context {k : nat} (w : half_form (I := I) (n := n) k) (hw : IsHalfForm Uc phi psi Vc w)
      (hs : IsSmoothHalfForm Vc w) (i j : I).

    (** The derivative of [G], read from its family of partials, where [G] is smooth. *)
    Local Lemma half_jacobian_of_family (U : vec -> HProp) (oU : IsOpenVec U) (G : vec -> vec)
      (sG : IsSmoothMapOn U G) (P : Fin n.+1 -> list (Fin n.+1) -> vec -> R)
      (hP : forall l, prod (IsIteratedPartialsOn U 2 (fun z => G z l) (P l))
                           (PartialsContinuousOn U 2 (P l)))
      (z : vec) (uz : U z)
      : merely (HasDerivativeAt G z (matrix_apply (fun l c => P l [c] z))).
    Proof.
      refine (Trunc_functor (-1) _
                (deriv_of_isckmapon U oU 0 G (fun l => issmoothon_isckon U _ (sG l) 1))).
      intros [D [hD _]].
      assert (e : (fun l c => P l [c] z) = D z).
      { apply path_forall; intro l; apply path_forall; intro c.
        exact (uniqueness_limite _ _ _ _
                 (rpartial_eq_on U oU (P l nil) _ z uz c _ (fst (fst (hP l)))
                    (snd (fst (hP l)) nil _ z uz c))
                 (rpartial_of_deriv G (D z) z (hD z uz) l c)). }
      rewrite e. exact (hD z uz).
    Qed.

    (** Michor's [ω_α = u_αβ^* ω_β] gives [d ω_α = u_αβ^* d ω_β]: near [y], the reading in [i] is the
        pullback along an extension [G] of the transition of an extension of the reading in [j]. *)
    Theorem half_d_transition (y : vec) (hy : dom i j y) (J : matrix (R := R) n.+1 n.+1)
      (hJ : HasHalfJacobian (dom i j) (tau i j) y J) (v : Fin k.+1 -> vec)
      : half_d w hs i y v = half_d w hs j (tau i j y) (fun a => matrix_apply J (v a)).
    Proof.
      assert (oDm : IsOpenHalf (dom i j)) by exact (half_transition_dom_open Uc phi psi Vc i j).
      pose proof (half_transition_smooth Uc phi psi Vc i j y hy) as c0.
      assert (vj : Vc j (tau i j y)) by exact (fst (half_transition_maps Uc phi psi Vc i j y hy)).
      pose proof (hs j _ vj) as c1.
      pose proof (snd oDm y hy) as c2.
      strip_truncations.
      destruct c0 as [W0 [G [[oW0 w0] [sG eG]]]], c1 as [W1 [F1 h1]], c2 as [r [pr hr]].
      pose proof (ishalfextension_smooth_at h1) as E1.
      set (P1 := smooth_at_partials h1) in E1.
      destruct E1 as [[oW1 w1] [[fF1 hP1] eF1]].
      assert (Gy : G y = tau i j y) by exact (eG y w0 hy).
      set (U := (W0 ⊓ preimage G W1) ⊓ near_set y r).
      assert (oU : IsOpenVec U).
      { refine (isopenvec_meet _ _ _ (near_open y r)).
        exact (isopenvec_preimage W0 W1 G oW0 oW1 (issmoothmapon_continuous W0 oW0 G sG)). }
      assert (uy : U y).
      { refine ((w0, _), _).
        - change (W1 (G y)). rewrite Gy. exact w1.
        - change (dot (y - y) (y - y) < r).
          assert (e : y - y = 0).
          { apply path_forall; intro q. change (y q + - y q = 0). ring_paths. }
          rewrite e, dot_zero_l. exact pr. }
      assert (sU : IsSmoothMapOn U G).
      { intro l. exact (issmoothon_subset W0 U (fun z uz => fst (fst uz)) _ (sG l)). }
      set (Pt := fun l => smooth_family U oU (fun z => G z l) (issmoothon_isckon U _ (sU l))).
      assert (hPt : forall l, prod (IsIteratedPartialsOn U 2 (fun z => G z l) (Pt l))
                                   (PartialsContinuousOn U 2 (Pt l))).
      { intro l. exact (smooth_family_spec U oU _ (issmoothon_isckon U _ (sU l)) 2). }
      set (Jac := fun z : vec => (fun l c => Pt l [c] z) : matrix (R := R) n.+1 n.+1).
      assert (into : MapsInto U W1 G) by exact (fun z uz => snd (fst uz)).
      pose proof (isformpartialson_pullback U oU W1 oW1 G into Pt hPt F1 P1 fF1 hP1) as hPb.
      set (Pb := pullback_partials G Pt F1 P1) in hPb.
      assert (hE : IsHalfExtension (Vc i) (w i) y U (pullback G Jac F1) Pb).
      { refine ((oU, uy), ((isformon_pullback U W1 G Jac into F1 fF1, hPb), _)).
        intros z u uz vz.
        assert (dz : dom i j z).
        { assert (e : y + (z - y) = z).
          { apply path_forall; intro q. change (y q + (z q + - y q) = z q). ring_paths. }
          exact (transport (fun x => dom i j x) e
                   (hr (z - y) (snd uz)
                      (transport (fun x => halfspace n x) e^ (fst (oV i) z vz)))). }
        assert (Gz : G z = tau i j z) by exact (eG z (fst (fst uz)) dz).
        assert (vjz : Vc j (tau i j z)) by exact (fst (half_transition_maps Uc phi psi Vc i j z dz)).
        assert (hJz : HasHalfJacobian (dom i j) (tau i j) z (Jac z)).
        { pose proof (oW0 z (fst (fst uz))) as c.
          pose proof (half_jacobian_of_family U oU G sU Pt hPt z uz) as dG.
          strip_truncations. destruct c as [s [ps hs']].
          exact (tr (G; (s; (ps, (fun q hq aq => eG _ (hs' q hq) aq, dG))))). }
        unfold pullback. rewrite (snd hw i j z dz (Jac z) hJz u).
        refine (eF1 _ _ (snd (fst uz)) _ @ _).
        - rewrite Gz. exact vjz.
        - rewrite Gz. reflexivity. }
      assert (eJ : Jac y = J).
      { refine (hashalfjacobian_unique (dom i j) oDm (tau i j) y hy _ _ _ (tr hJ)).
        pose proof (oW0 y w0) as c.
        pose proof (half_jacobian_of_family U oU G sU Pt hPt y uy) as dG.
        strip_truncations. destruct c as [s [ps hs']].
        exact (tr (G; (s; (ps, (fun q hq aq => eG _ (hs' q hq) aq, dG))))). }
      unfold half_d.
      rewrite (half_ext_deriv_value (Vc i) (oV i) (w i) (hs i) y (fst hy) U _ Pb hE).
      rewrite (pullback_ext_deriv_on U oU W1 oW1 G into Pt hPt F1 P1 fF1 hP1 Pb hPb y uy).
      rewrite (half_ext_deriv_value (Vc j) (oV j) (w j) (hs j) _ vj W1 F1 _
                 (ishalfextension_smooth_at h1)).
      unfold pullback. rewrite Gy.
      change (ext_deriv (fun l => P1 [l]) (tau i j y) (fun a => matrix_apply (Jac y) (v a))
              = ext_deriv (fun l => P1 [l]) (tau i j y) (fun a => matrix_apply J (v a))).
      rewrite eJ. reflexivity.
    Qed.

  End Transition.

  Theorem ishalfform_half_d {k : nat} (w : half_form (I := I) (n := n) k)
    (hw : IsHalfForm Uc phi psi Vc w) (hs : IsSmoothHalfForm Vc w)
    : IsHalfForm Uc phi psi Vc (half_d w hs).
  Proof.
    refine (fun i => isformon_half_ext_deriv (Vc i) (oV i) (w i) (hs i), _).
    intros i j y hy J hJ v. exact (half_d_transition w hw hs i j y hy J hJ v).
  Qed.

End HalfD.

Section HalfDCompact.

  Context `{ExcludedMiddle} `{PropResizing} `{Univalence} {M : Type} `{IsTopology M}
    `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n.+1)
    (psi : I -> fvec (R := R) n.+1 -> M) (Vc : I -> fvec (R := R) n.+1 -> HProp)
    `{A : !IsHalfAtlas Uc phi psi Vc}.

  (** Michor's "[dω] again has compact support". *)
  Theorem iscompactlysupported_half_d {k : nat} (w : half_form (I := I) (n := n) k)
    (hs : IsSmoothHalfForm Vc w) (hc : IsCompactlySupportedHalf psi Vc w)
    : IsCompactlySupportedHalf psi Vc (half_d Uc phi psi Vc w hs).
  Proof.
    refine (Trunc_functor (-1) _ hc). intros [K [cK hK]].
    exact (K; (cK, ishalfsupportedin_half_d Uc phi psi Vc w hs K
                     (compact_closed_hausdorff K cK) hK)).
  Qed.

End HalfDCompact.
