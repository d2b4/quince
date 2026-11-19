(** Closed and exact forms on a manifold, the [d] of [Differential/ManifoldExtDeriv]
    being linear and blind to its proofs. [IsMClosed] quantifies over the proofs
    [mform_d] takes, and [IsMExact] at degree [0] means zero, forms of degree [-1]
    being [0]. Exact forms are closed ([mexact_closed]), by [d ∘ d = 0].

    Every statement about [d] reduces to a chart, where [mform_path_chart] and
    [chart_form_mform_d] turn it into the open-set facts of
    [Differential/ClosedForms] and [FormSums].

    Original, over [Differential/ManifoldExtDeriv] and [ClosedForms]. Michor, *Topics
    in Differential Geometry* (2008), author's PDF, 11.1 (p. 131); Sjamaar, *Manifolds
    and Differential Forms*, revised edition (2017), section 10.3 (p. 135). Michor's
    [Z(M)] and [B(M)] in one degree, without his algebra and ideal structure.
    Michor's [M] is second countable and metrizable and may have boundary; here [M]
    is Hausdorff with one smooth atlas, without boundary.

    Contents:
    1. Differences of forms
    2. Linearity of [d]
    3. Closed and exact forms

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Subsets CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Topology Require Import Space FilterLimit.
From Quince.Analysis Require Import Derivatives.
From Quince.Tensor Require Import Multilinear Alternating.
From Quince.Differential Require Import SmoothOn SmoothLocal Forms FormSums
  ClosedForms Chart Atlas Tangent ManifoldForm FormChart SmoothForm ChartExtDeriv ManifoldExtDeriv.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Closed.

  Context `{PropResizing} {M : Type} `{IsTopology M} `{!IsHausdorff M} {n : nat} {I : Type}
    (Uc : I -> M -> HProp) (phi : I -> M -> fvec (R := R) n) (psi : I -> fvec (R := R) n -> M)
    (Vc : I -> fvec (R := R) n -> HProp).

  #[local] Existing Instances plus_tangent scalar_tangent.

  Local Notation mform := (manifold_form psi Vc).
  Local Notation cform := (chart_form Uc phi psi Vc).
  Local Notation oV i := (atlas_open_cod Uc phi psi Vc i).
  Local Notation partials w hs i j := (chart_partials Uc phi psi Vc w hs i [j]).

  (** * 1. Differences of forms *)

  Definition mform_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (a b : mform k) : mform k := fun p v => a p v - b p v.

  Example mform_sub_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (a b : mform k) (p : M) (v : Fin k -> tangent_space psi Vc p)
    : mform_sub a b p v = a p v - b p v
    := idpath.

  Definition IsSmoothMForm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} (w : mform k) : Type
    := prod (IsManifoldForm psi Vc w) (IsSmoothForm Uc phi psi Vc w).

  Lemma mform_sub_plus `{lem : ExcludedMiddle} `{ua : Univalence} {k : nat} (a b : mform k)
    : mform_sub a b = mform_plus psi Vc a (mform_mult psi Vc (fun _ => - 1) b).
  Proof.
    apply path_forall; intro p. apply path_forall; intro v.
    change (a p v - b p v = a p v + - 1 * b p v). cring_paths.
  Qed.

  Lemma issmoothmform_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (a b : mform k) (ha : IsSmoothMForm a) (hb : IsSmoothMForm b)
    : IsSmoothMForm (mform_sub a b).
  Proof.
    rewrite mform_sub_plus. split.
    - exact (ismanifoldform_plus psi Vc _ _ (fst ha) (ismanifoldform_mult psi Vc _ _ (fst hb))).
    - exact (issmoothform_plus Uc phi psi Vc _ _ (snd ha)
               (issmoothform_mult Uc phi psi Vc _ (issmoothfunction_const Uc phi psi Vc _) _ (snd hb))).
  Qed.

  Lemma chart_form_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (a b : mform k) (i : I) (y : fvec (R := R) n) (hy : Vc i y)
    (v : Fin k -> fvec (R := R) n)
    : cform (mform_sub a b) i y v = cform a i y v - cform b i y v.
  Proof.
    rewrite (chart_form_on Uc phi psi Vc (mform_sub a b) i y hy v),
      (chart_form_on Uc phi psi Vc a i y hy v), (chart_form_on Uc phi psi Vc b i y hy v).
    reflexivity.
  Qed.

  Lemma issmoothmform_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} : IsSmoothMForm (k := k) (fun _ _ => 0).
  Proof.
    split.
    - intro p. split.
      + constructor; intros; cbn beta; [cring_paths | change (0 = r * 0 :> R); cring_paths].
      + intros v a b q e. reflexivity.
    - intros i v.
      refine (issmoothon_ext (Vc i) (fun _ => 0) _ (fun y hy => _)
                (issmoothon_const (Vc i) (oV i) 0)).
      exact (chart_form_on Uc phi psi Vc (fun _ _ => 0) i y hy v)^.
  Qed.

  (** * 2. Linearity of [d] *)

  Lemma isformderivon_chart `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (w : mform k) (hs : IsSmoothForm Uc phi psi Vc w) (i : I)
    : IsFormDerivOn (Vc i) (cform w i) (fun j => partials w hs i j).
  Proof.
    exact (isformderivon_partials (Vc i) (oV i) 0%nat _ _
             (isformpartialson_chart_partials Uc phi psi Vc w hs i 1%nat)).
  Qed.

  (** Forms equal everywhere have one [d], whatever the proofs. *)
  Theorem mform_d_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} (a b : mform k) (ha : IsManifoldForm psi Vc a)
    (sa : IsSmoothForm Uc phi psi Vc a) (hb : IsManifoldForm psi Vc b)
    (sb : IsSmoothForm Uc phi psi Vc b) (e : forall p v, a p v = b p v) (p : M)
    (X : Fin k.+1 -> tangent_space psi Vc p)
    : mform_d Uc phi psi Vc a ha sa p X = mform_d Uc phi psi Vc b hb sb p X.
  Proof.
    assert (eab : a = b).
    { apply path_forall; intro q. apply path_forall; intro v. exact (e q v). }
    destruct eab.
    refine (mform_path_chart Uc phi psi Vc _ _ _ p X). intros i y hy v.
    rewrite (chart_form_mform_d Uc phi psi Vc a ha sa i y hy v),
      (chart_form_mform_d Uc phi psi Vc a hb sb i y hy v).
    exact (ap10 (ext_deriv_unique (Vc i) (oV i) _ _ (fun _ _ _ => idpath) _ _
                   (isformderivon_chart a sa i) (isformderivon_chart a sb i) y hy) v).
  Qed.

  Theorem mform_d_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (a b : mform k) (ha : IsSmoothMForm a) (hb : IsSmoothMForm b)
    (hab : IsSmoothMForm (mform_sub a b)) (p : M) (X : Fin k.+1 -> tangent_space psi Vc p)
    : mform_d Uc phi psi Vc (mform_sub a b) (fst hab) (snd hab) p X
      = mform_d Uc phi psi Vc a (fst ha) (snd ha) p X
        - mform_d Uc phi psi Vc b (fst hb) (snd hb) p X.
  Proof.
    change (mform_d Uc phi psi Vc (mform_sub a b) (fst hab) (snd hab) p X
            = mform_sub (mform_d Uc phi psi Vc a (fst ha) (snd ha))
                (mform_d Uc phi psi Vc b (fst hb) (snd hb)) p X).
    refine (mform_path_chart Uc phi psi Vc _ _ _ p X). intros i y hy v.
    rewrite (chart_form_sub _ _ i y hy v),
      (chart_form_mform_d Uc phi psi Vc _ (fst hab) (snd hab) i y hy v),
      (chart_form_mform_d Uc phi psi Vc a (fst ha) (snd ha) i y hy v),
      (chart_form_mform_d Uc phi psi Vc b (fst hb) (snd hb) i y hy v).
    set (Da := fun j => partials a (snd ha) i j).
    set (Db := fun j => partials b (snd hb) i j).
    assert (hE : IsFormDerivOn (Vc i) (cform (mform_sub a b) i)
                   (fun j z u => Da j z u - Db j z u)).
    { intros z hz u j.
      refine (rpartial_eq_on (Vc i) (oV i) (fun t => cform a i t u - cform b i t u) _ z hz j _
                (fun t ht => (chart_form_sub a b i t ht u)^) _).
      refine (derivable_pt_lim_minus _ _ 0 _ _ _ _).
      - exact (isformderivon_chart a (snd ha) i z hz u j).
      - exact (isformderivon_chart b (snd hb) i z hz u j). }
    refine (ap10 (ext_deriv_unique (Vc i) (oV i) _ _ (fun _ _ _ => idpath) _ _
                    (isformderivon_chart _ (snd hab) i) hE y hy) v @ _).
    exact (ext_deriv_sub Da Db y v).
  Qed.

  (** A form that is zero everywhere has [d] zero. *)
  Lemma mform_d_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} (w : mform k) (hw : IsManifoldForm psi Vc w)
    (hs : IsSmoothForm Uc phi psi Vc w) (e : forall p v, w p v = 0) (p : M)
    (X : Fin k.+1 -> tangent_space psi Vc p)
    : mform_d Uc phi psi Vc w hw hs p X = 0.
  Proof.
    pose proof (atlas_cover p) as c. strip_truncations. destruct c as [i u].
    rewrite (mform_d_chart Uc phi psi Vc w hw hs i p u X).
    set (y := phi i p). set (hy := chart_maps_to (IsChart := atlas_chart i) p u).
    refine (ap10 (ext_deriv_vanish (Vc i) (oV i) (cform w i) (fun z v hz => _) _
                    (isformderivon_chart w hs i) y hy) _).
    rewrite (chart_form_on Uc phi psi Vc w i z hz v). exact (e _ _).
  Qed.

  (** * 3. Closed and exact forms *)

  Definition IsMClosed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} (w : mform k) : Type
    := forall (hw : IsManifoldForm psi Vc w) (hs : IsSmoothForm Uc phi psi Vc w) p X,
       mform_d Uc phi psi Vc w hw hs p X = 0.

  (** Forms of degree [-1] are [0], as in Sjamaar. *)
  Definition IsMExact `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} : mform k -> Type
    := match k return mform k -> Type with
       | O => fun w => forall p v, w p v = 0
       | S k' => fun w => merely {eta : mform k' & {h : IsSmoothMForm eta
           & forall p X, mform_d Uc phi psi Vc eta (fst h) (snd h) p X = w p X}}
       end.

  Example ismexact_zero_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} (w : mform 0) : IsMExact w = forall p v, w p v = 0
    := idpath.

  Global Instance ishprop_ismclosed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} (w : mform k) : IsHProp (IsMClosed w).
  Proof. unfold IsMClosed. exact _. Qed.

  Global Instance ishprop_ismexact `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} (w : mform k) : IsHProp (IsMExact w).
  Proof. destruct k; cbn; exact _. Qed.

  Theorem mexact_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} (w : mform k) (he : IsMExact w) : IsMClosed w.
  Proof.
    destruct k as [|k].
    - intros hw hs p X. exact (mform_d_vanish w hw hs he p X).
    - cbn in he. strip_truncations. destruct he as [eta [h e]].
      intros hw hs p X.
      refine (mform_d_ext w _ hw hs (ismanifoldform_mform_d Uc phi psi Vc eta (fst h) (snd h))
                (issmoothform_mform_d Uc phi psi Vc eta (fst h) (snd h))
                (fun q v => (e q v)^) p X @ _).
      exact (mform_d_mform_d Uc phi psi Vc eta (fst h) (snd h) p X).
  Qed.

  Lemma ismexact_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (a b : mform k) (e : forall p v, a p v = b p v) (ha : IsMExact a)
    : IsMExact b.
  Proof.
    assert (eab : a = b).
    { apply path_forall; intro q. apply path_forall; intro v. exact (e q v). }
    destruct eab. exact ha.
  Qed.

  Lemma ismexact_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc} {k : nat} : IsMExact (k := k) (fun _ _ => 0).
  Proof.
    destruct k as [|k].
    - intros _ _. reflexivity.
    - refine (tr ((fun _ _ => 0); (issmoothmform_zero; fun p X => _))).
      exact (mform_d_vanish _ _ _ (fun _ _ => idpath) p X).
  Qed.

  Lemma ismexact_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      `{A : !IsSmoothAtlas Uc phi psi Vc}
      {k : nat} (a b : mform k) (ha : IsMExact a) (hb : IsMExact b)
    : IsMExact (mform_sub a b).
  Proof.
    destruct k as [|k].
    - intros p v. unfold mform_sub. rewrite (ha p v), (hb p v). change (0 - 0 = 0 :> R). cring_paths.
    - cbn in ha, hb. strip_truncations. destruct ha as [p [hp ep]], hb as [q [hq eq]].
      refine (tr (mform_sub p q; (issmoothmform_sub p q hp hq; fun r X => _))).
      refine (mform_d_sub p q hp hq _ r X @ _).
      unfold mform_sub. rewrite (ep r X), (eq r X). reflexivity.
  Qed.

End Closed.
