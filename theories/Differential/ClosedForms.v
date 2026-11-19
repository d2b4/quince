(** Closed and exact forms on an open set of [Rⁿ]. A form on [U] is smooth when
    it is a form on [U] with smooth coefficients ([IsSmoothFormOn]), closed
    when [d] of it vanishes on [U] ([IsClosedOn]), and exact when it is [d] of
    a smooth form on [U], or zero on [U] in degree [0] ([IsExactOn]), with no
    family of partials chosen in either: each quantifies over every family of
    first partials ([IsFormDerivOn]), and [d] does not depend on the family
    ([ext_deriv_unique]). Exact forms are closed ([exact_closed]), by
    [d ∘ d = 0], and differences of exact forms are exact ([isexacton_sub]).

    Original, over [Differential/ChartExtDeriv], [SmoothForm] and [FormSums].
    Michor, *Topics in Differential Geometry* (2008), author's PDF, 11.1
    (p. 131); Sjamaar, *Manifolds and Differential Forms*, revised edition
    (2017), section 10.3, before Theorem 10.25 (p. 135), no forms below degree
    [0].

    Contents:
    1. Closed and exact forms
    2. Derivatives on an open set
    3. Exact forms

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Update CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Tensor Require Import Multilinear Alternating.
From Quince.Analysis Require Import Derivatives OpenVec PartialIncrement.
From Quince.Differential Require Import CkOn SmoothOn SmoothLocal Forms ExtDeriv FormSums
  FormPartials ChartExtDeriv.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Closed and exact forms *)

Section Definitions.

  Context `{Funext} {n : nat} (U : fvec (R := R) n -> HProp).

  Definition form_sub {k : nat} (a b : form n k) : form n k := fun x v => a x v - b x v.

  Definition IsSmoothFormOn `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k) : Type
    := prod (IsFormOn U w) (forall v, IsSmoothOn U (fun y => w y v)).

  (** [D] is a family of first partials of [w] on [U]. *)
  Definition IsFormDerivOn `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k) (D : Fin n -> form n k) : Type
    := forall y, U y -> forall v j, rpartial (fun z => w z v) y j (D j y v).

  Definition IsClosedOn `{lem : ExcludedMiddle} `{ua : Univalence} {k : nat} (w : form n k) : Type
    := forall D, IsFormDerivOn w D -> forall x, U x -> ext_deriv D x = fun _ => 0.

  (** Forms of degree [-1] are [0], as in Sjamaar. *)
  Definition IsExactOn `{lem : ExcludedMiddle} `{ua : Univalence} {k : nat} : form n k -> Type
    := match k return form n k -> Type with
       | O => fun w => forall x, U x -> w x = fun _ => 0
       | S k' => fun w => merely {eta : form n k' & prod (IsSmoothFormOn eta)
           (forall D, IsFormDerivOn eta D -> forall x, U x -> ext_deriv D x = w x)}
       end.

  Example form_sub_at {k : nat} (a b : form n k) (x : fvec (R := R) n) (v : Fin k -> fvec (R := R) n)
    : form_sub a b x v = a x v - b x v
    := idpath.

  Global Instance ishprop_isclosedon `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k) : IsHProp (IsClosedOn w).
  Proof. unfold IsClosedOn. exact _. Qed.

  Global Instance ishprop_isexacton `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k) : IsHProp (IsExactOn w).
  Proof. destruct k; cbn; exact _. Qed.

End Definitions.

(** * 2. Derivatives on an open set *)

Section Deriv.

  Context `{Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U).

  Lemma isformderivon_partials `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (K : nat) (w : form n k) (P : list (Fin n) -> form n k)
    (hP : IsFormPartialsOn U K.+1 w P) : IsFormDerivOn U w (fun j => P [j]).
  Proof.
    intros y uy v j.
    exact (rpartial_eq_on U oU (fun z => P nil z v) _ y uy j _ (fst (fst (hP v)))
             (snd (fst (hP v)) nil _ y uy j)).
  Qed.

  (** Forms equal on [U] have one [d] on [U], through any first partials. *)
  Lemma ext_deriv_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (a b : form n k) (e : forall z v, U z -> a z v = b z v)
    (Da Db : Fin n -> form n k) (ha : IsFormDerivOn U a Da) (hb : IsFormDerivOn U b Db)
    (y : fvec (R := R) n) (uy : U y)
    : ext_deriv Da y = ext_deriv Db y.
  Proof.
    refine (ext_deriv_at _ _ y _). intro j. apply path_forall; intro v.
    exact (rpartial_unique_on U oU _ _ y uy j _ _ (fun z uz => e z v uz) (ha y uy v j) (hb y uy v j)).
  Qed.

  Lemma isformderivon_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} : IsFormDerivOn (k := k) U (fun _ _ => 0) (fun _ _ _ => 0).
  Proof. intros y _ v j. exact (derivable_pt_lim_const 0 0). Qed.

  (** A form zero on [U] has [d = 0] on [U]. *)
  Lemma ext_deriv_vanish `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k) (e : forall z v, U z -> w z v = 0)
    (D : Fin n -> form n k) (hD : IsFormDerivOn U w D) (y : fvec (R := R) n) (uy : U y)
    : ext_deriv D y = fun _ => 0.
  Proof.
    refine (ext_deriv_unique w _ e D _ hD isformderivon_zero y uy @ _).
    apply path_forall; intro v. exact (ext_deriv_const_zero y v).
  Qed.

  Lemma isformon_form_zero `{ua : Univalence}
      {k : nat} : IsFormOn (n := n) (k := k) U (fun _ _ => 0).
  Proof.
    intros _ _. split.
    - constructor; intros; cbn beta; [cring_paths | change (0 = r * 0 :> R); cring_paths].
    - intros v a b q e. reflexivity.
  Qed.

  Lemma issmoothformon_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} : IsSmoothFormOn (n := n) (k := k) U (fun _ _ => 0).
  Proof. exact (isformon_form_zero, fun v => issmoothon_const U oU 0). Qed.

  Lemma isformon_form_sub `{ua : Univalence}
      {k : nat} (a b : form n k) (ha : IsFormOn U a) (hb : IsFormOn U b)
    : IsFormOn U (form_sub a b).
  Proof.
    intros y uy. destruct (ha y uy) as [ma aa], (hb y uy) as [mb ab]. split.
    - constructor.
      + intros v i s t. unfold form_sub.
        refine (ap011 (fun p q => p - q) (multilinear_plus (f := a y) v i s t)
                  (multilinear_plus (f := b y) v i s t) @ _). cring_paths.
      + intros v i c s. unfold form_sub.
        refine (ap011 (fun p q => p - q) (multilinear_scalar (f := a y) v i c s)
                  (multilinear_scalar (f := b y) v i c s) @ _).
        change (c * a y (update v i s) - c * b y (update v i s)
                = c * (a y (update v i s) - b y (update v i s))).
        cring_paths.
    - intros v s t q e. unfold form_sub.
      rewrite (alternating_eq (a y) v s t q e), (alternating_eq (b y) v s t q e). cring_paths.
  Qed.

  Lemma issmoothon_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      (f g : fvec (R := R) n -> R) (hf : IsSmoothOn U f) (hg : IsSmoothOn U g)
    : IsSmoothOn U (fun y => f y - g y).
  Proof.
    refine (issmoothon_ext U (fun y => f y + (- (1)) * g y) _ (fun y _ => _)
              (issmoothon_plus U oU _ _ hf
                 (issmoothon_mult U oU _ _ (issmoothon_const U oU _) hg))).
    cring_paths.
  Qed.

  Lemma issmoothformon_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (a b : form n k) (ha : IsSmoothFormOn U a)
    (hb : IsSmoothFormOn U b) : IsSmoothFormOn U (form_sub a b).
  Proof.
    exact (isformon_form_sub a b (fst ha) (fst hb),
           fun v => issmoothon_sub _ _ (snd ha v) (snd hb v)).
  Qed.

  Lemma isformderivon_form_family `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k) (hw : IsSmoothFormOn U w)
    : IsFormDerivOn U w (fun j => form_family U oU w (snd hw) [j]).
  Proof. exact (isformderivon_partials 0 w _ (isformpartialson_form_family U oU w (snd hw) 1)). Qed.

  (** * 3. Exact forms *)

  (** Exact forms are closed: [d ∘ d = 0]. *)
  Theorem exact_closed `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (w : form n k) (he : IsExactOn U w) : IsClosedOn U w.
  Proof.
    destruct k as [|k]; intros D hD x ux.
    - refine (ext_deriv_vanish w (fun z v uz => ap10 (he z uz) v) D hD x ux).
    - cbn in he. strip_truncations. destruct he as [eta [heta e]].
      set (P := form_family U oU eta (snd heta)).
      pose proof (isformpartialson_form_family U oU eta (snd heta)) as hP.
      pose proof (isformderivon_partials 0%nat _ _ (ext_deriv_partials U 1%nat eta P (hP 2%nat))) as hd.
      refine (ext_deriv_unique w (ext_deriv (fun j => P [j]))
                (fun z v uz => (ap10 (e _ (isformderivon_form_family eta heta) z uz) v)^)
                D _ hD hd x ux @ _).
      exact (ext_deriv_ext_deriv U oU eta P (hP 2%nat) x ux).
  Qed.

  Lemma isexacton_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (a b : form n k) (e : forall y v, U y -> a y v = b y v)
    (ha : IsExactOn U a) : IsExactOn U b.
  Proof.
    destruct k as [|k].
    - intros x ux. apply path_forall; intro v. exact ((e x v ux)^ @ ap10 (ha x ux) v).
    - cbn in *. refine (Trunc_functor (-1) _ ha). intros [eta [heta h]].
      refine (eta; (heta, fun D hD x ux => h D hD x ux @ _)).
      apply path_forall; intro v. exact (e x v ux).
  Qed.

  Lemma isexacton_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} : IsExactOn (n := n) (k := k) U (fun _ _ => 0).
  Proof.
    destruct k as [|k].
    - intros x _. reflexivity.
    - refine (tr ((fun _ _ => 0); (issmoothformon_zero, fun D hD x ux => _))).
      exact (ext_deriv_vanish _ (fun _ _ _ => idpath) D hD x ux).
  Qed.

  (** The difference of two exact forms is exact. *)
  Lemma isexacton_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      {k : nat} (a b : form n k) (ha : IsExactOn U a) (hb : IsExactOn U b)
    : IsExactOn U (form_sub a b).
  Proof.
    destruct k as [|k].
    - intros x ux. apply path_forall; intro v. unfold form_sub.
      rewrite (ap10 (ha x ux) v), (ap10 (hb x ux) v). change (0 - 0 = 0 :> R). cring_paths.
    - cbn in ha, hb. strip_truncations. destruct ha as [p [hp ep]], hb as [q [hq eq]].
      refine (tr (form_sub p q; (issmoothformon_sub p q hp hq, fun D hD x ux => _))).
      set (Dp := fun j => form_family U oU p (snd hp) [j]).
      set (Dq := fun j => form_family U oU q (snd hq) [j]).
      assert (hE : IsFormDerivOn U (form_sub p q) (fun j y u => Dp j y u - Dq j y u)).
      { intros y uy v j. refine (derivable_pt_lim_minus _ _ 0 _ _ _ _).
        - exact (isformderivon_form_family p hp y uy v j).
        - exact (isformderivon_form_family q hq y uy v j). }
      refine (ext_deriv_unique _ _ (fun _ _ _ => idpath) D _ hD hE x ux @ _).
      apply path_forall; intro v. refine (ext_deriv_sub Dp Dq x v @ _).
      unfold form_sub.
      exact (ap011 (fun s t => s - t)
               (ap10 (ep _ (isformderivon_form_family p hp) x ux) v)
               (ap10 (eq _ (isformderivon_form_family q hq) x ux) v)).
  Qed.

End Deriv.
