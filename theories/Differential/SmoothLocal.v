(** Smoothness on a subset of [Rⁿ] is local: when every point of [U]
    has an open neighbourhood inside [U] on which [f] is smooth, [f] is
    smooth on [U] ([issmoothon_local]), and so for maps into [Rᵐ]
    ([issmoothmapon_local]). The neighbourhoods' families of iterated
    partials glue as Differential/SmoothOn's [smooth_family] glues the
    families of each order: at [y] the value at a word [w] of any family
    on any open neighbourhood of [y] is the same, since two such
    families agree on the meet of their neighbourhoods
    (Tensor/IteratedPartialsOpen's [iterated_partials_on_unique]), so
    the type of such values is a proposition ([LocalValue],
    [local_value]); off [U], decided by [ExcludedMiddle], the glued
    family is [0] ([local_family]). Smoothness also passes to a map
    agreeing with [f] on [U] ([issmoothon_ext]). Examples: [LocalValue]
    and [local_family] unfold to their definitions.

    Original. Michor, *Topics in Differential Geometry* (AMS Graduate
    Studies in Mathematics 93, 2008), 1.3 (p. 3), defines smooth
    mappings between manifolds chart by chart around each point; this
    file is the step that turns such local statements into smoothness
    on an open set.

    Contents:
    1. Restriction and agreement
    2. Values of local families
    3. Gluing

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Orders Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import FreeModule.
From Quince.Analysis Require Import OpenVec PartialIncrement ContinuityVec OpenSubsets.
From Quince.Tensor Require Import IteratedPartialsOpen.
From Quince.Differential Require Import CkOn SmoothOn.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Restriction and agreement *)

Lemma isiteratedpartialson_subset `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U V : fvec (R := R) n -> HProp)
  (sVU : subset V U) (K : nat) (f : fvec (R := R) n -> R)
  (P : list (Fin n) -> fvec (R := R) n -> R) (hP : IsIteratedPartialsOn U K f P)
  : IsIteratedPartialsOn V K f P.
Proof.
  split.
  - intros y v. exact (fst hP y (sVU y v)).
  - intros w hw y v. exact (snd hP w hw y (sVU y v)).
Qed.

(** A map agreeing on [U] with a smooth one is smooth there, with the
    same family. *)
Lemma issmoothon_ext `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f g : fvec (R := R) n -> R)
  (hfg : forall y, U y -> f y = g y) (hf : IsSmoothOn U f) : IsSmoothOn U g.
Proof.
  strip_truncations. destruct hf as [P hP]. apply tr. exists P. intro K.
  destruct (hP K) as [[h0 hs] hc]. exact ((fun y u => h0 y u @ hfg y u, hs), hc).
Qed.

(** * 2. Values of local families *)

(** The values at [w] and [y] of the families of [f] of order
    [length w] on open neighbourhoods of [y]. *)
Definition LocalValue `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (f : fvec (R := R) n -> R) (w : list (Fin n))
  (y : fvec (R := R) n) : Type
  := {v : R & merely {V : fvec (R := R) n -> HProp & {P : list (Fin n) -> fvec (R := R) n -> R
       & (IsOpenVec V * V y * IsIteratedPartialsOn V (length w) f P * (P w y = v))%type}}}.

Example localvalue_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (f : fvec (R := R) n -> R) (w : list (Fin n))
  (y : fvec (R := R) n)
  : LocalValue f w y
    = {v : R & merely {V : fvec (R := R) n -> HProp & {P : list (Fin n) -> fvec (R := R) n -> R
        & (IsOpenVec V * V y * IsIteratedPartialsOn V (length w) f P * (P w y = v))%type}}}
  := idpath.

(** There is at most one: two families agree on the meet of their
    neighbourhoods. *)
Global Instance ishprop_localvalue `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (f : fvec (R := R) n -> R) (w : list (Fin n))
  (y : fvec (R := R) n) : IsHProp (LocalValue f w y).
Proof.
  apply hprop_allpath. intros [v p] [v' p']. apply path_sigma_hprop; cbn.
  strip_truncations. destruct p as [V [P [[[oV vy] hP] e]]], p' as [V' [P' [[[oV' vy'] hP'] e']]].
  rewrite <- e, <- e'.
  exact (iterated_partials_on_unique (V ⊓ V') (isopenvec_meet V V' oV oV') (length w) f f P P'
           (fun _ _ => idpath) (isiteratedpartialson_subset V _ (fun _ m => fst m) _ f P hP)
           (isiteratedpartialson_subset V' _ (fun _ m => snd m) _ f P' hP') w (leq_refl _) y
           (vy, vy')).
Qed.

(** [f] is smooth near every point of [U], inside [U]. *)
Definition IsSmoothNear `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
  : Type
  := forall y, U y -> merely {V : fvec (R := R) n -> HProp
       & (IsOpenVec V * V y * subset V U * IsSmoothOn V f)%type}.

Example issmoothnear_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
  : IsSmoothNear U f
    = forall y, U y -> merely {V : fvec (R := R) n -> HProp
        & (IsOpenVec V * V y * subset V U * IsSmoothOn V f)%type}
  := idpath.

(** And at least one, on [U], when [f] is smooth near every point of
    [U]. *)
Definition local_value `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
  (hloc : IsSmoothNear U f) (w : list (Fin n)) (y : fvec (R := R) n) (u : U y)
  : LocalValue f w y.
Proof.
  pose proof (hloc y u) as h. strip_truncations. destruct h as [V [[[oV vy] _] hV]].
  strip_truncations. destruct hV as [P hP].
  exact (P w y; tr (V; (P; (oV, vy, fst (hP (length w)), idpath)))).
Defined. (* data: local_family reads its value *)

(** * 3. Gluing *)

Section Glue.

  (** The glued family: [local_value] on [U], [0] off it. *)
  Definition local_family `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
    (hloc : IsSmoothNear U f) : list (Fin n) -> fvec (R := R) n -> R
    := fun w y => match LEM (U y) _ with
                  | inl u => (local_value U f hloc w y u).1
                  | inr _ => 0
                  end.

  Example local_family_at `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
    (hloc : IsSmoothNear U f) (w : list (Fin n)) (y : fvec (R := R) n)
    : local_family U f hloc w y
      = match LEM (U y) _ with
        | inl u => (local_value U f hloc w y u).1
        | inr _ => 0
        end
    := idpath.

  (** On an open [V] inside [U] the glued family agrees with every
      family on [V] up to its order. *)
  Lemma local_family_agree `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
    (hloc : IsSmoothNear U f) (V : fvec (R := R) n -> HProp) (oV : IsOpenVec V)
    (sVU : subset V U) (K : nat) (P : list (Fin n) -> fvec (R := R) n -> R)
    (hP : IsIteratedPartialsOn V K f P) (w : list (Fin n)) (hw : (length w <= K)%nat)
    (y : fvec (R := R) n) (v : V y)
    : local_family U f hloc w y = P w y.
  Proof.
    unfold local_family. destruct (LEM (U y) _) as [u | nu]; [| destruct (nu (sVU y v))].
    destruct (local_value U f hloc w y u) as [x p]; cbn.
    strip_truncations. destruct p as [V' [P' [[[oV' vy'] hP'] e]]]. rewrite <- e.
    exact (iterated_partials_on_unique (V' ⊓ V) (isopenvec_meet V' V oV' oV) (length w) f f P' P
             (fun _ _ => idpath) (isiteratedpartialson_subset V' _ (fun _ m => fst m) _ f P' hP')
             (isiteratedpartialson_subset V _ (fun _ m => snd m) _ f P
                (isiteratedpartialson_le V K (length w) f P hw hP))
             w (leq_refl _) y (vy', v)).
  Qed.

  (** Smoothness is local: the glued family serves on [U] for every
      order, since near each point of [U] it agrees with a family on a
      neighbourhood. *)
  Theorem issmoothon_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
    (hloc : IsSmoothNear U f) : IsSmoothOn U f.
  Proof.
    set (G := local_family U f hloc).
    apply tr. exists G. intro K. split; [split|].
    - intros y u. pose proof (hloc y u) as h. strip_truncations.
      destruct h as [V [[[oV vy] sV] hV]]. strip_truncations. destruct hV as [P hP].
      exact (local_family_agree U f hloc V oV sV 0 P (fst (hP 0%nat)) nil (leq_refl _) y vy
               @ fst (fst (hP 0%nat)) y vy).
    - intros w hw y u i. pose proof (hloc y u) as h. strip_truncations.
      destruct h as [V [[[oV vy] sV] hV]]. strip_truncations. destruct hV as [P hP].
      destruct (hP K) as [hPK _].
      pose proof (oV y vy) as hr. strip_truncations. destruct hr as [r [pr hr]].
      refine (transport (rpartial (G w) y i)
                (local_family_agree U f hloc V oV sV K P hPK (i :: w) hw y vy)^ _).
      refine (rpartial_local (P w) (G w) y i _ r pr _ (snd hPK w hw y vy i)).
      intros k hk.
      exact (local_family_agree U f hloc V oV sV K P hPK w (leq_succ_l hw) (y + k) (hr k hk))^.
    - intros w hw y u. pose proof (hloc y u) as h. strip_truncations.
      destruct h as [V [[[oV vy] sV] hV]]. strip_truncations. destruct hV as [P hP].
      destruct (hP K) as [hPK hc].
      pose proof (oV y vy) as hr. strip_truncations. destruct hr as [r [pr hr]].
      refine (continuous_at_vec_local _ _ y r pr _ (hc w hw y vy)).
      intros k hk. apply path_forall; intro i.
      exact (local_family_agree U f hloc V oV sV K P hPK (i :: w) hw (y + k) (hr k hk))^.
  Qed.

  (** The same for maps into [Rᵐ], coordinate by coordinate. *)
  Theorem issmoothmapon_local `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n m : nat} (U : fvec (R := R) n -> HProp)
    (f : fvec (R := R) n -> fvec (R := R) m)
    (hloc : forall y, U y -> merely {V : fvec (R := R) n -> HProp
              & (IsOpenVec V * V y * subset V U * IsSmoothMapOn V f)%type})
    : IsSmoothMapOn U f.
  Proof.
    intro j. apply issmoothon_local. intros y u. pose proof (hloc y u) as h.
    strip_truncations. destruct h as [V [[[oV vy] sV] hV]].
    exact (tr (V; (oV, vy, sV, hV j))).
  Qed.

End Glue.
