(** Extendability along [functor_susp f]. A family [P] over [Susp Y] is
    [n]-extendable along [functor_susp f] exactly when, for every pair
    of points over the poles, the family of dependent paths between them
    over [merid y] is [n]-extendable along [f]
    ([extendable_iff_functor_susp]); so also for [oo]
    ([ooextendable_iff_functor_susp]). Separated subuniverses
    ([SeparatedTypes]) use it: a type is local for [functor_susp f]
    exactly when its identity types are local for [f].

    The case [n = 1] is split essential surjectivity of a 0-functor
    between Π-groupoids, so it follows from the naturality square of
    [SuspensionUnivPropNat] by cancelling the equivalences
    [Susp_ind_inv] ([extension_iff_functor_susp]); the induction on [n]
    then applies it to the families of paths. The full universal
    property without funext would need wild hom-∞-groupoids, which
    neither Coq-HoTT nor Quince has.

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Suspension,
    [extension_iff_functor_susp] to [ooextendable_iff_functor_susp]; the
    Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md) and imports Coq-HoTT's WildCat,
    above the kernel line, so it is re-proved here onto Quince's wild
    categories.

    Contents:
    1. Extensions along [functor_susp f]
    2. Extendability along [functor_susp f]

    Layer: SyntheticHomotopy.
    Dependencies: Hierarchy Suspension; SyntheticHomotopy
    SuspensionFunctor, SuspensionUnivProp, SuspensionUnivPropNat;
    Categories Category, WildCore, WildPaths, WildPiSigma, WildEquivGpd;
    HoTT Basics, Types, Cubical.DPath, Extensions.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Cubical.DPath Extensions.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor SuspensionUnivProp
  SuspensionUnivPropNat.
From Quince.Categories Require Import Category WildCore WildPaths WildPiSigma
  WildEquivGpd.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. Extensions along [functor_susp f] *)

Section ExtensionSusp.
  Context {X Y : Type} (f : X -> Y) (P : Susp Y -> Type).

  (** The 0-groupoid structures of [SuspensionUnivProp] and
      [SuspensionUnivPropNat]. *)
  Local Existing Instances hom_Susp_ind_type hom_Susp_ind_data'
    is0functor_Susp_ind_inv issurjinj_Susp_ind_inv hom_Susp_ind_data''
    is0functor_functor_Susp_ind_data'' is0functor_functor_Susp_ind_data'
    issurjinj_functor_Susp_ind_data' is0functor_functor_Susp_ind_data
    is0functor_functor_Susp_ind_type.

  (** Extensions along [functor_susp f] are extensions along [f] of
      the dependent paths, for every pair of points on the poles. *)
  Definition extension_iff_functor_susp
    : (forall g, ExtensionAlong (functor_susp f) P g)
      <-> (forall NS g, ExtensionAlong f (fun x => DPath P (merid x) (fst NS) (snd NS)) g).
  Proof.
    transitivity (SplEssSurj (functor_Susp_ind_type f P)).
    { reflexivity. }
    etransitivity.
    { refine (isesssurj_iff_commsq (Susp_ind_inv_nat f P)). }
    etransitivity.
    { exact (isesssurj_iff_sigma _ _
               (fun NS => functor_Susp_ind_data' f P NS o functor_Susp_ind_data'' f P NS)). }
    apply iff_functor_forall; intros [N S]; cbn.
    etransitivity.
    { napply iffL_isesssurj; exact _. }
    reflexivity.
  Defined. (* data: both directions build extensions *)

  (** Backward, the extension of [g] takes [g]'s value at [North]. *)
  Example extension_iff_functor_susp_North
    (e : forall NS g, ExtensionAlong f (fun x => DPath P (merid x) (fst NS) (snd NS)) g)
    (g : forall a : Susp X, P (functor_susp f a))
    : (snd extension_iff_functor_susp e g).1 North = g North
    := idpath.

End ExtensionSusp.

(** * 2. Extendability along [functor_susp f] *)

Definition extendable_iff_functor_susp
  {X Y : Type} (f : X -> Y) (P : Susp Y -> Type) (n : nat)
  : ExtendableAlong n (functor_susp f) P
    <-> (forall NS, ExtendableAlong n f (fun x => DPath P (merid x) (fst NS) (snd NS))).
Proof.
  revert P; induction n as [|n IHn]; intros P; [ split; intros; exact tt | ].
  split.
  - intros [e1 en] [N S]; split.
    + apply extension_iff_functor_susp.
      exact e1.
    + cbn; intros h k.
      pose (h' := Susp_ind P N S h).
      pose (k' := Susp_ind P N S k).
      specialize (en h' k').
      assert (IH := fst (IHn _) en (1, 1)); clear IHn en.
      cbn in IH.
      refine (extendable_postcompose' n _ _ f _ IH); clear IH.
      intros y.
      refine (_ oE equiv_concat_l
                (transport_paths_FlFr_D (f := h') (g := k') (merid y) idpath)^ idpath).
      subst h' k'; cbn.
      rewrite (Susp_ind_beta_merid P N S h y), (Susp_ind_beta_merid P N S k y), concat_p1.
      refine (_ oE (equiv_moveR_Vp _ _ _)^-1).
      exact (equiv_path_inverse _ _ oE equiv_concat_r (concat_p1 _) _).
  - intros e; split.
    + apply extension_iff_functor_susp.
      intros NS; exact (fst (e NS)).
    + intros h k.
      apply (IHn _).
      intros [p q].
      specialize (e (h North, k South)).
      cbn in *; apply snd in e.
      refine (extendable_postcompose' n _ _ f _ (e _ _)); intros y.
      exact (equiv_concat_l (transport_paths_FlFr_D _ _) _
             oE equiv_concat_l (concat_pp_p _ _ _) _ oE equiv_moveR_Vp _ _ _).
Defined. (* data: both directions build extensions *)

Example extendable_iff_functor_susp_0 {X Y : Type} (f : X -> Y)
  (P : Susp Y -> Type) (NS : P North * P South)
  : fst (extendable_iff_functor_susp f P 0) tt NS = tt
  := idpath.

(** Extendability for every [n]. *)
Definition ooextendable_iff_functor_susp
  {X Y : Type} (f : X -> Y) (P : Susp Y -> Type)
  : ooExtendableAlong (functor_susp f) P
    <-> (forall NS, ooExtendableAlong f (fun x => DPath P (merid x) (fst NS) (snd NS))).
Proof.
  split; intros e.
  - intros NS n.
    apply extendable_iff_functor_susp.
    exact (e n).
  - intros n.
    apply extendable_iff_functor_susp.
    intros NS; exact (e NS n).
Defined. (* data: both directions build extensions *)

Example ooextendable_iff_functor_susp_0 {X Y : Type} (f : X -> Y)
  (P : Susp Y -> Type) (e : ooExtendableAlong (functor_susp f) P)
  (NS : P North * P South)
  : fst (ooextendable_iff_functor_susp f P) e NS 0%nat = tt
  := idpath.
