(** The universal property of the coequalizer as an equivalence of wild
    0-groupoids, proved without function extensionality. For a family
    [P] over [Coeq f g], the sections [forall z, P z] form a 0-groupoid
    under pointwise paths, and the data [Coeq_ind] takes, a section [h]
    over the points with dependent paths [h (f b)] to [h (g b)] over
    each [cglue b], form a 0-groupoid as the total space of a displayed
    0-groupoid: a morphism over [p : h == k] is a witness that [p]
    commutes with the dependent paths. Restricting a section to this
    data is an equivalence of 0-groupoids ([equiv_0gpd_Coeq_ind]). An
    equivalence of the non-dependent types alone would lose the higher
    information; stated for dependent maps it keeps it.

    The 0-groupoid structure of the sections is [WildPiSigma]'s
    [hom_forall] over the path graph of each fibre, and that of the
    data is [WildDisplayedTotal]'s [hom_total]; both are local
    instances here, ranked as upstream ranks them. Composition is
    diagrammatic, as in [WildCore], so the displayed composite of [p']
    over [p] and [q'] over [q] lies over [p @ q] where Coq-HoTT writes
    [q $o p]. Naturality in the coequalized pair is in
    [CoeqUnivPropNat].

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.CoeqUnivProp, section UnivProp; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories.

    Contents:
    1. The two 0-groupoids
    2. Restriction to the data is an equivalence

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.CoeqUnivProp (lines 1–117:
    section UnivProp, Coeq_ind_type, Coeq_ind_data and its displayed
    0-groupoid, Coeq_ind_inv, issurjinj_Coeq_ind_inv, equiv_0gpd_Coeq_ind);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 204 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Coeq Cubical.DPath.
From Quince.Categories Require Import WildCore WildPaths WildPiSigma
  WildDisplayed WildDisplayedTotal WildFunctorCat WildEquiv WildEquivGpd
  WildZeroGpd.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. The two 0-groupoids *)

Section UnivProp.
  Context {B A : Type} (f g : B -> A) (P : Coeq f g -> Type).

  (** The graph of a sigma-type is its total graph, before the path
      graph that [hom_paths] gives every type. *)
  Local Existing Instances hom_total | 1.
  Local Existing Instances hom_paths | 2.

  (** The sections of [P]: the domain of the equivalence. *)
  Definition Coeq_ind_type := forall z : Coeq f g, P z.

  (** Over a section [h] on the points, the dependent paths over each
      [cglue b]. *)
  Definition Coeq_ind_data (h : forall a : A, P (coeq a))
    := forall b : B, DPath P (cglue b) (h (f b)) (h (g b)).

  (** Over [p : h == k], the witnesses that [p] commutes with the
      dependent paths over [h] and [k]. *)
  Local Instance isdgraph_Coeq_ind_data : IsDGraph Coeq_ind_data
    := fun h k p r s =>
         forall b, ap (transport P (cglue b)) (p (f b)) @ s b = r b @ p (g b).

  Local Instance isd01cat_Coeq_ind_data : IsD01Cat Coeq_ind_data.
  Proof.
    snapply Build_IsD01Cat.
    - intros h h' b; exact (concat_1p_p1 _).
    - intros h k j p q h' k' j' p' q' b.
      lhs napply (whiskerR (ap_pp _ _ _)).
      lhs napply concat_pp_p.
      lhs napply (whiskerL _ (q' b)).
      lhs napply concat_p_pp.
      lhs napply (whiskerR (p' b)).
      napply concat_pp_p.
  Defined. (* data: the displayed identities and composites *)

  Local Instance isd0gpd_Coeq_ind_data : IsD0Gpd Coeq_ind_data.
  Proof.
    intros h k p r s p' b.
    lhs napply (whiskerR (ap_V _ _)).
    napply moveL_pV.
    lhs napply concat_pp_p.
    lhs napply (whiskerL _ (p' b)^).
    lhs napply concat_p_pp.
    lhs napply (whiskerR (concat_Vp _)).
    napply concat_1p.
  Defined. (* data: the displayed reversals *)

  (** Restriction of a section to the data [Coeq_ind] takes. *)
  Definition Coeq_ind_inv : Coeq_ind_type -> sig Coeq_ind_data
    := fun h => (h o coeq; fun b => apD h (cglue b)).

  Example Coeq_ind_inv_pr1 (h : Coeq_ind_type) (a : A)
    : (Coeq_ind_inv h).1 a = h (coeq a)
    := idpath.

  Local Instance is0functor_Coeq_ind_inv : Is0Functor Coeq_ind_inv.
  Proof.
    intros h k p.
    exists (p o coeq).
    intros b.
    napply moveL_pM.
    exact ((apD_homotopic p (cglue b))^).
  Defined. (* data: the action on homotopies *)

  Example fmap_Coeq_ind_inv_pr1 (h k : Coeq_ind_type) (p : h $== k) (a : A)
    : (fmap Coeq_ind_inv p).1 a = p (coeq a)
    := idpath.

(** * 2. Restriction to the data is an equivalence *)

  Local Instance issurjinj_Coeq_ind_inv : IsSurjInj Coeq_ind_inv.
  Proof.
    snapply Build_IsSurjInj.
    - intros [h r].
      exists (Coeq_ind P h r).
      exists (fun a => idpath).
      intros b.
      apply equiv_1p_q1.
      symmetry.
      napply Coeq_ind_beta_cglue.
    - intros h k [p p'].
      snapply Coeq_ind.
      1: exact p.
      intros b; specialize (p' b).
      lhs napply transport_paths_FlFr_D.
      lhs napply concat_pp_p.
      lhs napply (whiskerL _ p').
      lhs napply concat_p_pp.
      lhs napply (whiskerR (concat_Vp _)).
      napply concat_1p.
  Defined. (* data: the inverse is Coeq_ind, computed with *)

  Example esssurj_Coeq_ind_inv (x : sig Coeq_ind_data)
    : (esssurj Coeq_ind_inv x).1 = Coeq_ind P x.1 x.2
    := idpath.

  (** The universal property: sections of [P] are, as a 0-groupoid,
      the data [Coeq_ind] takes. *)
  Definition equiv_0gpd_Coeq_ind
    : Build_ZeroGpd Coeq_ind_type _ _ _ _
      $<~> Build_ZeroGpd (sig Coeq_ind_data) _ _ _ _.
  Proof.
    snapply Build_CatEquiv.
    1: exact (Build_Fun01 Coeq_ind_inv).
    exact (isequiv_0gpd_issurjinj _).
  Defined. (* data: the equivalence, its map Coeq_ind_inv *)

  Example equiv_0gpd_Coeq_ind_apply (h : Coeq_ind_type)
    : equiv_fun_0gpd equiv_0gpd_Coeq_ind h = Coeq_ind_inv h
    := idpath.

End UnivProp.
