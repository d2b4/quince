(** The universal property of the suspension as an equivalence of wild
    0-groupoids, proved without function extensionality. For a family
    [P] over [Susp X], the sections [forall z, P z] form a 0-groupoid
    under pointwise paths, and the data [Susp_ind] takes, a point over
    each pole with a dependent path over each [merid x], form a
    0-groupoid as a Σ-type over the pairs of points, whose fibres are
    families of dependent paths under pointwise paths. Restricting a
    section to this data is an equivalence of 0-groupoids
    ([equiv_0gpd_Susp_ind]). An equivalence of the non-dependent types
    alone would lose the higher information; stated for dependent maps
    it keeps it. Naturality in [X] is in [SuspensionUnivPropNat].

    The 0-groupoid structure of the sections is [WildPiSigma]'s
    [hom_forall] over the path graph of each fibre, and that of the data
    is [WildPiSigma]'s [hom_sigma] over the same on each fibre; both are
    local instances here, as upstream's are.

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Suspension,
    section UnivProp; the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md) and imports
    Coq-HoTT's WildCat, above the kernel line, so it is re-proved here
    onto Quince's wild categories.

    Contents:
    1. The two 0-groupoids
    2. Restriction to the data is an equivalence

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Suspension (lines 271–336:
    section UnivProp, Susp_ind_type, Susp_ind_data', Susp_ind_data,
    Susp_ind_inv, its 0-functor, issurjinj_Susp_ind_inv; equiv_0gpd_Susp_ind
    new); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 57 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Cubical.DPath.
From Quince.Hierarchy Require Import Suspension.
From Quince.Categories Require Import Category WildCore WildPaths WildPiSigma
  WildFunctorCat WildEquiv WildEquivGpd WildZeroGpd.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. The two 0-groupoids *)

Section UnivProp.
  Context (X : Type) (P : Susp X -> Type).

  (** The sections of [P]: the domain of the equivalence. *)
  Definition Susp_ind_type := forall z : Susp X, P z.

  (** Pointwise paths. *)
  Local Instance hom_Susp_ind_type : Hom Susp_ind_type
    := @hom_forall _ P (fun z => hom_paths (P z)).

  (** Over a pair of points on the poles, the dependent paths over each
      [merid x]. *)
  Definition Susp_ind_data' (NS : P North * P South)
    := forall x : X, DPath P (merid x) (fst NS) (snd NS).

  Local Instance hom_Susp_ind_data' NS : Hom (Susp_ind_data' NS)
    := @hom_forall _ _ (fun x => hom_paths _).

  (** The codomain: the data [Susp_ind] takes. *)
  Definition Susp_ind_data := sig Susp_ind_data'.

  (** Restriction of a section to the data [Susp_ind] takes. *)
  Definition Susp_ind_inv : Susp_ind_type -> Susp_ind_data
    := fun h => ((h North, h South); fun x => apD h (merid x)).

  Example Susp_ind_inv_pr1 (h : Susp_ind_type)
    : (Susp_ind_inv h).1 = (h North, h South)
    := idpath.

  Local Instance is0functor_Susp_ind_inv : Is0Functor Susp_ind_inv.
  Proof.
    intros h k p.
    exists (path_prod' (p North) (p South)).
    intros x; cbn; unfold Susp_ind_data'.
    rewrite transport_forall_constant, transport_path_prod'; cbn.
    rewrite transport_paths_r, transport_paths_Fl.
    rewrite (apD_homotopic p (merid x)); cbn.
    rewrite <- ap_V, !concat_pp_p, concat_Vp, concat_p1.
    rewrite concat_p_pp, <- ap_pp, concat_Vp.
    apply concat_1p.
  Defined. (* data: the action on homotopies *)

  Example fmap_Susp_ind_inv_pr1 (h k : Susp_ind_type) (p : h $== k)
    : (fmap Susp_ind_inv p).1 = path_prod' (p North) (p South)
    := idpath.

(** * 2. Restriction to the data is an equivalence *)

  Local Instance issurjinj_Susp_ind_inv : IsSurjInj Susp_ind_inv.
  Proof.
    snapply Build_IsSurjInj.
    - intros [[n s] g].
      exists (Susp_ind P n s g).
      exists idpath.
      intros x; cbn.
      apply Susp_ind_beta_merid.
    - intros h k [p q].
      snapply Susp_ind.
      1: exact (ap fst p).
      1: exact (ap snd p).
      intros x; specialize (q x); cbn in q; unfold Susp_ind_data' in q.
      rewrite transport_forall_constant, <- (eta_path_prod p),
        transport_path_prod in q; cbn in q.
      rewrite transport_paths_r, transport_paths_Fl in q.
      rewrite transport_paths_FlFr_D, <- q.
      rewrite !concat_pp_p, concat_p_Vp.
      apply concat_V_pp.
  Defined. (* data: the inverse is Susp_ind, computed with *)

  Example esssurj_Susp_ind_inv (x : Susp_ind_data)
    : (esssurj Susp_ind_inv x).1 = Susp_ind P (fst x.1) (snd x.1) x.2
    := idpath.

  (** The universal property: sections of [P] are, as a 0-groupoid,
      the data [Susp_ind] takes. *)
  Definition equiv_0gpd_Susp_ind
    : Build_ZeroGpd Susp_ind_type _ _ _ _
      $<~> Build_ZeroGpd Susp_ind_data _ _ _ _.
  Proof.
    snapply Build_CatEquiv.
    1: exact (Build_Fun01 Susp_ind_inv).
    exact (isequiv_0gpd_issurjinj _).
  Defined. (* data: the equivalence, its map Susp_ind_inv *)

  Example equiv_0gpd_Susp_ind_apply (h : Susp_ind_type)
    : equiv_fun_0gpd equiv_0gpd_Susp_ind h = Susp_ind_inv h
    := idpath.

End UnivProp.
