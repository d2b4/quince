(** Naturality of the universal property of the coequalizer, of
    [CoeqUnivProp], in the coequalized pair. A map of parallel pairs,
    [h : B -> B'] and [k : A -> A'] with homotopies [p : k o f == f' o h]
    and [q : k o g == g' o h], induces [functor_coeq h k p q]; for a
    family [P] over [Coeq f' g'], precomposition with it takes sections
    of [P] to sections of [P o functor_coeq h k p q]
    ([functor_Coeq_ind_type]), and precomposition with [k], with the
    dependent paths transported along [p] and [q], takes the data of
    [Coeq_ind] over [f'], [g'] to the data over [f], [g]
    ([functor_Coeq_ind_data]). Both are 0-functors, and restriction to
    the data commutes with them up to a transformation
    ([Coeq_ind_inv_nat]):

<<
    Coeq_ind_type f' g' P ---functor_Coeq_ind_type---> Coeq_ind_type f g (P o functor_coeq h k p q)
          |                                                      |
    Coeq_ind_inv f' g' P                      Coeq_ind_inv f g (P o functor_coeq h k p q)
          v                                                      v
    sig (Coeq_ind_data f' g' P) --functor_Coeq_ind_data--> sig (Coeq_ind_data f g (P o functor_coeq h k p q))
>>

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.CoeqUnivProp, section UnivPropNat; the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md) and imports Coq-HoTT's WildCat, above
    the kernel line, so it is re-proved here onto Quince's wild
    categories.

    Contents:
    1. The two 0-functors
    2. Restriction to the data is natural

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.CoeqUnivProp (lines 119–228:
    section UnivPropNat, functor_Coeq_ind_data, functor_Coeq_ind_type, their
    0-functors, Coeq_ind_inv_nat); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 100 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Colimits.Coeq Cubical.DPath Cubical.DPathSquare.
From Quince.Categories Require Import Category WildCore WildPaths WildPiSigma
  WildDisplayedTotal WildNatTrans.
From Quince.SyntheticHomotopy Require Import CoeqUnivProp.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. The two 0-functors *)

Section UnivPropNat.
  Context {B A : Type} (f g : B -> A) {B' A' : Type} (f' g' : B' -> A')
    (h : B -> B') (k : A -> A') (p : k o f == f' o h) (q : k o g == g' o h)
    (P : Coeq f' g' -> Type).

  Local Open Scope dpath_scope.

  (** The 0-groupoid structures of [CoeqUnivProp]. *)
  Local Existing Instances hom_total | 1.
  Local Existing Instances hom_paths | 2.
  Local Existing Instances isdgraph_Coeq_ind_data.

  (** The total graph of the data over [f], [g], over the pointwise
      paths of its base; left to search, the base would take the path
      graph of [hom_paths]. *)
  Local Instance hom_Coeq_ind_data_total
    : Hom (sig (Coeq_ind_data f g (P o functor_coeq h k p q)))
    := @hom_total _ (@hom_forall _ _ (fun a => hom_paths _)) _
         (isdgraph_Coeq_ind_data f g _).

  (** Data over [f'], [g'] give data over [f], [g]: precompose with
      [k], and move the dependent path over [cglue (h b)] along [p b]
      and [q b], and then along [functor_coeq_beta_cglue]. *)
  Definition functor_Coeq_ind_data
    : sig (Coeq_ind_data f' g' P)
      -> sig (Coeq_ind_data f g (P o functor_coeq h k p q)).
  Proof.
    intros [m r].
    exists (m o k).
    intros b.
    unfold Coeq_ind_data in r.
    apply (dp_compose' _ _ (functor_coeq_beta_cglue h k p q b)).
    nrefine (_ @Dp r (h b) @Dp _).
    1: exact (dp_compose coeq P (p b) (apD m (p b))).
    exact (dp_compose coeq P (q b)^ (apD m (q b)^)).
  Defined. (* data: the map of data, computed with *)

  Example functor_Coeq_ind_data_pr1 (x : sig (Coeq_ind_data f' g' P)) (a : A)
    : (functor_Coeq_ind_data x).1 a = x.1 (k a)
    := idpath.

  (** The action of [Coeq_ind _ _ _ o functor_coeq h k p q] on
      [cglue b]. *)
  Local Lemma Coeq_ind_functor_coeq_beta_cglue {b : B}
    {m : forall a' : A', P (coeq a')}
    {r : forall b' : B', DPath P (cglue b') (m (f' b')) (m (g' b'))}
    : apD (fun x => Coeq_ind P m r (functor_coeq h k p q x)) (cglue b)
      = (dp_compose' (functor_coeq h k p q) P (functor_coeq_beta_cglue h k p q b))^-1
          ((dp_compose coeq P (p b) (apD m (p b)) @Dp r (h b)) @Dp
          dp_compose coeq P (q b)^ (apD m (q b)^)).
  Proof.
    nrefine (ap _ _ @ (dp_apD_compose' _ _ _ (Coeq_ind P m r))^)^.
    lhs napply (dp_whiskerL _ (dp_apD_compose_inv coeq P (Coeq_ind P m r))^).
    lhs napply (dp_whiskerR _ (dp_whiskerR _ (dp_apD_compose_inv coeq P _)^)).
    lhs napply (dp_whiskerR _ (dp_whiskerL _ (Coeq_ind_beta_cglue _ _ _ _)^)).
    lhs napply (dp_whiskerR _ (dp_apD_pp _ _ _ _ _)^).
    exact (dp_apD_pp _ _ _ _ _)^.
  Qed.

  Local Instance is0functor_functor_Coeq_ind_data
    : Is0Functor functor_Coeq_ind_data.
  Proof.
    intros [m r] [n s] [u v].
    exists (u o k).
    intros b.
    lhs napply (whiskerL _ Coeq_ind_functor_coeq_beta_cglue^).
    rhs napply (whiskerR Coeq_ind_functor_coeq_beta_cglue^ _).
    napply moveL_Mp.
    lhs napply concat_p_pp.
    lhs nrefine (transport_paths_FlFr_D (cglue b) (Coeq_ind_homotopy P u v _))^.
    apply (ds_dp (Coeq_ind P m r o _) (Coeq_ind P n s o _) _ _ _).
    exact (dp_apD_nat (Coeq_ind_homotopy P u v o _) (cglue b)).
  Defined. (* data: the action on morphisms of data *)

  Example fmap_functor_Coeq_ind_data_pr1 (x y : sig (Coeq_ind_data f' g' P))
    (u : x $-> y) (a : A)
    : (fmap functor_Coeq_ind_data u).1 a = u.1 (k a)
    := idpath.

  (** Precomposition of sections with [functor_coeq h k p q]. *)
  Definition functor_Coeq_ind_type
    : Coeq_ind_type f' g' P -> Coeq_ind_type f g (P o functor_coeq h k p q)
    := fun x => x o functor_coeq h k p q.

  Example functor_Coeq_ind_type_coeq (x : Coeq_ind_type f' g' P) (a : A)
    : functor_Coeq_ind_type x (coeq a) = x (coeq (k a))
    := idpath.

  Local Instance is0functor_functor_Coeq_ind_type
    : Is0Functor functor_Coeq_ind_type
    := fun m n r => r o functor_coeq h k p q.

(** * 2. Restriction to the data is natural *)

  (** The square of the header commutes up to a transformation, whose
      component on the points is the identity. *)
  Definition Coeq_ind_inv_nat
    : Coeq_ind_inv f g (P o functor_coeq h k p q) o functor_Coeq_ind_type
      $=> functor_Coeq_ind_data o (Coeq_ind_inv f' g' P).
  Proof.
    intros m.
    exists (fun _ => idpath).
    intros b; simpl.
    lhs napply concat_1p; rhs napply concat_p1.
    rhs napply (dp_apD_compose' _ _ (functor_coeq_beta_cglue h k p q b) _).
    napply ap.
    nrefine (_ @ (dp_apD_pp _ _ _ _ _)^).
    rhs napply (dp_whiskerR _ (dp_apD_pp _ _ _ _ _)).
    lhs napply (dp_whiskerL _ (dp_apD_compose_inv _ _ _)^).
    exact (dp_whiskerR _ (dp_whiskerR _ (dp_apD_compose_inv _ _ _)^)).
  Defined. (* data: a transformation, its component on points computed with *)

  Example Coeq_ind_inv_nat_pr1 (m : Coeq_ind_type f' g' P) (a : A)
    : (Coeq_ind_inv_nat m).1 a = idpath
    := idpath.

End UnivPropNat.
