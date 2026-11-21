(** Naturality of the universal property of the suspension, of
    [SuspensionUnivProp], in the suspended type. For [f : X -> Y] and a
    family [P] over [Susp Y], precomposition with [functor_susp f] takes
    sections of [P] to sections of [P o functor_susp f]
    ([functor_Susp_ind_type]), and precomposition with [f], with each
    dependent path moved along [functor_susp_beta_merid], takes the data
    of [Susp_ind] over [Y] to the data over [X]
    ([functor_Susp_ind_data]). Both are 0-functors, the second a
    Σ-functor over the identity of the pairs of points, and restriction
    to the data commutes with them up to a transformation
    ([Susp_ind_inv_nat]):

<<
    Susp_ind_type Y P ---functor_Susp_ind_type---> Susp_ind_type X (P o functor_susp f)
          |                                                  |
    Susp_ind_inv Y P                         Susp_ind_inv X (P o functor_susp f)
          v                                                  v
    Susp_ind_data Y P --functor_Susp_ind_data--> Susp_ind_data X (P o functor_susp f)
>>

    The fibrewise functor is a composite: precomposition with [f]
    ([functor_Susp_ind_data'']) into an intermediate family of
    dependent paths over [merid (f x)], then a fibrewise equivalence of
    types ([equiv_Susp_ind_data']), so an equivalence of 0-groupoids
    ([issurjinj_functor_Susp_ind_data']).

    Adapted from Coq-HoTT (commit fd312335), module Homotopy.Suspension,
    section UnivPropNat; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md) and
    imports Coq-HoTT's WildCat, above the kernel line, so it is
    re-proved here onto Quince's wild categories.

    Contents:
    1. The fibrewise 0-functors
    2. The two 0-functors
    3. Restriction to the data is natural

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Suspension (lines 337–450:
    section UnivPropNat to Susp_ind_inv_nat, Susp_ind_data'',
    functor_Susp_ind_data'', equiv_Susp_ind_data', functor_Susp_ind_data',
    functor_Susp_ind_data, functor_Susp_ind_type, their 0-functors); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 98 upstream lines; mechanical.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Cubical.DPath.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor SuspensionUnivProp.
From Quince.Categories Require Import Category WildCore WildPaths WildPiSigma
  WildEquivGpd WildNatTrans.

Local Open Scope path_scope.
Local Open Scope wild_scope.

(** * 1. The fibrewise 0-functors *)

Section UnivPropNat.
  Context {X Y : Type} (f : X -> Y) (P : Susp Y -> Type).

  (** The 0-groupoid structures of [SuspensionUnivProp]. *)
  Local Existing Instances hom_Susp_ind_type hom_Susp_ind_data'
    is0functor_Susp_ind_inv.

  (** The intermediate family: dependent paths over [merid (f x)]. *)
  Definition Susp_ind_data'' (NS : P North * P South)
    := forall x : X, DPath P (merid (f x)) (fst NS) (snd NS).

  Local Instance hom_Susp_ind_data'' NS : Hom (Susp_ind_data'' NS)
    := @hom_forall _ _ (fun x => hom_paths _).

  (** Precomposition with [f], the first fibrewise functor. *)
  Definition functor_Susp_ind_data'' (NS : P North * P South)
    : Susp_ind_data' Y P NS -> Susp_ind_data'' NS
    := fun g x => g (f x).

  Example functor_Susp_ind_data''_apply (NS : P North * P South)
    (g : Susp_ind_data' Y P NS) (x : X)
    : functor_Susp_ind_data'' NS g x = g (f x)
    := idpath.

  Local Instance is0functor_functor_Susp_ind_data'' NS
    : Is0Functor (functor_Susp_ind_data'' NS)
    := fun g h p a => p (f a).

  (** The second: at each [x] an equivalence of types, moving a
      dependent path along [functor_susp_beta_merid]. *)
  Definition equiv_Susp_ind_data' (NS : P North * P South) (x : X)
    : DPath P (merid (f x)) (fst NS) (snd NS)
      <~> DPath (P o functor_susp f) (merid x) (fst NS) (snd NS).
  Proof.
    etransitivity.
    - napply (equiv_transport (fun p => DPath P p (fst NS) (snd NS))).
      symmetry; apply functor_susp_beta_merid.
    - symmetry.
      exact (dp_compose (functor_susp f) P (merid x)).
  Defined. (* data: an equivalence, computed with *)

  Example equiv_Susp_ind_data'_apply (NS : P North * P South) (x : X)
    (g : DPath P (merid (f x)) (fst NS) (snd NS))
    : equiv_Susp_ind_data' NS x g
      = (dp_compose (functor_susp f) P (merid x))^-1
          (transport (fun p => DPath P p (fst NS) (snd NS))
             (functor_susp_beta_merid f x)^ g)
    := idpath.

  Definition functor_Susp_ind_data' (NS : P North * P South)
    : Susp_ind_data'' NS -> Susp_ind_data' X (P o functor_susp f) NS
    := fun g x => equiv_Susp_ind_data' NS x (g x).

  Local Instance is0functor_functor_Susp_ind_data' NS
    : Is0Functor (functor_Susp_ind_data' NS)
    := fun g h q x => ap (equiv_Susp_ind_data' NS x) (q x).

  Local Instance issurjinj_functor_Susp_ind_data' NS
    : IsSurjInj (functor_Susp_ind_data' NS).
  Proof.
    snapply Build_IsSurjInj.
    - intros g.
      exists (fun x => (equiv_Susp_ind_data' NS x)^-1 (g x)).
      intros x.
      apply eisretr.
    - intros g h p x.
      apply (equiv_inj (equiv_Susp_ind_data' NS x)).
      exact (p x).
  Defined. (* data: the inverse, computed with *)

  Example esssurj_functor_Susp_ind_data' NS (g : Susp_ind_data' X (P o functor_susp f) NS)
    (x : X)
    : (esssurj (functor_Susp_ind_data' NS) g).1 x = (equiv_Susp_ind_data' NS x)^-1 (g x)
    := idpath.

(** * 2. The two 0-functors *)

  (** The fibrewise composite, over the identity of the pairs of
      points. *)
  Definition functor_Susp_ind_data
    : Susp_ind_data Y P -> Susp_ind_data X (P o functor_susp f)
    := fun NSg => (NSg.1; (functor_Susp_ind_data' NSg.1
                            o functor_Susp_ind_data'' NSg.1) NSg.2).

  Example functor_Susp_ind_data_pr1 (NSg : Susp_ind_data Y P)
    : (functor_Susp_ind_data NSg).1 = NSg.1
    := idpath.

  Local Instance is0functor_functor_Susp_ind_data
    : Is0Functor functor_Susp_ind_data
    := is0functor_functor_sigma_id
         (fun NS => functor_Susp_ind_data' NS o functor_Susp_ind_data'' NS).

  (** Precomposition of sections with [functor_susp f]. *)
  Definition functor_Susp_ind_type
    : Susp_ind_type Y P -> Susp_ind_type X (P o functor_susp f)
    := fun g => g o functor_susp f.

  Example functor_Susp_ind_type_North (g : Susp_ind_type Y P)
    : functor_Susp_ind_type g North = g North
    := idpath.

  Local Instance is0functor_functor_Susp_ind_type
    : Is0Functor functor_Susp_ind_type
    := fun g h p a => p (functor_susp f a).

(** * 3. Restriction to the data is natural *)

  (** The square of the header commutes up to a transformation, whose
      component on the points is the identity. *)
  Definition Susp_ind_inv_nat
    : Susp_ind_inv X (P o functor_susp f) o functor_Susp_ind_type
      $=> functor_Susp_ind_data o Susp_ind_inv Y P.
  Proof.
    intros g; exists idpath; intros x.
    change (apD (fun x0 : Susp X => g (functor_susp f x0)) (merid x)
            = (functor_Susp_ind_data (Susp_ind_inv Y P g)).2 x).
    refine (dp_apD_compose (functor_susp f) P (merid x) g @ _).
    cbn; apply ap.
    apply (moveL_transport_V (fun p => DPath P p (g North) (g South))).
    exact (apD (apD g) (functor_susp_beta_merid f x)).
  Defined. (* data: a transformation, its component on points computed with *)

  Example Susp_ind_inv_nat_pr1 (g : Susp_ind_type Y P)
    : (Susp_ind_inv_nat g).1 = idpath
    := idpath.

End UnivPropNat.
