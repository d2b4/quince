(** Descent for coequalizers. Descent data over a parallel pair
    [f g : B -> A] is the kernel's record [cDescent f g]: a family
    [cd_fam] over [A] with equivalences
    [cd_e b : cd_fam (f b) <~> cd_fam (g b)]. As for pushouts
    ([PushoutDescent], [PushoutSections]): the kernel's [fam_cdescent]
    is an equivalence ([equiv_coeq_family]) with inverse [cdescent_fam]
    ([path_cdescent_fam_fam], [path_fam_cdescent_fam]); paths of
    descent data are fibrewise equivalences commuting with the gluing
    ([equiv_path_cdescent]); the dependent universal property of the
    coequalizer ([equiv_coeq_ind]) makes the kernel's [cdescent_ind] an
    equivalence from descent sections to sections
    ([equiv_cdescent_ind]); and the total space of a family over the
    coequalizer is the coequalizer of its total space over [A]
    ([equiv_coeq_flatten]): an equivalence of types, where upstream's
    [flattening-lemma-coequalizer] says that the cofork of the maps of
    total spaces is a coequalizer; that the equivalence is that
    cofork's gap map is not stated here.

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.flattening-lemma-coequalizers
    ([flattening-lemma-coequalizer]), with the descent statements of
    its pushout modules (descent-pushouts,
    equivalences-descent-data-pushouts, sections-descent-data-pushouts)
    stated for coequalizers; Fredrik Bakke, Egbert Rijke, Vojtěch
    Štěpančík and the agda-unimath contributors. Here they are stated
    for the kernel's [Coeq], whose universal property is the kernel's
    [equiv_Coeq_rec], and over the kernel's [cDescent].

    Contents:
    1. Families over a coequalizer are descent data
    2. Paths of descent data
    3. Sections
    4. Flattening for a family over a coequalizer

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.flattening-lemma-coequalizers
    (`flattening-lemma-coequalizer`), with the descent statements of the
    pushout modules above stated for coequalizers; commit
    75518656f287c203b41cb7f71df46e02b987a084; 197 upstream lines; reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Colimits.Coeq.
From Quince.SyntheticHomotopy Require Import PushoutDescent.

Section Descent.

  Context `{Univalence} {A B : Type} {f g : B -> A}.

  (** * 1. Families over a coequalizer are descent data *)

  Definition issig_cdescent
    : {P : A -> Type & forall b, P (f b) <~> P (g b)} <~> cDescent f g.
  Proof.
    snapply equiv_adjointify.
    - intros [P e]; exact (Build_cDescent _ _ f g P e).
    - intros Pe; exact (cd_fam Pe; cd_e Pe).
    - intros []; reflexivity.
    - intros [P e]; reflexivity.
  Defined. (* computes: [issig_cdescent_fam] and [equiv_coeq_family_apply] reduce through it *)

  Example issig_cdescent_fam (P : A -> Type) (e : forall b, P (f b) <~> P (g b))
    : cd_fam (issig_cdescent (P; e)) = P
    := idpath.

  (** The universal property of the coequalizer at the universe, with
      univalence on the gluing. *)
  Definition equiv_coeq_family : cDescent f g <~> (Coeq f g -> Type)
    := equiv_Coeq_rec f g Type
       oE equiv_functor_sigma_id
            (fun P => equiv_functor_forall_id
                        (fun b => equiv_path_universe (P (f b)) (P (g b))))
       oE issig_cdescent^-1.

  Example equiv_coeq_family_apply (Pe : cDescent f g)
    : equiv_coeq_family Pe = fam_cdescent Pe
    := idpath.

  Definition path_cdescent_e (P : A -> Type)
    (e e' : forall b, P (f b) <~> P (g b)) (h : forall b, e b == e' b)
    : Build_cDescent _ _ f g P e = Build_cDescent _ _ f g P e'
    := ap (Build_cDescent _ _ f g P)
          (path_forall _ _ (fun b => path_equiv (path_forall _ _ (h b)))).

  Definition path_cdescent_fam_fam (Pe : cDescent f g)
    : cdescent_fam (fam_cdescent Pe) = Pe.
  Proof.
    destruct Pe as [P e].
    apply path_cdescent_e; intros b x.
    exact (transport_fam_cdescent_cglue (Build_cDescent _ _ f g P e) b x).
  Qed.

  Definition path_cdescent_fam_inv (P : Coeq f g -> Type)
    : cdescent_fam P = equiv_coeq_family^-1 P
    := ap cdescent_fam (eisretr equiv_coeq_family P)^
       @ path_cdescent_fam_fam _.

  Definition path_fam_cdescent_fam (P : Coeq f g -> Type)
    : fam_cdescent (cdescent_fam P) = P
    := ap equiv_coeq_family (path_cdescent_fam_inv P)
       @ eisretr equiv_coeq_family P.

  Instance isequiv_cdescent_fam : IsEquiv (cdescent_fam (f := f) (g := g))
    := isequiv_adjointify cdescent_fam fam_cdescent
         path_cdescent_fam_fam path_fam_cdescent_fam.

  (** Each descent data is the descent data of exactly one family. *)
  Definition contr_coeq_family_for_descent_data (Pe : cDescent f g)
    : Contr (hfiber cdescent_fam Pe)
    := _.

  (** * 2. Paths of descent data *)

  Definition CDescentEquiv (Pe Pe' : cDescent f g)
    := {e : forall a, cd_fam Pe a <~> cd_fam Pe' a
        & forall b, e (g b) o cd_e Pe b == cd_e Pe' b o e (f b)}.

  Example cdescent_equiv_id (Pe : cDescent f g) : CDescentEquiv Pe Pe
    := (fun a => equiv_idmap; fun b x => idpath).

  Definition equiv_transport_cdescent_e {P P' : A -> Type} (r : P = P')
    (e : forall b, P (f b) <~> P (g b)) (e' : forall b, P' (f b) <~> P' (g b))
    : (transport (fun P => forall b, P (f b) <~> P (g b)) r e = e')
      <~> (forall b, equiv_path_type_family P P' r (g b) o e b
                     == e' b o equiv_path_type_family P P' r (f b)).
  Proof.
    destruct r; cbn.
    refine (equiv_functor_forall_id (fun b => _) oE equiv_apD10 _ e e').
    exact (equiv_apD10 _ _ _ oE (equiv_path_equiv (e b) (e' b))^-1).
  Defined. (* computes: [equiv_path_cdescent_idpath] reduces through it *)

  Definition equiv_path_cdescent (Pe Pe' : cDescent f g)
    : (Pe = Pe') <~> CDescentEquiv Pe Pe'.
  Proof.
    refine (_ oE (equiv_path_sigma _ (issig_cdescent^-1 Pe) (issig_cdescent^-1 Pe'))^-1
              oE equiv_ap' issig_cdescent^-1 Pe Pe').
    exact (equiv_functor_sigma' (equiv_path_type_family _ _)
             (fun r => equiv_transport_cdescent_e r _ _)).
  Defined. (* computes: [equiv_path_cdescent_idpath] reduces through it *)

  Example equiv_path_cdescent_idpath (Pe : cDescent f g) (a : A)
    (x : cd_fam Pe a)
    : (equiv_path_cdescent Pe Pe idpath).1 a x = x
    := idpath.

End Descent.

(** * 3. Sections *)

Section Sections.

  Context {A B : Type} {f g : B -> A}.

  (** The dependent universal property of the coequalizer, from the
      kernel's [Coeq_ind_eta]. *)
  Definition coeq_ind_uncurried (P : Coeq f g -> Type)
    : {s : forall a, P (coeq a) & forall b, transport P (cglue b) (s (f b)) = s (g b)}
      -> forall x, P x
    := fun d => Coeq_ind P d.1 d.2.

  Example coeq_ind_uncurried_coeq (P : Coeq f g -> Type)
    (s : forall a, P (coeq a))
    (e : forall b, transport P (cglue b) (s (f b)) = s (g b)) (a : A)
    : coeq_ind_uncurried P (s; e) (coeq a) = s a
    := idpath.

  Instance isequiv_coeq_ind_uncurried `{Funext} (P : Coeq f g -> Type)
    : IsEquiv (coeq_ind_uncurried P).
  Proof.
    snapply isequiv_adjointify.
    - exact (fun s => (fun a => s (coeq a); fun b => apD s (cglue b))).
    - intro s; symmetry; apply Coeq_ind_eta.
    - intros [s e]; apply (path_sigma' _ idpath).
      apply path_forall; intro b.
      napply Coeq_ind_beta_cglue.
  Defined. (* computes: [equiv_coeq_ind_inverse] reduces through it *)

  Definition equiv_coeq_ind `{Funext} (P : Coeq f g -> Type)
    : {s : forall a, P (coeq a) & forall b, transport P (cglue b) (s (f b)) = s (g b)}
      <~> (forall x, P x)
    := Build_Equiv _ _ (coeq_ind_uncurried P) _.

  Example equiv_coeq_ind_inverse `{Funext} (P : Coeq f g -> Type)
    (s : forall x, P x)
    : (equiv_coeq_ind P)^-1 s = (fun a => s (coeq a); fun b => apD s (cglue b))
    := idpath.

  Context `{Univalence}.

  Definition issig_cdescent_section (Pe : cDescent f g)
    : {s : forall a, cd_fam Pe a & forall b, cd_e Pe b (s (f b)) = s (g b)}
      <~> cDescentSection Pe.
  Proof.
    snapply equiv_adjointify.
    - intros [s e]; exact (Build_cDescentSection Pe s e).
    - intros s; exact (cds_sect s; cds_e s).
    - intros []; reflexivity.
    - intros [s e]; reflexivity.
  Defined. (* computes: [equiv_cdescent_ind_apply] reduces through it *)

  Example issig_cdescent_section_sect (Pe : cDescent f g)
    (s : forall a, cd_fam Pe a) (e : forall b, cd_e Pe b (s (f b)) = s (g b))
    : cds_sect (issig_cdescent_section Pe (s; e)) = s
    := idpath.

  (** Sections of the family of descent data are descent sections. *)
  Definition equiv_cdescent_ind (Pe : cDescent f g)
    : cDescentSection Pe <~> (forall x, fam_cdescent Pe x)
    := equiv_coeq_ind (fam_cdescent Pe)
       oE equiv_functor_sigma_id
            (fun s => equiv_functor_forall_id (fun b =>
                        equiv_concat_l (transport_fam_cdescent_cglue Pe b _) _))
       oE (issig_cdescent_section Pe)^-1.

  Example equiv_cdescent_ind_apply (Pe : cDescent f g) (s : cDescentSection Pe)
    : equiv_cdescent_ind Pe s = cdescent_ind s
    := idpath.

End Sections.

(** * 4. Flattening for a family over a coequalizer *)

(** The total space of a family [P] over the coequalizer is the
    coequalizer of its total space over [A], by the pair sending
    [(b; x)] to [(f b; x)] and to [(g b; transport P (cglue b) x)].
    From the kernel's [equiv_cd_flatten] at the descent data of [P]. *)
Definition equiv_coeq_flatten `{Univalence} {A B : Type} {f g : B -> A}
  (P : Coeq f g -> Type)
  : sig P
    <~> Coeq (functor_sigma (Q := fun a => P (coeq a)) f (fun b => idmap))
             (functor_sigma (Q := fun a => P (coeq a)) g
                (fun b => transport P (cglue b)))
  := equiv_cd_flatten (cdescent_fam P)
     oE equiv_transport sig (path_fam_cdescent_fam P)^.

Example equiv_cd_flatten_coeq `{Univalence} {A B : Type} {f g : B -> A}
  (Pe : cDescent f g) (a : A) (x : cd_fam Pe a)
  : equiv_cd_flatten Pe (coeq a; x) = coeq (a; x)
  := idpath.
