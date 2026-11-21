(** Sections of families over a pushout. The dependent universal
    property of the pushout: a section of a family [P] over
    [Pushout f g] is a section over [B], one over [C], and for each
    [a : A] a path from the transport of the first along [pglue a] to
    the second ([equiv_pushout_ind]). For the family of descent data
    [Pe], transport along [pglue a] is [pod_e Pe a], so sections of
    [fam_podescent Pe] are the kernel's descent sections
    [poDescentSection Pe], and the kernel's [podescent_ind] is an
    equivalence ([equiv_podescent_ind]).

    Adapted from agda-unimath (commit 75518656), modules
    synthetic-homotopy-theory.dependent-universal-property-pushouts
    ([dependent-universal-property-pushout]) and
    synthetic-homotopy-theory.sections-descent-data-pushouts
    ([section-descent-data-pushout],
    [section-descent-data-section-family-cocone-span-diagram],
    [is-equiv-section-descent-data-section-family-cocone-span-diagram]);
    Fredrik Bakke, Egbert Rijke, Vojtěch Štěpančík and the agda-unimath
    contributors. Upstream states these for any cocone with the
    universal property of the pushout; here they are stated for the
    kernel's [Pushout], whose induction principle gives them, and the
    descent sections are the kernel's [poDescentSection]. Upstream's
    [is-equiv-section-descent-data-section-family-cocone-span-diagram]
    is for any family with descent data and an equivalence to them;
    here it is for the family [fam_podescent Pe] of the descent data,
    and the equivalence runs from descent sections to sections, the
    inverse of upstream's map.

    Contents:
    1. The dependent universal property of the pushout
    2. Sections of descent data

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.dependent-universal-property-pushouts
    (`dependent-universal-property-pushout`),
    synthetic-homotopy-theory.sections-descent-data-pushouts
    (`section-descent-data-pushout`,
    `is-equiv-section-descent-data-section-family-cocone-span-diagram`);
    commit 75518656f287c203b41cb7f71df46e02b987a084; 275, 431 upstream lines;
    reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Colimits.Pushout.

(** * 1. The dependent universal property of the pushout *)

Section DependentUniversalProperty.

  Context {A B C : Type} {f : A -> B} {g : A -> C}.

  (** A section over each leg, with the dependent gluing. *)
  Definition PushoutDepCocone (P : Pushout f g -> Type)
    := {s : (forall b, P (pushl b)) * (forall c, P (pushr c))
        & forall a, transport P (pglue a) (fst s (f a)) = snd s (g a)}.

  Definition pushout_dep_cocone {P : Pushout f g -> Type} (s : forall x, P x)
    : PushoutDepCocone P
    := ((fun b => s (pushl b), fun c => s (pushr c)); fun a => apD s (pglue a)).

  Definition pushout_ind_uncurried (P : Pushout f g -> Type)
    : PushoutDepCocone P -> forall x, P x
    := fun d => Pushout_ind P (fst d.1) (snd d.1) d.2.

  Example pushout_ind_uncurried_pushl (P : Pushout f g -> Type)
    (d : PushoutDepCocone P) (b : B)
    : pushout_ind_uncurried P d (pushl b) = fst d.1 b
    := idpath.

  (** A section is pushout induction on its restrictions and its
      dependent action on [pglue]. *)
  Definition pushout_ind_eta {P : Pushout f g -> Type} (s : forall x, P x)
    : s == pushout_ind_uncurried P (pushout_dep_cocone s).
  Proof.
    snapply Pushout_ind.
    1, 2: reflexivity.
    intro a; unfold pushout_ind_uncurried, pushout_dep_cocone.
    lhs napply transport_paths_FlFr_D.
    lhs napply (whiskerL _ (Pushout_ind_beta_pglue P (fun b => s (pushl b))
                              (fun c => s (pushr c)) (fun a0 => apD s (pglue a0)) a)).
    lhs napply (whiskerR (concat_p1 _)).
    napply concat_Vp.
  Qed.

  Instance isequiv_pushout_ind_uncurried `{Funext} (P : Pushout f g -> Type)
    : IsEquiv (pushout_ind_uncurried P).
  Proof.
    snapply isequiv_adjointify.
    - exact pushout_dep_cocone.
    - intro s; symmetry; apply path_forall, pushout_ind_eta.
    - intros [[sb sc] e]; apply (path_sigma' _ idpath).
      apply path_forall; intro a.
      napply Pushout_ind_beta_pglue.
  Defined. (* computes: [equiv_pushout_ind_inverse] reduces through it *)

  Definition equiv_pushout_ind `{Funext} (P : Pushout f g -> Type)
    : PushoutDepCocone P <~> (forall x, P x)
    := Build_Equiv _ _ (pushout_ind_uncurried P) _.

  Example equiv_pushout_ind_inverse `{Funext} (P : Pushout f g -> Type)
    (s : forall x, P x)
    : (equiv_pushout_ind P)^-1 s = pushout_dep_cocone s
    := idpath.

End DependentUniversalProperty.

(** * 2. Sections of descent data *)

Section DescentSections.

  Context `{Univalence} {A B C : Type} {f : A -> B} {g : A -> C}.

  (** The kernel's descent sections as a dependent pair. *)
  Definition issig_podescent_section (Pe : poDescent f g)
    : {s : (forall b, pod_faml Pe b) * (forall c, pod_famr Pe c)
       & forall a, pod_e Pe a (fst s (f a)) = snd s (g a)}
      <~> poDescentSection Pe.
  Proof.
    snapply equiv_adjointify.
    - intros [[sl sr] e]; exact (Build_poDescentSection Pe sl sr e).
    - intros s; exact ((pods_sectl s, pods_sectr s); pods_e s).
    - intros []; reflexivity.
    - intros [[sl sr] e]; reflexivity.
  Defined. (* computes: [equiv_podescent_ind_apply] reduces through it *)

  Example issig_podescent_section_sectl (Pe : poDescent f g)
    (sl : forall b, pod_faml Pe b) (sr : forall c, pod_famr Pe c)
    (e : forall a, pod_e Pe a (sl (f a)) = sr (g a))
    : pods_sectl (issig_podescent_section Pe ((sl, sr); e)) = sl
    := idpath.

  (** Sections of the family of descent data are descent sections. *)
  Definition equiv_podescent_ind (Pe : poDescent f g)
    : poDescentSection Pe <~> (forall x, fam_podescent Pe x)
    := equiv_pushout_ind (fam_podescent Pe)
       oE equiv_functor_sigma_id
            (fun s => equiv_functor_forall_id (fun a =>
                        equiv_concat_l (transport_fam_podescent_pglue Pe a _) _))
       oE (issig_podescent_section Pe)^-1.

  Example equiv_podescent_ind_apply (Pe : poDescent f g)
    (s : poDescentSection Pe)
    : equiv_podescent_ind Pe s = podescent_ind s
    := idpath.

  Instance isequiv_podescent_ind (Pe : poDescent f g)
    : IsEquiv (@podescent_ind _ A B C f g Pe)
    := equiv_isequiv (equiv_podescent_ind Pe).

End DescentSections.
