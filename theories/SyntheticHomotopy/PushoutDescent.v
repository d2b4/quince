(** Descent for pushouts. Descent data over a span [f : A -> B],
    [g : A -> C] is the kernel's record [poDescent f g]: families
    [pod_faml] over [B] and [pod_famr] over [C] with equivalences
    [pod_e a : pod_faml (f a) <~> pod_famr (g a)]. The kernel builds the
    family [fam_podescent Pe] over [Pushout f g] and the descent data
    [podescent_fam P] of a family, and proves flattening for the
    former; it does not prove that the two are inverse. Here, by the
    universal property of the pushout at the universe and univalence,
    [fam_podescent] is an equivalence ([equiv_pushout_family]) with
    inverse [podescent_fam] ([path_podescent_fam_fam],
    [path_fam_podescent_fam]), so each descent data is the descent data
    of exactly one family ([contr_pushout_family_for_descent_data]).
    Paths of descent data are fibrewise equivalences commuting with the
    gluing equivalences ([equiv_path_podescent]). Flattening, stated
    for a family [P] over the pushout, says the total space of [P] is
    the pushout of the total spaces of [P] over [B] and [C]
    ([equiv_pushout_flatten]): an equivalence of types, where upstream's
    [flattening-lemma-pushout] says that the cocone of the maps of total
    spaces has the universal property of the pushout; that the
    equivalence is that cocone's gap map is not stated here.

    Adapted from agda-unimath (commit 75518656), modules
    synthetic-homotopy-theory.descent-pushouts
    ([equiv-family-cocone-descent-data-pushout],
    [is-equiv-descent-data-family-cocone-span-diagram],
    [family-with-descent-data-pushout-descent-data-pushout]),
    synthetic-homotopy-theory.equivalences-descent-data-pushouts
    ([equiv-descent-data-pushout], [equiv-eq-descent-data-pushout],
    [extensionality-descent-data-pushout]) and
    synthetic-homotopy-theory.flattening-lemma-pushouts
    ([flattening-lemma-pushout]); Fredrik Bakke, Egbert Rijke,
    Vojtěch Štěpančík and the agda-unimath contributors. Upstream
    states descent for any cocone with the universal property of the
    pushout; here it is stated for the kernel's [Pushout], whose
    universal property is the kernel's [equiv_Pushout_rec], and its
    descent data is the kernel's [poDescent], not a new record.

    Contents:
    1. Descent data as a dependent pair
    2. Families over a pushout are descent data
    3. Paths of descent data
    4. Flattening for a family over a pushout

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.descent-pushouts
    (`equiv-family-cocone-descent-data-pushout`,
    `is-equiv-descent-data-family-cocone-span-diagram`,
    `family-with-descent-data-pushout-descent-data-pushout`),
    synthetic-homotopy-theory.equivalences-descent-data-pushouts
    (`equiv-descent-data-pushout`, `equiv-eq-descent-data-pushout`,
    `extensionality-descent-data-pushout`),
    synthetic-homotopy-theory.flattening-lemma-pushouts
    (`flattening-lemma-pushout`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 307, 364, 798 upstream lines;
    reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Colimits.Pushout.

(** * 1. Descent data as a dependent pair *)

(** Paths of type families are fibrewise equivalences. *)
Definition equiv_path_type_family `{Univalence} {X : Type} (P Q : X -> Type)
  : (P = Q) <~> (forall x, P x <~> Q x)
  := equiv_functor_forall_id (fun x => equiv_equiv_path (P x) (Q x))
     oE equiv_apD10 _ P Q.

Example equiv_path_type_family_idpath `{Univalence} {X : Type} (P : X -> Type)
  (x : X) (y : P x)
  : equiv_path_type_family P P idpath x y = y
  := idpath.

Section Descent.

  Context `{Univalence} {A B C : Type} {f : A -> B} {g : A -> C}.

  (** The two families paired, then the gluing equivalences. *)
  Definition issig_podescent
    : {PLR : (B -> Type) * (C -> Type) & forall a, fst PLR (f a) <~> snd PLR (g a)}
      <~> poDescent f g.
  Proof.
    snapply equiv_adjointify.
    - intros [[PL PR] e]; exact (Build_poDescent _ _ _ f g PL PR e).
    - intros Pe; exact ((pod_faml Pe, pod_famr Pe); pod_e Pe).
    - intros []; reflexivity.
    - intros [[PL PR] e]; reflexivity.
  Defined. (* computes: [issig_podescent_faml] and [equiv_pushout_family_apply] reduce through it *)

  Example issig_podescent_faml (PL : B -> Type) (PR : C -> Type)
    (e : forall a, PL (f a) <~> PR (g a))
    : pod_faml (issig_podescent ((PL, PR); e)) = PL
    := idpath.

  (** * 2. Families over a pushout are descent data *)

  (** The universal property of the pushout at the universe, with
      univalence on the gluing. *)
  Definition equiv_pushout_family : poDescent f g <~> (Pushout f g -> Type)
    := equiv_Pushout_rec f g Type
       oE equiv_functor_sigma_id
            (fun PLR => equiv_functor_forall_id
                          (fun a => equiv_path_universe (fst PLR (f a)) (snd PLR (g a))))
       oE issig_podescent^-1.

  Example equiv_pushout_family_apply (Pe : poDescent f g)
    : equiv_pushout_family Pe = fam_podescent Pe
    := idpath.

  Example fam_podescent_pushl (Pe : poDescent f g) (b : B)
    : fam_podescent Pe (pushl b) = pod_faml Pe b
    := idpath.

  (** Descent data with the same families are equal when their gluing
      equivalences agree pointwise. *)
  Definition path_podescent_e (PL : B -> Type) (PR : C -> Type)
    (e e' : forall a, PL (f a) <~> PR (g a)) (h : forall a, e a == e' a)
    : Build_poDescent _ _ _ f g PL PR e = Build_poDescent _ _ _ f g PL PR e'
    := ap (Build_poDescent _ _ _ f g PL PR)
          (path_forall _ _ (fun a => path_equiv (path_forall _ _ (h a)))).

  Definition path_podescent_fam_fam (Pe : poDescent f g)
    : podescent_fam (fam_podescent Pe) = Pe.
  Proof.
    destruct Pe as [PL PR e].
    apply path_podescent_e; intros a x.
    exact (transport_fam_podescent_pglue (Build_poDescent _ _ _ f g PL PR e) a x).
  Qed.

  (** [podescent_fam] agrees with the inverse of [equiv_pushout_family]. *)
  Definition path_podescent_fam_inv (P : Pushout f g -> Type)
    : podescent_fam P = equiv_pushout_family^-1 P
    := ap podescent_fam (eisretr equiv_pushout_family P)^
       @ path_podescent_fam_fam _.

  Definition path_fam_podescent_fam (P : Pushout f g -> Type)
    : fam_podescent (podescent_fam P) = P
    := ap equiv_pushout_family (path_podescent_fam_inv P)
       @ eisretr equiv_pushout_family P.

  Instance isequiv_podescent_fam : IsEquiv (podescent_fam (f := f) (g := g))
    := isequiv_adjointify podescent_fam fam_podescent
         path_podescent_fam_fam path_fam_podescent_fam.

  Definition equiv_podescent_fam : (Pushout f g -> Type) <~> poDescent f g
    := Build_Equiv _ _ podescent_fam _.

  Example equiv_podescent_fam_faml (P : Pushout f g -> Type) (b : B)
    : pod_faml (equiv_podescent_fam P) b = P (pushl b)
    := idpath.

  (** Each descent data is the descent data of exactly one family. *)
  Definition contr_pushout_family_for_descent_data (Pe : poDescent f g)
    : Contr (hfiber podescent_fam Pe)
    := _.

  (** * 3. Paths of descent data *)

  (** Fibrewise equivalences of the two families that commute with the
      gluing equivalences. *)
  Definition PoDescentEquiv (Pe Pe' : poDescent f g)
    := {e : (forall b, pod_faml Pe b <~> pod_faml Pe' b)
            * (forall c, pod_famr Pe c <~> pod_famr Pe' c)
        & forall a, snd e (g a) o pod_e Pe a == pod_e Pe' a o fst e (f a)}.

  Example podescent_equiv_id (Pe : poDescent f g) : PoDescentEquiv Pe Pe
    := ((fun b => equiv_idmap, fun c => equiv_idmap); fun a x => idpath).

  (** Paths of the pair of families are pairs of fibrewise equivalences. *)
  Definition equiv_path_podescent_families (LR LR' : (B -> Type) * (C -> Type))
    : (LR = LR')
      <~> (forall b, fst LR b <~> fst LR' b) * (forall c, snd LR c <~> snd LR' c)
    := equiv_functor_prod' (equiv_path_type_family _ _) (equiv_path_type_family _ _)
       oE (equiv_path_prod LR LR')^-1.

  Definition equiv_transport_podescent_e {LR LR' : (B -> Type) * (C -> Type)}
    (r : LR = LR') (e : forall a, fst LR (f a) <~> snd LR (g a))
    (e' : forall a, fst LR' (f a) <~> snd LR' (g a))
    : (transport (fun LR => forall a, fst LR (f a) <~> snd LR (g a)) r e = e')
      <~> (forall a, snd (equiv_path_podescent_families LR LR' r) (g a) o e a
                     == e' a o fst (equiv_path_podescent_families LR LR' r) (f a)).
  Proof.
    destruct r; cbn.
    refine (equiv_functor_forall_id (fun a => _) oE equiv_apD10 _ e e').
    exact (equiv_apD10 _ _ _ oE (equiv_path_equiv (e a) (e' a))^-1).
  Defined. (* computes: [equiv_path_podescent_idpath] reduces through it *)

  Definition equiv_path_podescent (Pe Pe' : poDescent f g)
    : (Pe = Pe') <~> PoDescentEquiv Pe Pe'.
  Proof.
    refine (_ oE (equiv_path_sigma _ (issig_podescent^-1 Pe) (issig_podescent^-1 Pe'))^-1
              oE equiv_ap' issig_podescent^-1 Pe Pe').
    exact (equiv_functor_sigma'
             (equiv_path_podescent_families (issig_podescent^-1 Pe).1
                (issig_podescent^-1 Pe').1)
             (fun r => equiv_transport_podescent_e r _ _)).
  Defined. (* computes: [equiv_path_podescent_idpath] reduces through it *)

  Example equiv_path_podescent_idpath (Pe : poDescent f g) (b : B)
    (x : pod_faml Pe b)
    : fst (equiv_path_podescent Pe Pe idpath).1 b x = x
    := idpath.

  (** * 4. Flattening for a family over a pushout *)

  (** The total space of a family [P] over the pushout is the pushout of
      its total spaces over [B] and [C], glued along transport in [P]
      over [pglue]. From the kernel's [equiv_pod_flatten] at the descent
      data of [P]. *)
  Definition equiv_pushout_flatten (P : Pushout f g -> Type)
    : sig P
      <~> Pushout (functor_sigma (Q := fun b => P (pushl b)) f (fun a => idmap))
                  (functor_sigma (Q := fun c => P (pushr c)) g
                     (fun a => transport P (pglue a)))
    := equiv_pod_flatten (podescent_fam P)
       oE equiv_transport sig (path_fam_podescent_fam P)^.

  Example equiv_pushout_flatten_fam (Pe : poDescent f g) (b : B)
    (x : pod_faml Pe b)
    : equiv_pod_flatten Pe (pushl b; x) = pushl (b; x)
    := idpath.

End Descent.
