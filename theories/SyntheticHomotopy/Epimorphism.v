(** Epimorphisms of types. A map [f : A -> B] is an epimorphism when
    precomposition with it, [(B -> X) -> (A -> X)], is an embedding for
    every type [X] ([IsEpimorphism]); SyntheticHomotopy/SetEpi's [isepi]
    asks this only of sets. A map is an epimorphism exactly when its
    codiagonal [Pushout f f -> B] is an equivalence
    ([isepimorphism_iff_isequiv_codiagonal]): both say that the map
    [h ↦ (h, h, refl)] from [B -> X] to the cocones under [f, f] is an
    equivalence, the first fibre by fibre ([isequiv_codiag_cocone_iff]),
    the second through the universal property of the pushout
    ([isequiv_codiagonal_iff_codiag_cocone]). Epimorphisms compose and
    cancel on the right.

    Adapted from agda-unimath (commit 75518656), module
    foundation.epimorphisms ([is-epimorphism],
    [is-equiv-codiagonal-map-is-epimorphism],
    [is-epimorphism-is-equiv-codiagonal-map], [is-epimorphism-comp],
    [is-epimorphism-left-factor]); Fredrik Bakke, Tom de Jong, Egbert
    Rijke and the agda-unimath contributors. Upstream passes through
    the universal property of the pushout as a predicate on cocones;
    here the kernel's [equiv_Pushout_rec] and [isequiv_isequiv_precompose]
    give it.

    Contents:
    1. Epimorphisms
    2. The cocone of a map into the codiagonal pushout
    3. Epimorphisms and the codiagonal
    4. Composition and cancellation

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module foundation.epimorphisms
    (`is-epimorphism`, `is-equiv-codiagonal-map-is-epimorphism`,
    `is-epimorphism-is-equiv-codiagonal-map`, `is-epimorphism-comp`,
    `is-epimorphism-left-factor`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 206 upstream lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types HFiber Colimits.Pushout.
From Quince.SyntheticHomotopy Require Import Codiagonal.

(** * 1. Epimorphisms *)

Definition IsEpimorphism {A B : Type} (f : A -> B) : Type
  := forall X : Type, IsEmbedding (fun g : B -> X => g o f).

Definition ishprop_isepimorphism `{Funext} {A B : Type} (f : A -> B)
  : IsHProp (IsEpimorphism f)
  := _.

(** An equivalence is an epimorphism. *)
Definition isepimorphism_isequiv `{Funext} {A B : Type} (f : A -> B) `{IsEquiv _ _ f}
  : IsEpimorphism f
  := fun X y => _.

Definition isepimorphism_idmap `{Funext} (A : Type) : IsEpimorphism (idmap : A -> A)
  := isepimorphism_isequiv idmap.

(** Precomposition with the identity computes as the identity. *)
Example isepimorphism_idmap_apply `{Funext} (A X : Type) (h : A -> X) (a : A)
  : (fun g : A -> X => g o idmap) h a = h a
  := idpath.

Section Codiagonal.
  Context `{Funext} {A B : Type} (f : A -> B).

  (** * 2. The cocone of a map into the codiagonal pushout *)

  (** A map [h : B -> X] gives the cocone [(h, h, refl)] under [f, f]. *)
  Definition codiag_cocone (X : Type) (h : B -> X)
    : {h' : B -> X & {k : B -> X & h' o f == k o f}}
    := (h; (h; fun _ => idpath)).

  Example codiag_cocone_pr1 (X : Type) (h : B -> X) : (codiag_cocone X h).1 = h
    := idpath.

  (** Its first projection is a retraction of it, so it is an
      equivalence exactly when the other components form contractible
      types, which are the fibres of precomposition with [f] over the
      values [h o f]. *)
  Definition isequiv_codiag_cocone_iff (X : Type)
    : IsEquiv (codiag_cocone X) <-> IsEmbedding (fun g : B -> X => g o f).
  Proof.
    split.
    - intros e y.
      apply hprop_inhabited_contr; intros [h p]; destruct p.
      assert (ep : IsEquiv
               (pr1 : {h' : B -> X & {k : B -> X & h' o f == k o f}} -> B -> X)).
      { refine (isequiv_homotopic ((codiag_cocone X)^-1) _).
        intro w. exact (ap pr1 (eisretr (codiag_cocone X) w)). }
      refine (contr_equiv' {k : B -> X & h o f == k o f} _).
      + refine (equiv_functor_sigma_id (fun k => _)).
        exact (equiv_path_inverse _ _ oE equiv_path_arrow _ _).
      + exact (contr_equiv' _ (hfiber_fibration h
                 (fun h' : B -> X => {k : B -> X & h' o f == k o f}))^-1).
    - intro emb.
      snapply (cancelL_isequiv pr1).
      + snapply isequiv_pr1_contr. intro h.
        refine (contr_equiv' (hfiber (fun g : B -> X => g o f) (h o f)) _).
        * refine (equiv_functor_sigma_id (fun k => _)).
          exact ((equiv_path_arrow _ _)^-1 oE equiv_path_inverse _ _).
        * exact (contr_inhabited_hprop _ (h; idpath)).
      + exact (isequiv_idmap _).
  Qed.

  (** The cocones under [f, f] are the maps out of [Pushout f f]. *)
  Definition codiag_cocone_rec (X : Type)
    : {h : B -> X & {k : B -> X & h o f == k o f}} <~> (Pushout f f -> X).
  Proof.
    refine (equiv_Pushout_rec f f X oE _).
    make_equiv.
  Defined. (* data: the equivalence *)

  Example codiag_cocone_rec_pushl (X : Type) (h : B -> X) (b : B)
    : codiag_cocone_rec X (codiag_cocone X h) (pushl b) = h b
    := idpath.

  Definition codiag_cocone_rec_precompose (X : Type) (h : B -> X)
    : codiag_cocone_rec X (codiag_cocone X h) = h o codiagonal_map f.
  Proof.
    apply path_arrow.
    snapply Pushout_ind; [reflexivity | reflexivity | ].
    intro a; cbn.
    refine (transport_paths_FlFr _ _ @ _).
    rewrite concat_p1, (ap_compose (codiagonal_map f) h), codiagonal_beta_pglue.
    unfold codiag_cocone_rec, codiag_cocone; cbn.
    rewrite Pushout_rec_beta_pglue.
    reflexivity.
  Qed.

  (** * 3. Epimorphisms and the codiagonal *)

  Definition isequiv_codiagonal_iff_codiag_cocone
    : IsEquiv (codiagonal_map f) <-> (forall X : Type, IsEquiv (codiag_cocone X)).
  Proof.
    split.
    - intros e X.
      refine (isequiv_homotopic
                ((codiag_cocone_rec X)^-1 o (fun h : B -> X => h o codiagonal_map f)) _).
      intro h. apply moveR_equiv_V. exact (codiag_cocone_rec_precompose X h)^.
    - intro c.
      snapply isequiv_isequiv_precompose;
        exact (isequiv_homotopic (codiag_cocone_rec _ o codiag_cocone _)
                 (codiag_cocone_rec_precompose _)).
  Qed.

  Theorem isepimorphism_iff_isequiv_codiagonal
    : IsEpimorphism f <-> IsEquiv (codiagonal_map f).
  Proof.
    split.
    - intro e. apply (snd isequiv_codiagonal_iff_codiag_cocone).
      intro X. exact (snd (isequiv_codiag_cocone_iff X) (e X)).
    - intros e X.
      exact (fst (isequiv_codiag_cocone_iff X) (fst isequiv_codiagonal_iff_codiag_cocone e X)).
  Qed.

End Codiagonal.

(** * 4. Composition and cancellation *)

Definition isepimorphism_compose {A B C : Type} (g : B -> C) (f : A -> B)
  : IsEpimorphism g -> IsEpimorphism f -> IsEpimorphism (g o f).
Proof.
  intros eg ef X.
  pose proof (eg X) as egX; pose proof (ef X) as efX.
  exact (istruncmap_compose (-1) (fun h : C -> X => h o g) (fun h : B -> X => h o f)).
Qed.

(** If [g o f] and [f] are epimorphisms, so is [g]. *)
Definition isepimorphism_cancelR {A B C : Type} (g : B -> C) (f : A -> B)
  : IsEpimorphism (g o f) -> IsEpimorphism f -> IsEpimorphism g.
Proof.
  intros ec ef X.
  apply isembedding_isequiv_ap; intros h k.
  pose proof (ef X) as efX; pose proof (ec X) as ecX.
  pose proof (isequiv_ap_isembedding (fun h' : B -> X => h' o f) (h o g) (k o g)) as e1.
  pose proof (isequiv_ap_isembedding (fun h' : C -> X => h' o (g o f)) h k) as e2.
  snapply (cancelL_isequiv (ap (fun h' : B -> X => h' o f))).
  - exact e1.
  - exact (isequiv_homotopic _ (ap_compose (fun h' : C -> X => h' o g)
                                  (fun h' : B -> X => h' o f))).
Qed.
