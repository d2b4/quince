(** Mates. Given adjunctions [F ⊣ G] between [C] and [D] and
    [F' ⊣ G'] between [C'] and [D'], and functors [CF : C → C'] and
    [DF : D → D'], a transformation [G ; CF ⇒ DF ; G'] has a left mate
    [CF ; F' ⇒ F ; DF], and a transformation [CF ; F' ⇒ F ; DF] a right
    mate [G ; CF ⇒ DF ; G']; both are the hom-set equivalences of the
    adjunctions applied at each object, and they are inverse. Mates
    respect pasting of squares. With [CF] and [DF] identities they are
    the conjugates of [AdjunctionConjugate].

    Re-proved from Coq-HoTT Categories.Adjoint.Functorial.Parts
    ([left_morphism_of], [right_morphism_of]) and
    Categories.Adjoint.Functorial.Laws ([left_composition_of],
    [right_composition_of]); Jason
    Gross. Composition is diagrammatic. Coq-HoTT writes the mates with
    whiskerings and associators and gets the right mates by duality;
    here both are the hom-set equivalence [Adjunction.adj_left] or
    [adj_right] at a component, the right mate is defined directly, and
    the laws are proved through the naturality of [adj_left] and
    [adj_right] (section 1). That the two mate maps are inverse
    ([equiv_mate]) is added.

    Contents:
    1. Naturality of the hom-set equivalence
    2. Left and right mates
    3. The mate equivalence
    4. Pasting

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Adjoint.Functorial.Parts,
    Functorial.Laws (`left_morphism_of`, `right_morphism_of`,
    `left_composition_of`, `right_composition_of`); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 319 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction.

(** * 1. Naturality of the hom-set equivalence *)

Section Naturality.

  Context {C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction F G).

  Lemma adj_left_pre {c' c : C} {d : D} (f : hom c' c) (g : hom c (G d))
    : adj_left A (cat_comp f g) = cat_comp (fmor F f) (adj_left A g).
  Proof. unfold adj_left. rewrite (fmor_comp F). exact (assoc' _ _ _). Qed.

  Lemma adj_left_post {c : C} {d d' : D} (g : hom c (G d)) (h : hom d d')
    : adj_left A (cat_comp g (fmor G h)) = cat_comp (adj_left A g) h.
  Proof.
    unfold adj_left. rewrite (fmor_comp F), assoc', assoc'. apply ap.
    exact (nt_natural (adj_counit A) h).
  Qed.

  Lemma adj_right_pre {c' c : C} {d : D} (f : hom c' c) (g : hom (F c) d)
    : adj_right A (cat_comp (fmor F f) g) = cat_comp f (adj_right A g).
  Proof.
    unfold adj_right. rewrite (fmor_comp G), assoc, assoc. apply (ap (fun w => cat_comp w _)).
    exact (nt_natural (adj_unit A) f)^.
  Qed.

  Lemma adj_right_post {c : C} {d d' : D} (g : hom (F c) d) (h : hom d d')
    : adj_right A (cat_comp g h) = cat_comp (adj_right A g) (fmor G h).
  Proof. unfold adj_right. rewrite (fmor_comp G). exact (assoc _ _ _). Qed.

End Naturality.

(** * 2. Left and right mates *)

Section Mate.

  Context {C C' D D' : PreCategory} (CF : Functor C C') (DF : Functor D D')
    {F : Functor C D} {G : Functor D C} (A : Adjunction F G)
    {F' : Functor C' D'} {G' : Functor D' C'} (A' : Adjunction F' G').

  (** At [c], the left adjunct for [A'] of [CF ηc ; T (F c)]. *)
  Definition mate_left (T : NatTrans (functor_compose G CF) (functor_compose DF G'))
    : NatTrans (functor_compose CF F') (functor_compose F DF).
  Proof.
    snapply Build_NatTrans.
    - intro c. exact (adj_left A' (cat_comp (fmor CF (adj_unit A c)) (T (F c)))).
    - intros c c' f; cbn.
      rewrite <- (adj_left_pre A'), <- (adj_left_post A'). apply ap.
      rewrite assoc, <- (fmor_comp CF), (nt_natural (adj_unit A) f); cbn.
      rewrite (fmor_comp CF), assoc', assoc'. apply ap.
      exact (nt_natural T (fmor F f)).
  Defined. (* data: its value is computed with *)

  (** At [d], the right adjunct for [A'] of [T (G d) ; DF εd]. *)
  Definition mate_right (T : NatTrans (functor_compose CF F') (functor_compose F DF))
    : NatTrans (functor_compose G CF) (functor_compose DF G').
  Proof.
    snapply Build_NatTrans.
    - intro d. exact (adj_right A' (cat_comp (T (G d)) (fmor DF (adj_counit A d)))).
    - intros d d' h; cbn.
      rewrite <- (adj_right_pre A'), <- (adj_right_post A'). apply ap.
      rewrite assoc, (nt_natural T (fmor G h)); cbn.
      rewrite assoc', assoc', <- !(fmor_comp DF). apply ap. apply ap.
      exact (nt_natural (adj_counit A) h).
  Defined. (* data: its value is computed with *)

  Example mate_left_component (T : NatTrans (functor_compose G CF) (functor_compose DF G'))
    (c : C)
    : mate_left T c
      = cat_comp (fmor F' (cat_comp (fmor CF (adj_unit A c)) (T (F c)))) (adj_counit A' (DF (F c)))
    := idpath.

(** * 3. The mate equivalence *)

  Context `{Funext}.

  Lemma mate_right_left (T : NatTrans (functor_compose G CF) (functor_compose DF G'))
    : mate_right (mate_left T) = T.
  Proof.
    apply path_nattrans. intro d; cbn.
    rewrite (adj_right_post A'), (adj_right_left A'), assoc'.
    refine (ap (cat_comp _) (nt_natural T (adj_counit A d))^ @ _); cbn.
    rewrite assoc, <- (fmor_comp CF), (adj_triangle_r A), (fmor_id CF). exact (id_left _).
  Qed.

  Lemma mate_left_right (T : NatTrans (functor_compose CF F') (functor_compose F DF))
    : mate_left (mate_right T) = T.
  Proof.
    apply path_nattrans. intro c; cbn.
    rewrite (adj_left_pre A'), (adj_left_right A'), assoc.
    refine (ap (fun w => cat_comp w _) (nt_natural T (adj_unit A c)) @ _); cbn.
    rewrite assoc', <- (fmor_comp DF), (adj_triangle_l A), (fmor_id DF). exact (id_right _).
  Qed.

  Definition equiv_mate
    : NatTrans (functor_compose G CF) (functor_compose DF G')
      <~> NatTrans (functor_compose CF F') (functor_compose F DF)
    := equiv_adjointify mate_left mate_right mate_left_right mate_right_left.

End Mate.

(** * 4. Pasting *)

Section Paste.

  Context {C C' C'' D D' D'' : PreCategory} {CF : Functor C C'} {CF' : Functor C' C''}
    {DF : Functor D D'} {DF' : Functor D' D''}.

  (** Squares [G ; CF ⇒ DF ; G'] and [G' ; CF' ⇒ DF' ; G''] paste to a
      square along [CF ; CF'] and [DF ; DF']. *)
  Definition square_paste {G : Functor D C} {G' : Functor D' C'} {G'' : Functor D'' C''}
    (T : NatTrans (functor_compose G CF) (functor_compose DF G'))
    (T' : NatTrans (functor_compose G' CF') (functor_compose DF' G''))
    : NatTrans (functor_compose G (functor_compose CF CF'))
        (functor_compose (functor_compose DF DF') G'').
  Proof.
    snapply Build_NatTrans.
    - intro d. exact (cat_comp (fmor CF' (T d)) (T' (DF d))).
    - intros d d' h; cbn.
      rewrite assoc, <- (fmor_comp CF'), (nt_natural T h); cbn.
      rewrite (fmor_comp CF'), assoc', assoc'. apply ap.
      exact (nt_natural T' (fmor DF h)).
  Defined. (* data: its value is computed with *)

  (** Squares [CF ; F' ⇒ F ; DF] and [CF' ; F'' ⇒ F' ; DF'] paste to a
      square along [CF ; CF'] and [DF ; DF']. *)
  Definition square_paste' {F : Functor C D} {F' : Functor C' D'} {F'' : Functor C'' D''}
    (U : NatTrans (functor_compose CF F') (functor_compose F DF))
    (U' : NatTrans (functor_compose CF' F'') (functor_compose F' DF'))
    : NatTrans (functor_compose (functor_compose CF CF') F'')
        (functor_compose F (functor_compose DF DF')).
  Proof.
    snapply Build_NatTrans.
    - intro c. exact (cat_comp (U' (CF c)) (fmor DF' (U c))).
    - intros c c' f; cbn.
      rewrite assoc, (nt_natural U' (fmor CF f)); cbn.
      rewrite assoc', assoc', <- !(fmor_comp DF'). apply ap. apply ap.
      exact (nt_natural U f).
  Defined. (* data: its value is computed with *)

  Example square_paste_component {G : Functor D C} {G' : Functor D' C'}
    {G'' : Functor D'' C''} (T : NatTrans (functor_compose G CF) (functor_compose DF G'))
    (T' : NatTrans (functor_compose G' CF') (functor_compose DF' G'')) (d : D)
    : square_paste T T' d = cat_comp (fmor CF' (T d)) (T' (DF d)) := idpath.

  Context {F : Functor C D} {G : Functor D C} (A : Adjunction F G)
    {F' : Functor C' D'} {G' : Functor D' C'} (A' : Adjunction F' G')
    {F'' : Functor C'' D''} {G'' : Functor D'' C''} (A'' : Adjunction F'' G'').

  Lemma mate_left_paste_component
    (T : NatTrans (functor_compose G CF) (functor_compose DF G'))
    (T' : NatTrans (functor_compose G' CF') (functor_compose DF' G'')) (c : C)
    : mate_left (functor_compose CF CF') (functor_compose DF DF') A A'' (square_paste T T') c
      = cat_comp (mate_left CF' DF' A' A'' T' (CF c)) (fmor DF' (mate_left CF DF A A' T c)).
  Proof.
    cbn. rewrite <- (adj_left_post A''). apply ap. rewrite assoc'.
    refine (_ @ ap (cat_comp _) (nt_natural T' (adj_left A' _))); cbn.
    refine (_ @ assoc' _ _ _). rewrite <- (fmor_comp CF').
    refine (_ @ ap (fun w => cat_comp (fmor CF' w) _) (adj_right_left A' _)^).
    rewrite (fmor_comp CF'). exact (assoc _ _ _).
  Qed.

  Context `{Funext}.

  Lemma mate_left_paste
    (T : NatTrans (functor_compose G CF) (functor_compose DF G'))
    (T' : NatTrans (functor_compose G' CF') (functor_compose DF' G''))
    : mate_left (functor_compose CF CF') (functor_compose DF DF') A A'' (square_paste T T')
      = square_paste' (mate_left CF DF A A' T) (mate_left CF' DF' A' A'' T').
  Proof. apply path_nattrans. exact (mate_left_paste_component T T'). Qed.

  Lemma mate_right_paste
    (U : NatTrans (functor_compose CF F') (functor_compose F DF))
    (U' : NatTrans (functor_compose CF' F'') (functor_compose F' DF'))
    : mate_right (functor_compose CF CF') (functor_compose DF DF') A A'' (square_paste' U U')
      = square_paste (mate_right CF DF A A' U) (mate_right CF' DF' A' A'' U').
  Proof.
    refine (ap _ (ap011 square_paste' (mate_left_right CF DF A A' U)
                    (mate_left_right CF' DF' A' A'' U'))^ @ _).
    rewrite <- mate_left_paste. exact (mate_right_left _ _ _ _ _).
  Qed.

End Paste.
