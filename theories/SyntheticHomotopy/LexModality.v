(** Lex modalities, those [O] with [O <<< O] (the notation [Lex O]), and
    their properties from Theorem 3.1 of Rijke, Shulman and Spitters
    (RSS), "Modalities in homotopy type theory", arXiv:1706.07526v6
    (published in Logical Methods in Computer Science 16:1), read in
    that version, Theorem 3.1, pp. 44-45: connected path types,
    connected maps between connected types, fibers and pullbacks
    preserved, identity types of reflections, left cancellation of
    connected maps; and the preservation of [n]-types, the first step
    of the proof of Corollary 3.9 (p. 47), which states it for
    [n]-truncated maps. Items (ii) and (v) of Theorem 3.1 are not
    proved, and the items are derived from lexness, not shown
    equivalent to it (SyntheticHomotopy/LexCharacterize has converses);
    nor is Corollary 3.9 for maps.

    Re-proved from Coq-HoTT Modalities.Lex (lines 1-206), with
    upstream's definitions and proofs, over the kernel's [Descent].

    Contents:
    1. Properties of lex modalities

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Modalities.Lex (lines 1–206); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 177 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import HFiber Limits.Pullback.
From HoTT Require Import Modalities.Modality Modalities.Accessible
  Modalities.Localization Modalities.Descent.
From Quince.SyntheticHomotopy Require Import SeparatedTypes.

Local Open Scope path_scope.
Local Open Scope subuniverse_scope.

(** A lex modality is one that preserves finite limits, or equivalently
    pullbacks.  Many equivalent characterizations of this can be found in
    Theorem 3.1 of RSS.

    We choose as our definition that a lex modality to be a reflective
    subuniverse such that [O <<< O], which is close to (but not quite
    the same as) RSS Theorem 3.1 (xiii).

    Note that since this includes [O << O] as a precondition, such an
    [O] must indeed be a modality (and since modalities coerce to
    reflective subuniverses, in the following notation [O] could be
    either an element of [ReflectiveSubuniverse] or of [Modality]). *)
Notation Lex O := (O <<< O).

(** * 1. Properties of lex modalities *)

(** We now show that lex modalities have the other properties from RSS
    Theorem 3.1 (which are equivalent to lex-ness), except (ii) and (v).
    All of them are simple
    specializations of properties from [Descent.v] to the case [O' = O]
    (although in the general case they are not known to be equivalent). *)
Section LexModality.
  Context (O : Modality) `{Lex O}.

  (** RSS Theorem 3.1 (i) *)
  Definition isconnected_paths
             {A : Type} `{IsConnected O A} (x y : A)
    : IsConnected O (x = y)
    := OO_isconnected_paths O O x y.

  (** RSS Theorem 3.1 (iii) *)
  Definition conn_map_lex
             {Y X : Type} `{IsConnected O Y, IsConnected O X} (f : Y -> X)
    : IsConnMap O f
    := OO_conn_map_isconnected O O f.

  (** RSS Theorem 3.1 (iv) *)
  Definition isequiv_mapino_isconnected
         {Y X : Type} `{IsConnected O Y, IsConnected O X}
         (f : Y -> X) `{MapIn O _ _ f}
    : IsEquiv f
    := OO_isequiv_mapino_isconnected O O f.

  (** RSS Theorem 3.1 (vi) *)
  Definition conn_map_functor_hfiber {A B C D : Type}
             {f : A -> B} {g : C -> D} {h : A -> C} {k : B -> D}
             `{IsConnMap O _ _ h, IsConnMap O _ _ k}
             (p : k o f == g o h) (b : B)
    : IsConnMap O (functor_hfiber p b)
    := OO_conn_map_functor_hfiber O O p b.

  (** RSS Theorem 3.1 (vii) *)
  Definition ispullback_connmap_mapino_commsq
             {A B C D : Type} {f : A -> B} {g : C -> D} {h : A -> C} {k : B -> D}
             (p : k o f == g o h)
             `{O_inverts O h, O_inverts O k, MapIn O _ _ f, MapIn O _ _ g}
    : IsPullback p
    := OO_ispullback_connmap_mapino O O p.

  (** RSS Theorem 3.1 (viii) *)
  #[export] Instance
    conn_map_functor_hfiber_to_O
         {Y X : Type} (f : Y -> X) (x : X)
    : IsConnMap O (functor_hfiber (fun y => (to_O_natural O f y)^) x)
    := OO_conn_map_functor_hfiber_to_O O O f x.

  #[export] Instance isequiv_O_functor_hfiber
         {A B} (f : A -> B) (b : B)
    : IsEquiv (O_functor_hfiber O f b).
  Proof.
    apply (isequiv_O_rec_O_inverts O).
    apply O_inverts_conn_map.
    refine (conn_map_homotopic
              O (functor_hfiber (fun x => (to_O_natural O f x)^) b)
              _ _ _).
    intros [a p].
    unfold functor_hfiber, functor_sigma. apply ap.
    apply whiskerR, inv_V.
  Qed.

  Definition equiv_O_functor_hfiber
             {A B} (f : A -> B) (b : B)
    : O (hfiber f b) <~> hfiber (O_functor O f) (to O B b)
    := Build_Equiv _ _ (O_functor_hfiber O f b) _.

  (** RSS Theorem 3.1 (ix) *)
  #[export] Instance isequiv_path_O
         {X : Type@{i}} (x y : X)
    : IsEquiv (path_OO O O x y)
    := isequiv_path_OO O O x y.

  Definition equiv_path_O {X : Type@{i}} (x y : X)
    : O (x = y) <~> (to O X x = to O X y)
    := equiv_path_OO O O x y.

  Definition equiv_path_O_to_O {X : Type} (x y : X)
    : (equiv_path_O x y) o (to O (x = y)) == @ap _ _ (to O X) x y.
  Proof.
    intros p; unfold equiv_path_O, equiv_path_OO, path_OO; cbn.
    apply O_rec_beta.
  Defined. (* data: the homotopy *)

  (** RSS Theorem 3.1 (x).  This justifies the term "left exact". *)
  #[export] Instance O_inverts_functor_pullback_to_O
         {A B C : Type} (f : B -> A) (g : C -> A)
    : O_inverts O (functor_pullback f g (O_functor O f) (O_functor O g)
                                    (to O A) (to O B) (to O C)
                                    (to_O_natural O f) (to_O_natural O g))
    := OO_inverts_functor_pullback_to_O O O f g.

  Definition equiv_O_pullback {A B C : Type} (f : B -> A) (g : C -> A)
    : O (Pullback f g) <~> Pullback (O_functor O f) (O_functor O g)
    := equiv_O_rec_O_inverts
         O (functor_pullback f g (O_functor O f) (O_functor O g)
                             (to O A) (to O B) (to O C)
                             (to_O_natural O f) (to_O_natural O g)).

  Definition O_functor_pullback
             {A B C : Type} (f : B -> A) (g : C -> A)
    : IsPullback (O_functor_square O _ _ _ _ (pullback_commsq f g)).
  Proof.
    unfold IsPullback.
    napply (isequiv_homotopic
               (O_rec (functor_pullback _ _ _ _ _ _ _
                                        (to_O_natural O f) (to_O_natural O g)))).
    1: apply isequiv_O_rec_O_inverts; exact _.
    apply O_indpaths.
    etransitivity.
    1: intro x; apply O_rec_beta.
    symmetry.
    snapply pullback_homotopic; intros [b [c e]]; cbn.
    all: change (to (modality_subuniv O)) with (to O).
    - napply (to_O_natural O).
    - napply (to_O_natural O).
    - Open Scope long_path_scope.
      lhs napply concat_p_pp.
      lhs napply (concat_p_pp _ _ _ @@ 1).
      rewrite to_O_natural_compose.
      unfold O_functor_square.
      rewrite O_functor_homotopy_beta.
      rewrite 6 concat_pp_p.
      do 3 apply whiskerL.
      rhs_V napply concat_pp_p.
      apply moveL_pM.
      lhs_V napply inv_pp.
      rhs_V napply inv_Vp.
      apply (ap inverse).
      napply to_O_natural_compose.
      Close Scope long_path_scope.
  Qed.

  Definition diagonal_O_functor {A B : Type} (f : A -> B)
    : diagonal (O_functor O f) == equiv_O_pullback f f o O_functor O (diagonal f).
  Proof.
    apply O_indpaths; intros x.
    refine (_ @ (ap _ (to_O_natural _ _ _))^).
    cbn.
    refine (_ @ (O_rec_beta _ _)^).
    unfold diagonal, functor_pullback, functor_sigma; cbn.
    apply ap, ap.
    apply moveL_pV; exact (concat_1p_p1 _).
  Defined. (* data: the homotopy *)

  (** RSS Theorem 3.1 (xi), its part that needs lexness: left
      cancellation. Composition and right cancellation of connected
      maps hold for every modality. *)
  Definition cancelL_conn_map
             {Y X Z : Type} (f : Y -> X) (g : X -> Z)
             `{IsConnMap O _ _ (g o f)} `{IsConnMap O _ _ g}
    : IsConnMap O f
    := OO_cancelL_conn_map O O f g.

  (** RSS Theorem 3.1 (xii) *)
  #[export] Instance conn_map_O_inverts
         {A B : Type} (f : A -> B) `{O_inverts O f}
    : IsConnMap O f
    := conn_map_OO_inverts O O f.

  (** RSS Theorem 3.1 (xiii) *)
  Definition modal_over_connected_isconst_lex
             (A : Type) `{IsConnected O A}
             (P : A -> Type) `{forall x, In O (P x)}
    : {Q : Type & In O Q * forall x, Q <~> P x}.
  Proof.
    pose proof (O_inverts_isconnected O (fun _:A => tt)).
    exists (OO_descend_O_inverts O O (fun _:A => tt) P tt); split.
    - apply OO_descend_O_inverts_inO.
    - intros; napply OO_descend_O_inverts_beta.
  Defined. (* data: the modal type and its equivalences *)

  (** RSS Theorem 3.11 (iii): in the accessible case, the universe is modal. *)
  #[export] Instance inO_typeO_lex `{Univalence} `{IsAccRSU O}
    : In (lift_accrsu O) (Type_ O)
    := _.

  (** Part of RSS Corollary 3.9: lex modalities preserve [n]-types for all
      [n], the first step of its proof; the corollary's [n]-truncated
      maps are not done here.  This is definitely not equivalent to lex-ness, since it is true
      for the truncation modalities that are not lex.  But it is also not
      true of all modalities; e.g. the shape modality in a cohesive topos
      can take 0-types to [oo]-types.  With a little more work, this can
      probably be proven without [Funext]. *)
  #[export] Instance istrunc_O_lex `{Funext}
         {n : trunc_index} {A : Type} `{IsTrunc n A}
    : IsTrunc n (O A).
  Proof.
    generalize dependent A; simple_induction n n IHn; intros A ?.
    - exact _.               (** Already proven for all modalities. *)
    - apply istrunc_S.
      refine (O_ind (fun x => forall y, IsTrunc n (x = y)) _); intros x.
      refine (O_ind (fun y => IsTrunc n (to O A x = y)) _); intros y.
      exact (istrunc_equiv_istrunc _ (equiv_path_O x y)).
  Qed.

End LexModality.

(** Path types of connected types are connected through the descent
    lemma [OO_isconnected_paths]. *)
Example isconnected_paths_unfold (O : Modality) `{Lex O} {A : Type}
  `{IsConnected O A} (x y : A)
  : isconnected_paths O x y = OO_isconnected_paths O O x y
  := idpath.
