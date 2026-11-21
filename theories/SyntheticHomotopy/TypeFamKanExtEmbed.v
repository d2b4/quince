(** Kan extension of type families along an embedding is an
    embedding. For an embedding [j : X -> Y] and univalence, the
    counit of [P <| j] is an equivalence at every point, and families
    over [X] are equivalent to the families [R] over [Y] whose counit
    [(R o j) <| j >=> R] is an equivalence, by [P |-> P <| j]; so
    [P |-> P <| j] is an embedding ([isembed_leftkanfam_ext]). Dually
    for the right Kan extension and its unit
    ([isembed_rightkanfam_ext]).

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.InjectiveTypes.TypeFamKanExt, lines 241–326; the Coq-HoTT
    contributors, formalizing section 4 of M. Escardó, "Injective types
    in univalent mathematics". The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md), so it is re-proved here.

    Contents:
    1. The left Kan extension
    2. The right Kan extension

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.InjectiveTypes.TypeFamKanExt
    (lines 241–326: sections EmbedProofLeft, EmbedProofRight,
    isembed_leftkanfam_ext, isembed_rightkanfam_ext); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 281 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Truncations.Core
  Modalities.Modality.
From Quince.SyntheticHomotopy Require Import TypeFamKanExt.

(** * 1. The left Kan extension *)

(** This section is all set up for the proof that the left Kan extension of an embedding is an embedding of type families. *)
Section EmbedProofLeft.
  Context `{Univalence} {X Y : Type} (j : X -> Y) (isem : IsEmbedding j).

  (** The counit transformation of a type family of the form [P <| j] has each of its components an equivalence.  In other words, the type family [P <| j] is the left Kan extension of its restriction along [j]. *)
  Definition isequiv_counit_leftkanfam_leftkanfam (P : X -> Type) {y : Y}
    : IsEquiv (counit_leftkanfam (P <| j) j y).
  Proof.
    snapply isequiv_adjointify.
    - exact (fun '(((x; p); C) : (P <| j) y) => ((x; p); ((x; idpath); C))).
    - by intros [[x []] C].
    - intros [[x []] [[x' p'] C]]; cbn; cbn in C, p'.
      revert p'; apply (equiv_ind (ap j)).
      by intros [].
  Defined. (* data: the inverse, computed with *)

  (** We now use the above fact to show that type families over [X] are equivalent to type families over [Y] such that the counit map is a natural isomorphism. *)
  Definition leftkanfam_counit_equiv (P : X -> Type)
    : { R : Y -> Type & forall y, IsEquiv (counit_leftkanfam R j y) }.
  Proof.
    exists (P <| j).
    rapply isequiv_counit_leftkanfam_leftkanfam.
  Defined. (* data: a dependent pair, computed with *)

  #[export] Instance isequiv_leftkanfam_counit_equiv
    : IsEquiv leftkanfam_counit_equiv.
  Proof.
    snapply isequiv_adjointify.
    - intros [R e]. exact (R o j).
    - intros [R e]. srapply path_sigma_hprop; cbn.
      funext y.
      exact (path_universe _ (feq:=e y)).
    - intros P.
      funext x.
      rapply isext_leftkanfam.
  Defined. (* data: the inverse, computed with *)

  (** Using these facts we can show that the map [_ <| j] is an embedding if [j] is an embedding. *)
  Definition isembed_leftkanfam_ext
    : IsEmbedding (fun P => P <| j)
    := mapinO_compose (O:=-1) leftkanfam_counit_equiv pr1.

End EmbedProofLeft.

Example leftkanfam_counit_equiv_pr1 `{Univalence} {X Y : Type} (j : X -> Y)
  (isem : IsEmbedding j) (P : X -> Type)
  : (leftkanfam_counit_equiv j isem P).1 = P <| j
  := idpath.

(** * 2. The right Kan extension *)

(** Dual proof for the right Kan extension. *)
Section EmbedProofRight.
  Context `{Univalence} {X Y : Type} (j : X -> Y) (isem : IsEmbedding j).

  Definition isequiv_unit_rightkanfam_rightkanfam (P : X -> Type) {y : Y}
    : IsEquiv (unit_rightkanfam (P |> j) j y).
  Proof.
    snapply isequiv_adjointify.
    - intros C [x p]. exact (C (x; p) (x; idpath)).
    - intros C. funext [x p]. destruct p. funext w.
      rapply (@transport _ (fun t => C t (t.1; idpath) = C (x; idpath) t) _ w
        (center _ (isem (j x) (x; idpath) w)) idpath).
    - intros a. funext [x p]. destruct p.
      reflexivity.
  Defined. (* data: the inverse, computed with *)

  Definition rightkanfam_unit_equiv (P : X -> Type)
    : {R : Y -> Type & forall y, IsEquiv (unit_rightkanfam R j y)}.
  Proof.
    exists (P |> j).
    rapply isequiv_unit_rightkanfam_rightkanfam.
  Defined. (* data: a dependent pair, computed with *)

  #[export] Instance isequiv_rightkanfam_unit_equiv
    : IsEquiv rightkanfam_unit_equiv.
  Proof.
    snapply isequiv_adjointify.
    - intros [R e]. exact (R o j).
    - intros [R e]. srapply path_sigma_hprop; cbn.
      funext y.
      symmetry; exact (path_universe _ (feq:=e y)).
    - intros P.
      funext x.
      rapply isext_rightkanfam.
  Defined. (* data: the inverse, computed with *)

  (** The map [_ |> j] is an embedding if [j] is an embedding. *)
  Definition isembed_rightkanfam_ext
    : IsEmbedding (fun P => P |> j)
    := mapinO_compose (O:=-1) rightkanfam_unit_equiv pr1.

End EmbedProofRight.

Example rightkanfam_unit_equiv_pr1 `{Univalence} {X Y : Type} (j : X -> Y)
  (isem : IsEmbedding j) (P : X -> Type)
  : (rightkanfam_unit_equiv j isem P).1 = P |> j
  := idpath.
