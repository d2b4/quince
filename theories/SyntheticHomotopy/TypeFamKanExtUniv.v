(** The universal properties of the Kan extensions of type families
    of [TypeFamKanExt]. A transformation [P >=> R o j] factors through
    the unit of [P <| j] as one [P <| j >=> R], and with funext the
    factorization is unique; dually for [P |> j] and its counit. The
    extensions are left and right adjoint to restriction along [j]:
    [(P <| j >=> R) <~> (P >=> R o j)] and
    [(R >=> P |> j) <~> (R o j >=> P)].

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.InjectiveTypes.TypeFamKanExt, lines 143–239; the Coq-HoTT
    contributors, formalizing section 4 of M. Escardó, "Injective types
    in univalent mathematics". The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md), so it is re-proved here.

    Contents:
    1. Universal properties
    2. Adjunctions to restriction

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.InjectiveTypes.TypeFamKanExt
    (lines 143–239: univ_property_leftkanfam, univ_property_rightkanfam and
    their contractibility, leftadjoint_leftkanfam, rightadjoint_rightkanfam);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 281 upstream lines;
    adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.SyntheticHomotopy Require Import TypeFamKanExt.

(** * 1. Universal properties *)

(** Universal property of the Kan extensions. *)
Definition univ_property_leftkanfam {X Y} {j : X -> Y}
  {P : X -> Type} {R : Y -> Type} (a : P >=> R o j)
  : { b : P <| j >=> R & compose_mapfam (b o j) (unit_leftkanfam P j) == a}.
Proof.
  snrefine (_; _).
  - intros y [[x p] A]. exact (p # a x A).
  - intros x. reflexivity.
Defined. (* data: a map of families, computed with *)

Example univ_property_leftkanfam_idpath {X Y} {j : X -> Y} {P : X -> Type}
  {R : Y -> Type} (a : forall x, P x -> R (j x)) (x : X) (c : P x)
  : (univ_property_leftkanfam (j := j) a).1 (j x) ((x; idpath); c) = a x c
  := idpath.

Definition contr_univ_property_leftkanfam `{Funext} {X Y} {j : X -> Y}
  {P : X -> Type} {R : Y -> Type} {a : P >=> R o j}
  : Contr { b : P <| j >=> R | compose_mapfam (b o j) (unit_leftkanfam P j) == a}.
Proof.
  apply (Build_Contr _ (univ_property_leftkanfam a)).
  intros [b F].
  symmetry. (* Do now to avoid inversion in the first subgoal. *)
  srapply path_sigma.
  - funext y. funext [[w []] c]. srefine (ap10 (F w) c).
  - simpl.
    funext x.
    lhs napply transport_forall_constant.
    lhs napply transport_paths_Fl.
    apply moveR_Vp.
    rhs napply concat_p1.
    unfold compose_mapfam, unit_leftkanfam.
    symmetry.
    pose (i := fun px: P x => ((x; 1); px) : (P <| j) (j x)).
    lhs napply (ap_compose (fun k : (P <| j) >=> R => k (j x)) (fun ka => ka o i)).
    (* [ap (fun k => k (j x))] is exactly [apD10], so it cancels the first [path_forall]. *)
    lhs nrefine (ap _ (apD10_path_forall _ _ _ _)).
    lhs rapply (ap_precompose _ i).
    unfold path_forall, ap10.
    rewrite (eisretr apD10); cbn.
    apply eissect.
Qed.

Definition univ_property_rightkanfam {X Y} {j : X -> Y}
  {P : X -> Type} {R : Y -> Type} (a : R o j >=> P)
  : { b : R >=> P |> j & compose_mapfam (counit_rightkanfam P j) (b o j) == a}.
Proof.
  snrefine (_; _).
  - intros y A [x p]. exact (a x (p^ # A)).
  - intro x. reflexivity.
Defined. (* data: a map of families, computed with *)

Definition contr_univ_property_rightkanfam `{Funext} {X Y} {j : X -> Y}
  {P : X -> Type} {R : Y -> Type} (a : R o j >=> P)
  : Contr { b : R >=> P |> j & compose_mapfam (counit_rightkanfam P j) (b o j) == a}.
Proof.
  apply (Build_Contr _ (univ_property_rightkanfam a)).
  intros [b F].
  symmetry. (* Do now to avoid inversion in the first subgoal. *)
  srapply path_sigma.
  - funext y. funext C. funext [x p]. destruct p. srefine (ap10 (F x) C).
  - simpl.
    funext x.
    lhs napply transport_forall_constant.
    lhs napply transport_paths_Fl.
    apply moveR_Vp.
    symmetry.
    lhs napply concat_p1.
    unfold compose_mapfam.
    lhs napply (ap_compose (fun k : R >=> (P |> j) => k (j x)) (fun ka => _ o ka)).
    (* [ap (fun k => k (j x))] is exactly [apD10], so it cancels the first [path_forall]. *)
    lhs nrefine (ap _ (apD10_path_forall _ _ _ _)).
    lhs napply ap_postcompose.
    unfold path_forall, ap10.
    rewrite (eisretr apD10).
    change (ap _ ?p) with (apD10 p (x; 1)).
    napply moveR_equiv_V.
    funext r.
    exact (apD10_path_forall _ _ _ (x; _)).
Qed.

(** * 2. Adjunctions to restriction *)

(** The above (co)unit constructions are special cases of the following, which tells us that these extensions are adjoint to restriction by [j] *)
Definition leftadjoint_leftkanfam `{Funext} {X Y : Type} (P : X -> Type)
  (R : Y -> Type) (j : X -> Y)
  : ((P <| j) >=> R) <~> (P >=> R o j).
Proof.
  snapply equiv_adjointify.
  - intros a x B. exact (a (j x) ((x; idpath); B)).
  - intros b y [[x p] C]. exact (p # (b x C)).
  - intros b. by funext x C.
  - intros a. by funext y [[x []] C].
Defined. (* data: a map of families, computed with *)

Definition rightadjoint_rightkanfam `{Funext} {X Y : Type} (P : X -> Type)
  (R : Y -> Type) (j : X -> Y)
  : (R >=> (P |> j)) <~> (R o j >=> P).
Proof.
  snapply equiv_adjointify.
  - intros a x C. exact (a (j x) C (x; idpath)).
  - intros a y C [x p]. apply (a x). exact (p^ # C).
  - intros a. by funext x C.
  - intros b. funext y C [x p]. destruct p; cbn. reflexivity.
Defined. (* data: a map of families, computed with *)

Example leftadjoint_leftkanfam_apply `{Funext} {X Y : Type} (P : X -> Type)
  (R : Y -> Type) (j : X -> Y) (a : (P <| j) >=> R) (x : X) (c : P x)
  : leftadjoint_leftkanfam P R j a x c = a (j x) ((x; idpath); c)
  := idpath.
