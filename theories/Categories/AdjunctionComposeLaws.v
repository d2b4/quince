(** The laws of composition of adjunctions: composing with the
    identity adjunction on either side gives the adjunction back, and
    composition is associative, as paths in the type of adjunctions with
    their functors over the unit and associativity paths of functor
    composition.

    Re-proved from Coq-HoTT Categories.Adjoint.Composition.IdentityLaws
    ([left_identity], [right_identity]) and .AssociativityLaw
    ([associativity]); Jason Gross. The paths are
    [AdjunctionPath.path_adjunction_over] over paths of functors built
    by [FunctorPath.path_functor] with identity object paths, where
    Coq-HoTT uses the tactic [Adjoint.Composition.LawsTactic.law_t].
    Composition is diagrammatic, so Coq-HoTT's [left_identity], of
    [1 o A], is [adjunction_compose_id_right] here, its
    [right_identity] is [adjunction_compose_id_left], and its
    [associativity] is [adjunction_compose_assoc] reversed.

    Contents:
    1. The identity laws
    2. Associativity

    Layer: Categories.

    Provenance: Coq-HoTT; module
    HoTT.Categories.Adjoint.Composition.IdentityLaws, .AssociativityLaw,
    .LawsTactic; commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 149 upstream
    lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor FunctorPath Adjunction
  AdjunctionPath AdjunctionCompose.

(** [path_adjunction_over] along functor paths with identity object
    paths, leaving the units and counits to compare. *)
Local Ltac adjunction_path :=
  match goal with |- ((?F0, ?G0); _) = ((?F1, ?G1); _) =>
    refine (path_adjunction_over
              (path_functor F0 F1 (fun _ => idpath) (fun _ _ _ => id_right _ @ (id_left _)^))
              (path_functor G0 G1 (fun _ => idpath) (fun _ _ _ => id_right _ @ (id_left _)^))
              _ _ _ _)
  end;
  intro; rewrite !ap_fobj_path_functor; cbn; rewrite ?fmor_id, ?id_left, ?id_right.

Section Laws.

  Context `{Funext}.

(** * 1. The identity laws *)

  Lemma adjunction_compose_id_left {C D : PreCategory} {F : Functor C D} {G : Functor D C}
    (A : Adjunction F G)
    : ((_, _); adjunction_compose (adjunction_identity C) A) = ((F, G); A)
      :> AdjunctionWithFunctors C D.
  Proof. adjunction_path; reflexivity. Qed.

  Lemma adjunction_compose_id_right {C D : PreCategory} {F : Functor C D} {G : Functor D C}
    (A : Adjunction F G)
    : ((_, _); adjunction_compose A (adjunction_identity D)) = ((F, G); A)
      :> AdjunctionWithFunctors C D.
  Proof. adjunction_path; reflexivity. Qed.

(** * 2. Associativity *)

  Lemma adjunction_compose_assoc {C D E X : PreCategory} {F1 : Functor C D} {G1 : Functor D C}
    {F2 : Functor D E} {G2 : Functor E D} {F3 : Functor E X} {G3 : Functor X E}
    (A1 : Adjunction F1 G1) (A2 : Adjunction F2 G2) (A3 : Adjunction F3 G3)
    : ((_, _); adjunction_compose (adjunction_compose A1 A2) A3)
      = ((_, _); adjunction_compose A1 (adjunction_compose A2 A3))
      :> AdjunctionWithFunctors C X.
  Proof.
    adjunction_path.
    - rewrite (fmor_comp G1). exact (assoc' _ _ _).
    - rewrite (fmor_comp F3). exact (assoc' _ _ _).
  Qed.

End Laws.
