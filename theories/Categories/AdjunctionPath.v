(** Paths between adjunctions: the adjunctions between two functors
    form a set, and two of them are equal when their units and counits
    agree at each object. Two adjunctions between different pairs of
    functors are equal, in the type of adjunctions with their functors,
    over paths of the functors when their units and counits agree
    through the [idtomor]s of the object paths.

    Re-proved from Coq-HoTT Categories.Adjoint.Paths
    ([equiv_sig_adjunction] as [issig_adjunction], [trunc_adjunction]
    as [ishset_adjunction], and [path_adjunction]); Jason Gross.
    Coq-HoTT's [path_adjunction'], from equal units and counits as
    transformations, is not stated apart: [path_adjunction] uses
    [path_nattrans] inside its proof. [path_adjunction_over] is added for
    the laws of composition, which Coq-HoTT proves with the tactic
    [Adjoint.Composition.LawsTactic.law_t].

    Contents:
    1. Adjunctions between two functors
    2. Adjunctions over paths of functors

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Adjoint.Paths; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 80 upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction.

(** * 1. Adjunctions between two functors *)

Section Paths.

  Context `{Funext} {C D : PreCategory} (F : Functor C D) (G : Functor D C).

  Definition issig_adjunction
    : {eta : NatTrans (functor_identity C) (functor_compose F G)
       & {eps : NatTrans (functor_compose G F) (functor_identity D)
          & {_ : forall c, cat_comp (fmor F (eta c)) (eps (F c)) = cat_id (F c)
             & forall d, cat_comp (eta (G d)) (fmor G (eps d)) = cat_id (G d)}}}
      <~> Adjunction F G
    := ltac:(issig).

  Global Instance ishset_adjunction : IsHSet (Adjunction F G).
  Proof. exact (istrunc_equiv_istrunc _ issig_adjunction). Qed.

  Lemma path_adjunction (A A' : Adjunction F G)
    : (forall c, adj_unit A c = adj_unit A' c) -> (forall d, adj_counit A d = adj_counit A' d)
      -> A = A'.
  Proof.
    intros hu hc.
    destruct A as [eta eps tl tr], A' as [eta' eps' tl' tr']; cbn in *.
    assert (e1 : eta = eta') by (apply path_nattrans; exact hu).
    assert (e2 : eps = eps') by (apply path_nattrans; exact hc).
    destruct e1, e2.
    destruct (path_ishprop tl tl'), (path_ishprop tr tr').
    reflexivity.
  Qed.

End Paths.

(** * 2. Adjunctions over paths of functors *)

(** An adjunction together with its two functors. *)
Definition AdjunctionWithFunctors (C D : PreCategory) : Type
  := {fg : Functor C D * Functor D C & Adjunction (fst fg) (snd fg)}.

Example adjunction_with_functors_identity (C : PreCategory) : AdjunctionWithFunctors C C
  := ((functor_identity C, functor_identity C); adjunction_identity C).

(** Adjunctions [F ⊣ G] and [F' ⊣ G'] are equal over paths [r : F = F']
    and [s : G = G'] when the units and counits agree through the
    [idtomor]s of the object paths of [r] and [s]. *)
Lemma path_adjunction_over `{Funext} {C D : PreCategory} {F F' : Functor C D}
  {G G' : Functor D C} (r : F = F') (s : G = G') (A : Adjunction F G) (A' : Adjunction F' G')
  (hu : forall c, cat_comp (adj_unit A c)
                    (cat_comp (fmor G (idtomor (ap10 (ap fobj r) c)))
                       (idtomor (ap10 (ap fobj s) (F' c))))
                  = adj_unit A' c)
  (hc : forall d, adj_counit A d
                  = cat_comp (cat_comp (fmor F (idtomor (ap10 (ap fobj s) d)))
                                (idtomor (ap10 (ap fobj r) (G' d))))
                      (adj_counit A' d))
  : ((F, G); A) = ((F', G'); A') :> AdjunctionWithFunctors C D.
Proof.
  destruct r, s. apply (path_sigma' _ idpath); cbn.
  apply path_adjunction.
  - intro c. rewrite <- (hu c). cbn. rewrite (fmor_id G), !id_right. reflexivity.
  - intro d. rewrite (hc d). cbn. rewrite (fmor_id F), !id_left. reflexivity.
Qed.
