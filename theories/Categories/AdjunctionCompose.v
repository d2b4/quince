(** Constructions on adjunctions: adjunctions [F ⊣ G] and [F' ⊣ G']
    compose to [F ; F' ⊣ G' ; G], with unit [η ; G η' F] and counit
    [F' ε G' ; ε']; and an adjunction [F ⊣ G] gives the opposite
    adjunction [Gᵒᵖ ⊣ Fᵒᵖ], the unit and counit exchanged.

    Re-proved from Coq-HoTT Categories.Adjoint.Composition.Core
    ([compose_unit], [compose_counit], [compose]) and
    Categories.Adjoint.Dual ([opposite]); Jason Gross. Composition of
    functors is diagrammatic. Coq-HoTT's [opposite_involutive] holds by
    conversion there, whose opposite precategory is involutive by
    conversion; here [Cᵒᵖᵒᵖ] is only equal to [C]
    ([CatPrecategory.opposite_opposite]), and the statement is left out.

    Contents:
    1. The composite adjunction
    2. The opposite adjunction

    Layer: Categories.

    Provenance: Coq-HoTT; module HoTT.Categories.Adjoint.Composition.Core,
    Adjoint.Dual; commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 121
    upstream lines; reproved.

    License: BSD 2-clause (Coq-HoTT); the notice is kept verbatim in
    docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction.

(** * 1. The composite adjunction *)

Section Compose.

  Context {C D E : PreCategory} {F : Functor C D} {G : Functor D C} {F' : Functor D E}
    {G' : Functor E D} (A : Adjunction F G) (A' : Adjunction F' G').

  Definition adjunction_compose_unit
    : NatTrans (functor_identity C) (functor_compose (functor_compose F F') (functor_compose G' G)).
  Proof.
    snapply Build_NatTrans.
    - intro c. exact (cat_comp (adj_unit A c) (fmor G (adj_unit A' (F c)))).
    - intros c c' f; cbn.
      refine (assoc _ _ _ @ ap (fun w => cat_comp w _) (nt_natural (adj_unit A) f) @ _); cbn.
      refine (assoc' _ _ _ @ _ @ assoc _ _ _). apply ap.
      refine ((fmor_comp G _ _)^ @ _ @ fmor_comp G _ _). apply (ap (fmor G)).
      exact (nt_natural (adj_unit A') (fmor F f)).
  Defined. (* data: the triangles compute with its components *)

  Definition adjunction_compose_counit
    : NatTrans (functor_compose (functor_compose G' G) (functor_compose F F')) (functor_identity E).
  Proof.
    snapply Build_NatTrans.
    - intro e. exact (cat_comp (fmor F' (adj_counit A (G' e))) (adj_counit A' e)).
    - intros e e' h; cbn.
      refine (assoc _ _ _ @ _ @ assoc _ _ _).
      refine (ap (fun w => cat_comp w _)
                ((fmor_comp F' _ _)^ @ ap (fmor F') (nt_natural (adj_counit A) (fmor G' h))
                 @ fmor_comp F' _ _) @ _); cbn.
      refine (assoc' _ _ _ @ _). apply ap.
      exact (nt_natural (adj_counit A') h).
  Defined. (* data: the triangles compute with its components *)

  Definition adjunction_compose
    : Adjunction (functor_compose F F') (functor_compose G' G).
  Proof.
    snapply (Build_Adjunction _ _ _ _ adjunction_compose_unit adjunction_compose_counit).
    - intro c; cbn.
      assert (h : cat_comp (cat_comp (fmor F (adj_unit A c)) (fmor F (fmor G (adj_unit A' (F c)))))
                    (adj_counit A (G' (F' (F c)))) = adj_unit A' (F c)).
      { refine (assoc' _ _ _ @ ap (cat_comp _) (nt_natural (adj_counit A) (adj_unit A' (F c)))
                @ assoc _ _ _ @ _); cbn.
        rewrite (adj_triangle_l A c). exact (id_left _). }
      rewrite (fmor_comp F), assoc, <- (fmor_comp F'), h. exact (adj_triangle_l A' (F c)).
    - intro e; cbn.
      assert (h : cat_comp (adj_unit A' (F (G (G' e))))
                    (cat_comp (fmor G' (fmor F' (adj_counit A (G' e)))) (fmor G' (adj_counit A' e)))
                  = adj_counit A (G' e)).
      { refine (assoc _ _ _ @ ap (fun w => cat_comp w _)
                  (nt_natural (adj_unit A') (adj_counit A (G' e)))^ @ assoc' _ _ _ @ _); cbn.
        rewrite (adj_triangle_r A' e). exact (id_right _). }
      rewrite (fmor_comp G'), assoc', <- (fmor_comp G), h. exact (adj_triangle_r A (G' e)).
  Defined. (* data: its value is computed with *)

  Example adjunction_compose_unit_component (c : C)
    : adj_unit adjunction_compose c = cat_comp (adj_unit A c) (fmor G (adj_unit A' (F c)))
    := idpath.

End Compose.

(** * 2. The opposite adjunction *)

Section Opposite.

  Context {C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction F G).

  (** [Gᵒᵖ ⊣ Fᵒᵖ]: the counit of [A] is the unit, its unit the counit. *)
  Definition adjunction_opposite : Adjunction (functor_opp G) (functor_opp F).
  Proof.
    snapply Build_Adjunction.
    - snapply Build_NatTrans.
      + intro d. exact (adj_counit A d).
      + intros d d' f. exact (nt_natural (adj_counit A) f)^.
    - snapply Build_NatTrans.
      + intro c. exact (adj_unit A c).
      + intros c c' f. exact (nt_natural (adj_unit A) f)^.
    - intro d. exact (adj_triangle_r A d).
    - intro c. exact (adj_triangle_l A c).
  Defined. (* data: its value is computed with *)

  Example adjunction_opposite_unit (d : D)
    : adj_unit adjunction_opposite d = adj_counit A d := idpath.

End Opposite.
