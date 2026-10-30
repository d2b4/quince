(** A type by cases along a map onto one side. If every point of [σ]
    lies on the side [b], the type by cases of [TypeTheory/KanCase]
    substituted along [σ] is the type on [b] substituted along [σ]
    ([case_ty_subst]), and the Kan structure by cases goes to that
    type's Kan structure ([kan_case_subst]). The ends of the partial
    type of [TypeTheory/IntervalSides] are instances.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 7.3, page 24, where the Glue type at the end [0] of the
    interval is [A] and at [1] is [B].

    Contents:
    1. The type
    2. The Kan structure

    Layer: TypeTheory.
    Dependencies: KanCase, KanCwF, KanSubst, KanStructure, KanFamily,
    PresheafPiData, PresheafTypes, CubeSieve, CartesianCube; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve PresheafTypes PresheafPiData
  KanFamily KanStructure KanSubst KanCwF KanCase.

Section KanCaseSubst.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Context {Δ : Psh} (s : forall c : cart_cube, Δ c -> Bool)
    (s_mor : forall (c d : cart_cube) (u : hom d c) (z : Δ c),
        s d (@fmor _ _ Δ c d u z) = s c z)
    (A B : CodePsh U El (elements Δ)) (K : forall b : Bool, KanStr (side_ty U El A B b))
    {Θ : Psh} (σ : NatTrans Θ Δ) (b : Bool) (hσ : forall c ρ, s c (σ c ρ) = b).

  Local Notation side_ty := (side_ty U El A B).
  Local Notation case_ty := (case_ty U El s s_mor A B).
  Local Notation sub := (psh_ty_mor U El cart_cube σ).

  (** * 1. The type *)

  Lemma transport_side_El {a : elements Δ} {b1 b2 : Bool} (p : b1 = b2)
    (y : El (cpsh_ob (side_ty b1) a))
    : transport (fun b => El (cpsh_ob (side_ty b) a)) p y
      = transport El (ap (fun b => cpsh_ob (side_ty b) a) p) y.
  Proof. exact (transport_compose El (fun b => cpsh_ob (side_ty b) a) p y). Qed.

  Theorem case_ty_subst : sub case_ty = sub (side_ty b).
  Proof.
    snapply path_codepsh.
    - apply path_forall; intro a. exact (ap (fun b => cpsh_ob (side_ty b) _) (hσ a.1 a.2)).
    - intros a a' f y. cbn.
      set (ρa := (a.1; σ a.1 a.2) : elements Δ). set (ρa' := (a'.1; σ a'.1 a'.2) : elements Δ).
      refine (transport_compose El (fun h => h a') _ _ @ _).
      refine (_ @ ap (cpsh_mor (side_ty b) _) (transport_compose El (fun h => h a) _ _)^).
      refine (transport_El_any U El _ (ap (fun b => cpsh_ob (side_ty b) ρa') (hσ a'.1 a'.2)) _
              @ _).
      refine (_ @ ap (cpsh_mor (side_ty b) _)
                    (transport_El_any U El (ap (fun b => cpsh_ob (side_ty b) ρa) (hσ a.1 a.2))
                       _ _)).
      refine ((transport_side_El (a := ρa') _ _)^ @ _
              @ ap (cpsh_mor (side_ty b) _) (transport_side_El (a := ρa) _ _)).
      exact (to_side_mor U El s s_mor A B (a := ρa) (a' := ρa') _ (hσ a.1 a.2) (hσ a'.1 a'.2) y)^.
  Qed.

  (** * 2. The Kan structure *)

  Theorem kan_case_subst
    : transport KanStr case_ty_subst (kan_subst σ case_ty (kan_case U El s s_mor A B K))
      = kan_subst σ (side_ty b) (K b).
  Proof.
    apply path_kanstr. intros n x xn r r' φ t b0 a m f p.
    refine (kan_transport_value U El case_ty_subst _ x xn r r' φ t b0 a
              (pagree_transport U El _ a) m f p @ _).
    refine (transport_El_code U El case_ty_subst (m; x m f)
              (ap (fun b => cpsh_ob (side_ty b) _) (hσ m (x m f))) _ @ _).
    refine (ap (transport El _)
              (case_comp_value U El s s_mor A B K _ _ _ _ _ _ _ _ (fun m f => hσ m (x m f))
                 m f p) @ _).
    unfold KanCase.of_side. rewrite transport_side_El.
    refine (transport_El_twice U El _ _ idpath _ @ _). cbn.
    refine (ap (fun c => c.1 m f p) _).
    apply kan_comp_congr; apply path_pfam; intros m' f' h'; unfold KanCase.pfam_to_side; cbn;
      unfold KanCase.to_side; rewrite transport_side_El.
    - rewrite (tube_transport_value U El case_ty_subst^ t m' f' h').
      rewrite (transport_El_code U El case_ty_subst^ (m'; x m' f')
                 (ap (fun b => cpsh_ob (side_ty b) _) (hσ m' (x m' f')))^).
      exact (transport_El_twice U El _ _ idpath _).
    - rewrite (cap_transport_value U El case_ty_subst^ b0 m' f' h').
      rewrite (transport_El_code U El case_ty_subst^ (m'; x m' f')
                 (ap (fun b => cpsh_ob (side_ty b) _) (hσ m' (x m' f')))^).
      exact (transport_El_twice U El _ _ idpath _).
  Qed.

End KanCaseSubst.
