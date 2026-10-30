(** The fibrant line of types [P] from an equivalence. For a map [w :
    A → B] over [Γ] with an equivalence structure [E], and Kan
    structures [α] on [A] and [β] on [B], [P] is the Glue type over [Γ ×
    I] of the partial map [IntervalSidesMap.sides_map] along the
    cofibration [(i = 0) ∨ (i = 1)] ([line_ty]), with the aligned Kan
    structure [GlueAligned.glue_kan_aligned] ([line_kan]). At the end
    [0] it is [(A, α)] and at [1] it is [(B, β)] ([line_ty_end],
    [line_kan_end]).
    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    proof of Theorem 7.3, page 24: [P ≜ SGlue Φ C (λ(x, _) → B x) f'],
    its fibration structure [ρ] with [(P, ρ)[ι] = (C, γ)], "and hence
    [(P, ρ)[⟨id, 0⟩] = (P, ρ)[ι ∘ ⟨id, 0, ∗⟩] = (C, γ)[⟨id, 0, ∗⟩] = (A,
    α)] and similarly [(P, ρ)[⟨id, 1⟩] = (B, β)]".
    Contents:
    1. The line
    2. Its ends
    Layer: TypeTheory.
    Dependencies: IntervalSidesMap, IntervalSides, KanCase, IntervalCof,
    GlueAligned, GlueRestrict, GlueEquivStr, KanCwF, KanSubst,
    KanStructure, KanFamily, PresheafPartialMap, PresheafCofType,
    PresheafGlueAction, CubicalSet, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafTypes; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.
    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import PresheafTypes PresheafPiData CartesianCube CubeSieve
  CubeCofibration CubicalSet KanFamily KanStructure KanSubst KanCwF PresheafCofType
  PresheafPartialMap PresheafGlueAction GlueEquivStr GlueRestrict GlueAligned IntervalCof KanCase
  IntervalSides IntervalSidesMap.

Section IntervalGlue.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)})
    (idc : forall u : U, El u -> El u -> U)
    (El_idc : forall (u : U) (x y : El u), El (idc u x y) <~> x = y).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation I := (cube_interval : Psh).
  Local Notation Ty := (psh_ty U El cart_cube).
  Local Notation sub := (psh_ty_mor U El cart_cube).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_kan_aligned := (@glue_kan_aligned _ U El cofc El_cofc pshpic El_pshpic
    sigc El_sigc idc El_idc _ _ _ _).
  Local Notation glue_kan_aligned_restrict := (@glue_kan_aligned_restrict _ U El cofc El_cofc
    pshpic El_pshpic sigc El_sigc idc El_idc _ _ _ _).
  Local Notation glue_restrict := (@glue_restrict _ U El cofc El_cofc pshpic El_pshpic
    sigc El_sigc idc El_idc _ _ _ _).

  Context {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A) (β : KanStr B)
    (w : CpshMap U El A B) (E : EquivStr w).

  Local Notation pr1 := (presheaf_pr1 cart_cube Γ I).
  Local Notation C := (sides_ty U El cofc El_cofc A B).

  (** * 1. The line *)

  (** [P], the Glue type of [f'] over [Γ × I]. *)
  Definition line_ty : CodePsh U El (elements (ctx_int Γ))
    := glue_ty (sides_map_partial U El cofc El_cofc A B w).

  (** At the ends, where [Φ] holds, its points are those of [A] and [B]. *)
  Example line_ty_ob_end (c : cart_cube) (ρ : Γ c)
    : (cpsh_ob line_ty (c; ctx_end Γ false c ρ) = cpsh_ob A (c; ρ))
      * (cpsh_ob line_ty (c; ctx_end Γ true c ρ) = cpsh_ob B (c; ρ))
    := (idpath, idpath).

  (** Its Kan structure, aligned with [C]'s on [(Γ × I)|Φ]. *)
  Definition line_kan : KanStr line_ty
    := glue_kan_aligned (sides_map_partial U El cofc El_cofc A B w) (kan_subst pr1 B β)
         (sides_equivstr U El cofc El_cofc A B β w E) (sides_kan U El cofc El_cofc A B α β).

  (** Restricted to [(Γ × I)|Φ], [(P, ρ)] is [(C, γ)]. *)
  Example line_kan_restrict
    : transport KanStr (glue_restrict (sides_map_partial U El cofc El_cofc A B w))
        (kan_subst (incl _ _) line_ty line_kan)
      = sides_kan U El cofc El_cofc A B α β
    := glue_kan_aligned_restrict _ _ _ _.

  (** * 2. Its ends *)

  (** [ι : (Γ × I)|Φ → Γ × I] as a morphism of [elements Ty], from [P]
      to [C]. *)
  Local Definition line_incl : @hom (elements Ty) _ (_; line_ty) (_; C)
    := (incl _ _; glue_restrict (sides_map_partial U El cofc El_cofc A B w)).

  (** [⟨id, e, ∗⟩] as a morphism from [C] to [A] or [B]. *)
  Local Definition line_end_restr (e : Bool)
    : @hom (elements Ty) _ (_; C) (Γ; side_ty U El A B e)
    := (ctx_end_restr U El cofc El_cofc Γ e; sides_ty_end U El cofc El_cofc A B e).

  (** A morphism of [elements Ty] moved along a path of its
      substitutions acts on Kan structures as before. *)
  Local Lemma kan_psh_mor_along {a b : elements Ty} (s : hom a b)
    {σ : NatTrans b.1 a.1} (q : s.1 = σ) (K : KanStr a.2)
    : kan_psh_mor U El (σ; transport (fun τ => sub τ a.2 = b.2) q s.2) K = kan_psh_mor U El s K.
  Proof. destruct q. reflexivity. Qed.

  (** [P] at the end [e] is [A] or [B]. *)
  Definition line_ty_end (e : Bool) : sub (ctx_end Γ e) line_ty
                                      = side_ty U El A B e
    := transport (fun τ => sub τ line_ty = side_ty U El A B e)
         (ctx_end_restr_incl U El cofc El_cofc Γ e)
         (cat_comp line_incl (line_end_restr e)).2.

  Theorem line_kan_end (e : Bool)
    : transport KanStr (line_ty_end e) (kan_subst (ctx_end Γ e) line_ty line_kan)
      = end_kan U El A B α β e.
  Proof.
    refine (kan_psh_mor_along (cat_comp line_incl (line_end_restr e))
              (ctx_end_restr_incl U El cofc El_cofc Γ e) line_kan @ _).
    refine (kan_psh_comp U El line_incl (line_end_restr e) line_kan @ _).
    refine (ap (kan_psh_mor U El (line_end_restr e)) line_kan_restrict @ _).
    exact (sides_kan_end U El cofc El_cofc A B α β e).
  Qed.

  (** The same, as the action of [⟨id, e⟩] on Kan structures. *)
  Example line_kan_end_psh (e : Bool)
    : @kan_psh_mor _ U El (_; line_ty) (Γ; side_ty U El A B e) (ctx_end Γ e; line_ty_end e) line_kan
      = end_kan U El A B α β e
    := line_kan_end e.

End IntervalGlue.
