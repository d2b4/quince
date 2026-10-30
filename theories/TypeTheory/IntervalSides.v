(** The partial type [C] of the Glue type over [Γ × I]: over
    [(Γ × I)|Φ], [Φ = (i = 0) ∨ (i = 1)], it is [A] on the side [0]
    and [B] on the side [1] ([sides_ty]), the type by cases of
    [TypeTheory/KanCase] on [IntervalCof.int_side], for [A] and [B]
    over [Γ] pulled back to [Γ × I] and restricted to [(Γ × I)|Φ],
    so that on the side [1] it is the type [B] of the Glue type. From Kan
    structures [α] on [A] and [β] on [B] it has the Kan structure by
    cases ([sides_kan]); at the end [0] it is [(A, α)] and at [1] it is
    [(B, β)] ([sides_ty_end], [sides_kan_end]).

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    proof of Theorem 7.3, page 24: [C ((x, i), u) ≜ ((λ_ : [i = 0] → A
    x) ∪ (λ_ : [i = 1] → B x)) u], its fibration structure [γ] by
    cases on the side of a line, and [(C, γ)[⟨id, 0, ∗⟩] = (A, α)],
    similarly at [1].

    Contents:
    1. The type
    2. The Kan structure
    3. The ends

    Layer: TypeTheory.
    Dependencies: KanCaseSubst, KanCase, IntervalCof, KanCwF, KanSubst,
    KanStructure, KanFamily, PresheafCofType, PresheafTypes,
    CubicalSet, CubeSieve, CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubicalSet PresheafTypes
  PresheafCofType KanFamily KanStructure KanSubst KanCwF IntervalCof KanCase KanCaseSubst.

Section IntervalSides.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation I := (cube_interval : Psh).
  Local Notation sub := (psh_ty_mor U El cart_cube).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation side := (fun c z => int_side U El cofc El_cofc (c := c) z).
  Local Notation side_mor
    := (fun c d u z => int_side_mor U El cofc El_cofc (c := c) (d := d) u z).

  Context {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A) (β : KanStr B).

  (** [X] over [Γ] pulled back to [Γ × I] and restricted to [(Γ × I)|Φ]. *)
  Local Notation pull X
    := (sub (incl (ctx_int Γ) (int_cof Γ)) (sub (presheaf_pr1 cart_cube Γ I) X)).

  (** * 1. The type *)

  (** [C]: [A] on the side [0], [B] on [1]. *)
  Definition sides_ty : CodePsh U El (elements (Restr (ctx_int Γ) (int_cof Γ)))
    := case_ty U El side side_mor (pull A) (pull B).

  Example sides_ty_ob_end (c : cart_cube) (ρ : Γ c)
    : (cpsh_ob sides_ty (c; ctx_end_restr U El cofc El_cofc Γ false c ρ)
       = cpsh_ob A (c; ρ))
      * (cpsh_ob sides_ty (c; ctx_end_restr U El cofc El_cofc Γ true c ρ)
         = cpsh_ob B (c; ρ))
    := (idpath, idpath).

  (** * 2. The Kan structure *)

  Definition sides_side_kan (b : Bool)
    : KanStr (side_ty U El (pull A) (pull B) b)
    := match b with
       | false => kan_subst _ _ (kan_subst (presheaf_pr1 cart_cube Γ I) A α)
       | true => kan_subst _ _ (kan_subst (presheaf_pr1 cart_cube Γ I) B β)
       end.

  Definition sides_kan : KanStr sides_ty
    := kan_case U El side side_mor _ _ sides_side_kan.

  Example sides_kan_comp {n : nat} (x : GenEl (cube (S n))) (xn : IsNaturalEl x)
    (r r' : dim_term n) (φ : DSieve (cube n)) (t : Tube sides_ty x φ) (b : Cap sides_ty x r)
    (a : PAgree (A := sides_ty) t b)
    : kan_comp sides_kan x xn r r' φ t b a
      = case_comp U El side side_mor _ _ sides_side_kan x xn r r' φ t b a
    := idpath.

  (** * 3. The ends *)

  (** Along [ρ ↦ ((ρ, e), ∗)], [A] pulled back to [(Γ × I)|Φ] is [A]. *)
  Lemma sub_end_proj (e : Bool) (X : CodePsh U El (elements Γ))
    : sub (ctx_end_restr U El cofc El_cofc Γ e) (pull X) = X.
  Proof.
    snapply path_codepsh; [reflexivity|]. intros a a' f y. cbn.
    apply (ap (fun h => cpsh_mor X h y)). apply path_elem_mor. reflexivity.
  Qed.

  Theorem sides_ty_end (e : Bool)
    : sub (ctx_end_restr U El cofc El_cofc Γ e) sides_ty = side_ty U El A B e.
  Proof.
    refine (case_ty_subst U El side side_mor _ _ (ctx_end_restr U El cofc El_cofc Γ e) e
              (fun c ρ => idpath) @ _).
    destruct e; apply sub_end_proj.
  Defined. (* data: the Kan structures at the ends are transported along it *)

  (** The Kan structure on [A] or [B], by the side. *)
  Definition end_kan (e : Bool) : KanStr (side_ty U El A B e)
    := match e with false => α | true => β end.

  Example end_kan_false : end_kan false = α := idpath.

  (** Along [ρ ↦ ((ρ, e), ∗)], a Kan structure pulled back to
      [(Γ × I)|Φ] is itself. *)
  Lemma kan_end_proj (e : Bool) {X : CodePsh U El (elements Γ)} (κ : KanStr X)
    : transport KanStr (sub_end_proj e X)
        (kan_subst (ctx_end_restr U El cofc El_cofc Γ e) (pull X)
           (kan_subst _ _ (kan_subst (presheaf_pr1 cart_cube Γ I) X κ)))
      = κ.
  Proof.
    apply path_kanstr. intros n x xn r r' φ t b a m f p.
    refine (kan_transport_value U El (sub_end_proj e X) _ x xn r r' φ t b a
              (pagree_transport U El _ a) m f p @ _).
    refine (transport_El_code U El (sub_end_proj e X) (m; x m f) idpath _ @ _). cbn.
    (* The projection after [ctx_end_restr] is the identity on points. *)
    refine (ap (fun c => c.1 m f p) (kan_comp_congr κ x _ xn r r' φ _ _ _ a));
      apply path_pfam; intros m' f' h'.
    - exact (tube_transport_value U El (sub_end_proj e X)^ t m' f' h'
             @ transport_El_code U El (sub_end_proj e X)^ ((m'; x m' f') : elements Γ)
                 idpath _).
    - exact (cap_transport_value U El (sub_end_proj e X)^ b m' f' h'
             @ transport_El_code U El (sub_end_proj e X)^ ((m'; x m' f') : elements Γ)
                 idpath _).
  Qed.

  Theorem sides_kan_end (e : Bool)
    : transport KanStr (sides_ty_end e)
        (kan_subst (ctx_end_restr U El cofc El_cofc Γ e) sides_ty sides_kan)
      = end_kan e.
  Proof.
    unfold sides_ty_end. refine (transport_pp KanStr _ _ _ @ _).
    refine (ap (transport KanStr _)
              (kan_case_subst U El side side_mor _ _ sides_side_kan
                 (ctx_end_restr U El cofc El_cofc Γ e) e (fun c ρ => idpath)) @ _).
    destruct e; exact (kan_end_proj _ _).
  Qed.

End IntervalSides.
