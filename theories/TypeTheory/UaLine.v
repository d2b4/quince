(** The line in the fibrant universe from an equivalence. For small
    types [A], [B] over [Γ] with Kan structures [α], [β], a map [w : A →
    B] and an equivalence structure [E] on it, the fibrant line [(P, ρ)]
    over [Γ × I] of IntervalGlue has a code [ua_line : Γ × I → U], a
    line in the fibrant universe; at the end [0] it is the code of [(A,
    α)] and at [1] that of [(B, β)] ([ua_line_end], [ua_line_ends]).
    Each end is the code along [⟨id, e⟩] ([FibCodeSubst.fib_code_subst],
    reversed) of [P] at that end, which is [(A, α)] or [(B, β)]
    ([IntervalGlue.line_ty_end], [line_kan_end]).

    Original over IntervalGlue and FibCodeSubst, following Orton and
    Pitts, "Axioms for modelling cubical type theory in a topos", LMCS
    14(4:23) (2018), arXiv 1712.04864v4, proof of Theorem 7.3, page 24:
    "[(P, ρ)[⟨id, 0⟩] = (A, α)] and similarly [(P, ρ)[⟨id, 1⟩] = (B,
    β)]. Therefore we define [equivToPath f e ≜ (P, ρ)]", here as a
    code, as in Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    8.2, page 21.

    Contents:
    1. The line
    2. Its ends

    Layer: TypeTheory.
    Dependencies: IntervalGlue, FibCodeSubst, FibCode, FibUniverse,
    KanCase, IntervalSides, IntervalCof, KanStructure, KanSubst,
    PresheafPartialMap, PresheafGlueAction, GlueEquivStr, PresheafPiData,
    PresheafTypes, PresheafUniverse, PresheafUniverseClassify,
    CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import PresheafTypes PresheafUniverse PresheafUniverseClassify
  PresheafPiData CartesianCube KanStructure KanSubst PresheafPartialMap PresheafGlueAction
  GlueEquivStr IntervalCof KanCase IntervalSides IntervalGlue FibUniverse FibCode FibCodeSubst.

Section UaLine.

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
  Local Notation F := (fib_presheaf U El).
  Local Notation line_ty := (line_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation line_kan := (line_kan U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).

  Context {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A) (β : KanStr B)
    (w : CpshMap U El A B) (E : EquivStr w).

  (** * 1. The line *)

  (** [⌜(P, ρ)⌝ : Γ × I → U], the code of the fibrant line. *)
  Definition ua_line : NatTrans (ctx_int Γ) F
    := fib_code U El (line_ty A B w) (line_kan A B α β w E).

  (** At a point it is [P] there, as a type over the cube, with [ρ]
      restricted to it. *)
  Example ua_line_value (c : cart_cube) (z : ctx_int Γ c)
    : ua_line c z
      = (hs_char_at U El cart_cube (ctx_int Γ) (line_ty A B w) c z;
         kan_subst (yoneda_inv cart_cube (ctx_int Γ) _ z) (line_ty A B w)
           (line_kan A B α β w E))
    := idpath.

  (** * 2. Its ends *)

  (** [⌜(P, ρ)⌝ ∘ ⟨id, e⟩ = ⌜(A, α)⌝] or [⌜(B, β)⌝]. *)
  Theorem ua_line_end (e : Bool)
    : nattrans_comp (ctx_end Γ e) ua_line
      = fib_code U El (side_ty U El A B e) (end_kan U El A B α β e).
  Proof.
    refine ((fib_code_subst (ctx_end Γ e) (line_ty A B w) (line_kan A B α β w E))^ @ _).
    exact (ap (fun X : {T : CodePsh U El (elements Γ) & KanStr T} => fib_code U El X.1 X.2)
             (path_sigma' KanStr (line_ty_end _ _ _ _ _ _ _ _ _ _ A B w e)
                (line_kan_end _ _ _ _ _ _ _ _ _ _ A B α β w E e))).
  Qed.

  (** [ua_line] as a line from [⌜A⌝] to [⌜B⌝]. *)
  Corollary ua_line_ends
    : (nattrans_comp (ctx_end Γ false) ua_line = fib_code U El A α)
      * (nattrans_comp (ctx_end Γ true) ua_line = fib_code U El B β).
  Proof. exact (ua_line_end false, ua_line_end true). Qed.

End UaLine.
