(** Coercion along the line [P] from an equivalence. The line [γ ↦
    (γ, z)] of contexts from [Γ] to [Γ × I] ([int_line]) has the ends
    [⟨id, 0⟩] and [⟨id, 1⟩] ([int_line_end]), so coercion along it is a
    natural map from any Kan type [Q] over [Γ × I] at the end [0] to [Q]
    at [1] ([int_coe]). For the fibrant line [(P, ρ)] of IntervalGlue,
    whose ends are [A] and [B], it is a natural map [coerce : A → B],
    whose value at [a] is the coercion of [a] in [P] from [0] to [1]
    along [γ ↦ (γ, z)] ([elv_coerce]).

    Original over CoeMap and IntervalGlue, following Orton and Pitts,
    "Axioms for modelling cubical type theory in a topos", LMCS 14(4:23)
    (2018), arXiv 1712.04864v4, Theorem 7.4, page 25: "[coerce(P, ρ) ≜
    fst(pathToEquiv(P, ρ))]", which unfolds to "[coerce (P, ρ) x a = ρ 0
    ⟨x, id⟩ ⊥ elim∅ a]", the composite in [P] from [0] along the path
    [⟨x, id⟩] with the empty tube, here [CoeMap.coe_map] along
    [int_line].

    Contents:
    1. The line [γ ↦ (γ, z)]
    2. Coercion along it
    3. Coercion along [P]

    Layer: TypeTheory.
    Dependencies: CoeMap, LineEnds, IntervalGlue, IntervalSides, KanCase,
    IntervalCof, CpshMapJoin, GlueEquivStr, PresheafGlueAction,
    PresheafPartialMap, KanPiApp, KanCoe, KanStructure, KanFamily,
    CubeCofibration, CartesianCube, PresheafPiData, PresheafTypes;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import PresheafTypes PresheafPiData CartesianCube CubeCofibration
  KanFamily KanStructure KanCoe KanPiApp PresheafPartialMap PresheafGlueAction GlueEquivStr
  CpshMapJoin IntervalCof KanCase IntervalSides IntervalGlue LineEnds CoeMap.

Section UaCoerce.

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
  Local Notation sub := (psh_ty_mor U El cart_cube).
  Local Notation line_ty := (line_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation line_kan := (line_kan U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation line_ty_end := (line_ty_end U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc
    El_idc).

  (** The statements bind [Γ], [A], [B] and [w] themselves: with them
      a section [Context], each mention of [line_ty A B w] took about 75
      s to elaborate (pitfalls, "Universes"). *)

  (** * 1. The line [γ ↦ (γ, z)] *)

  (** [γ ↦ (γ wk, z)], [z] the fresh name. *)
  Definition int_line_at (Γ : Psh) (n : nat) (γ : Γ (cube n)) : ctx_int Γ (cube (S n))
    := (@fmor _ _ Γ (cube n) (cube (S n)) (cube_wk n) γ, fun _ => dim_last n).

  Lemma int_line_natural (Γ : Psh) (k n : nat) (h : hom (cube k) (cube n)) (γ : Γ (cube n))
    : int_line_at Γ k (@fmor _ _ Γ (cube n) (cube k) h γ)
      = @fmor _ _ (ctx_int Γ) (cube (S n)) (cube (S k)) (cube_lift h) (int_line_at Γ n γ).
  Proof.
    apply path_prod; [|reflexivity]. cbn.
    refine ((ap10 (fmor_comp Γ _ _) γ)^ @ _ @ ap10 (fmor_comp Γ _ _) γ).
    exact (ap (fun g => fmor Γ g γ) (cube_lift_wk h)^).
  Qed.

  Definition int_line (Γ : Psh) : CtxLine Γ (ctx_int Γ)
    := Build_CtxLine (int_line_at Γ) (int_line_natural Γ).

  Example int_line_value (Γ : Psh) (n : nat) (γ : Γ (cube n))
    : cl_at (int_line Γ) n γ
      = (@fmor _ _ Γ (cube n) (cube (S n)) (cube_wk n) γ, fun _ => dim_last n)
    := idpath.

  (** Its end [e] is [⟨id, e⟩]. *)
  Lemma int_line_end (Γ : Psh) (e : Bool) : cl_end (int_line Γ) (de_const Γ e) = ctx_end Γ e.
  Proof.
    apply path_nattrans; intro c. apply path_forall; intro γ.
    apply path_prod; [|reflexivity]. cbn.
    refine ((ap10 (fmor_comp Γ _ _) γ)^ @ _ @ ap10 (fmor_id Γ _) γ).
    exact (ap (fun g => fmor Γ g γ) (dim_inst_wk _ _)).
  Qed.

  (** * 2. Coercion along it *)

  (** Coercion along any Kan type over [Γ × I], from the end [0] to [1]. *)
  Definition int_coe {Γ : Psh} (P : CodePsh U El (elements (ctx_int Γ))) (K : KanStr P)
    : CpshMap U El (sub (ctx_end Γ false) P) (sub (ctx_end Γ true) P)
    := cpshmap_transport U El (ap (fun σ => sub σ P) (int_line_end Γ false))
         (ap (fun σ => sub σ P) (int_line_end Γ true))
         (coe_map (int_line Γ) K (de_const Γ false) (de_const Γ true)).

  (** Its value at [a] over [γ] is the coercion of [a] along [(γ, z)]. *)
  Lemma elv_int_coe {Γ : Psh} (P : CodePsh U El (elements (ctx_int Γ))) (K : KanStr P)
    (n : nat) (γ : Γ (cube n)) (a : El (cpsh_ob P (cube n; ctx_end Γ false (cube n) γ)))
    (u : El (cpsh_ob P (cube n; cl_end_at (int_line Γ) (de_const Γ false) n γ)))
    (eu : elv a = elv u)
    : elv ((int_coe P K).1 (cube n; γ) a)
      = elv (kan_coe K (genel_point (int_line_at Γ n γ)) (isnaturalel_point _) (inr false) u
               (inr true)).
  Proof.
    exact (elv_cpshmap_transport U El (X := cl_ty (int_line Γ) P (de_const Γ false))
             (X' := sub (ctx_end Γ false) P) _ _ _ (cube n; γ) a u eu).
  Qed.

  (** * 3. Coercion along [P] *)

  (** [coerce : A → B], coercion along [P] from [0] to [1]. *)
  Definition coerce {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A) (β : KanStr B)
    (w : CpshMap U El A B) (E : EquivStr w) : CpshMap U El A B
    := cpshmap_transport U El (line_ty_end A B w false) (line_ty_end A B w true)
         (int_coe (line_ty A B w) (line_kan A B α β w E)).

  Example coerce_value {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A)
    (β : KanStr B) (w : CpshMap U El A B) (E : EquivStr w)
    : coerce A B α β w E
      = cpshmap_transport U El (line_ty_end A B w false) (line_ty_end A B w true)
          (int_coe (line_ty A B w) (line_kan A B α β w E))
    := idpath.

  (** Its value at [a] over [γ] is the coercion of [a] in [P] along
      [(γ, z)]. *)
  Theorem elv_coerce {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A)
    (β : KanStr B) (w : CpshMap U El A B) (E : EquivStr w) (n : nat) (γ : Γ (cube n))
    (a : El (cpsh_ob A (cube n; γ)))
    (u : El (cpsh_ob (line_ty A B w) (cube n; cl_end_at (int_line Γ) (de_const Γ false) n γ)))
    (eu : elv a = elv u)
    : elv ((coerce A B α β w E).1 (cube n; γ) a)
      = elv (kan_coe (line_kan A B α β w E) (genel_point (int_line_at Γ n γ))
               (isnaturalel_point _) (inr false) u (inr true)).
  Proof.
    refine (elv_cpshmap_transport U El (X := sub (ctx_end Γ false) (line_ty A B w)) (X' := A)
              _ _ _ (cube n; γ) a
              (transport (fun Z : CodePsh U El (elements Γ) => El (cpsh_ob Z (cube n; γ)))
                 (line_ty_end A B w false)^ a)
              (elv_transport_ty U El _ _ a)^ @ _).
    refine (elv_int_coe _ _ n γ _ u _).
    exact (elv_transport_ty U El (line_ty_end A B w false)^ (cube n; γ) a @ eu).
  Qed.

End UaCoerce.
