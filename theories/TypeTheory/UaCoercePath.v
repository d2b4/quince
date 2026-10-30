(** [coerce] is path equal to [w]. For small types [A], [B] over [Γ]
    with Kan structures, a map [w : A → B] and an equivalence structure
    [E] on it, [ua_htpy] is a natural map [A → B] over [Γ × I], a path
    of maps from [w] ([ua_htpy_start]) to [UaCoerce.coerce]
    ([ua_htpy_end]). At [(γ, i)] it is [unglue] after coercion in [P]
    from [0] to [i] along [(γ, z)]: at [i = 0] the coercion is the
    identity and [unglue] is [w]; at [i = 1] the coercion is [coerce]'s
    and [unglue] is the identity, both by the strictness of Glue.

    Original over UaCoerce, CoeMap and GlueUnglueNat, following Orton
    and Pitts, "Axioms for modelling cubical type theory in a topos",
    LMCS 14(4:23) (2018), arXiv 1712.04864v4, Theorem 7.4, page 25:
    "Given [Γ : U], [(A, α), (B, β) : Fib Γ], [f : (x : Γ) → A x → B x]
    and [eq : Equiv f], there exists a path [f ∼ coerce(equivToPath f
    e)]". Their proof computes [coerce] through the composite in Glue
    and fills the two compositions it finds; here the path is [unglue]
    of the coercion's filler, and the Glue composite is not unfolded.

    Contents:
    1. The line [(γ, i) ↦ (γ, z)] and the end [i]
    2. Coercion from [0] to [i]
    3. The path from [w] to [coerce]

    Layer: TypeTheory.
    Dependencies: UaCoerce, CoeMap, LineEnds, IntervalGlue,
    IntervalSidesMap, IntervalSides, KanCase, IntervalCof, CpshMapJoin,
    GlueEquivStr, GlueUnglueNat, PresheafGlueFibre, PresheafGlueAction,
    PresheafPartialMap, KanPiApp, KanCoe, KanStructure, KanFamily,
    CubicalSet, CubeCofibration, CartesianCube, PresheafPiData,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda, RelativeKleisli;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafPiData CartesianCube CubeCofibration
  CubicalSet KanFamily KanStructure KanCoe KanPiApp PresheafPartialMap PresheafGlueAction
  PresheafGlueFibre GlueUnglueNat GlueEquivStr CpshMapJoin IntervalCof KanCase IntervalSides
  IntervalSidesMap IntervalGlue LineEnds CoeMap UaCoerce.

Section UaCoercePath.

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
  Local Notation ungl := (unglue_map (pshpic := pshpic) (El_pshpic := El_pshpic) (sigc := sigc)
    (El_sigc := El_sigc) (idc := idc) (El_idc := El_idc)).
  Local Notation line_kan := (line_kan U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation line_ty_end := (line_ty_end U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc
    El_idc).
  Local Notation coerce := (coerce U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation I := (cube_interval : Psh).
  Local Notation pr1 Γ := (presheaf_pr1 cart_cube Γ I).

  (** Every statement binds [Γ], [A], [B] and [w] itself, as in
      UaCoerce (pitfalls, "Universes"). *)

  (** * 1. The line [(γ, i) ↦ (γ, z)] and the end [i] *)

  (** [(γ, i) ↦ i]. *)
  Definition int_end (Γ : Psh) : DimEnd (ctx_int Γ).
  Proof.
    snapply (Build_DimEnd (Γ := ctx_int Γ) (fun n (z : ctx_int Γ (cube n)) => int_val (snd z))).
    intros k n h z. reflexivity.
  Defined. (* data: the end [i] is read by [coe_map] *)

  Example int_end_at (Γ : Psh) (n : nat) (γ : Γ (cube n)) (e : Bool)
    : de_at (int_end Γ) n (ctx_end Γ e (cube n) γ) = inr e
    := idpath.

  (** [(γ, i) ↦ (γ wk, z)], [UaCoerce.int_line] after the projection. *)
  Definition int_line_pr1 (Γ : Psh) : CtxLine (ctx_int Γ) (ctx_int Γ)
    := Build_CtxLine (Γ := ctx_int Γ) (Δ := ctx_int Γ)
         (fun n (z : ctx_int Γ (cube n)) => int_line_at Γ n (fst z))
         (fun k n h (z : ctx_int Γ (cube n)) => int_line_natural Γ k n h (fst z)).

  Example int_line_pr1_value (Γ : Psh) (n : nat) (z : ctx_int Γ (cube n))
    : cl_at (int_line_pr1 Γ) n z = int_line_at Γ n (fst z)
    := idpath.

  (** Its end [0] is [(γ, i) ↦ (γ, 0)]. *)
  Lemma int_line_pr1_start (Γ : Psh)
    : cl_end (int_line_pr1 Γ) (de_const (ctx_int Γ) false)
      = nattrans_comp (pr1 Γ) (ctx_end Γ false).
  Proof.
    apply path_nattrans; intro c. apply path_forall; intros [γ i].
    apply path_prod; [|reflexivity]. cbn.
    refine ((ap10 (fmor_comp Γ _ _) γ)^ @ _ @ ap10 (fmor_id Γ _) γ).
    exact (ap (fun g => fmor Γ g γ) (dim_inst_wk _ _)).
  Qed.

  (** Its end [i] is the identity. *)
  Lemma int_line_pr1_end (Γ : Psh)
    : cl_end (int_line_pr1 Γ) (int_end Γ) = nattrans_id (ctx_int Γ).
  Proof.
    apply path_nattrans; intro c. apply path_forall; intros [γ i].
    apply path_prod; cbn.
    - refine ((ap10 (fmor_comp Γ _ _) γ)^ @ _ @ ap10 (fmor_id Γ _) γ).
      exact (ap (fun g => fmor Γ g γ) (dim_inst_wk _ _)).
    - apply path_forall; intros [[]|[]]. reflexivity.
  Qed.

  (** * 2. Coercion from [0] to [i] *)

  (** [unglue] on [P] is [w] at the end [0] and the identity at [1]. *)
  Example unglue_end_false {Γ : Psh} (A B : CodePsh U El (elements Γ)) (w : CpshMap U El A B)
    (c : cart_cube) (γ : Γ c) (u : El (cpsh_ob A (c; γ)))
    : (ungl (sides_map_partial U El cofc El_cofc A B w)).1 (c; ctx_end Γ false c γ) u
      = w.1 (c; γ) u
    := idpath.

  Example unglue_end_true {Γ : Psh} (A B : CodePsh U El (elements Γ)) (w : CpshMap U El A B)
    (c : cart_cube) (γ : Γ c) (u : El (cpsh_ob B (c; γ)))
    : (ungl (sides_map_partial U El cofc El_cofc A B w)).1 (c; ctx_end Γ true c γ) u = u
    := idpath.

  (** [g ∘ f] for natural maps. *)
  Definition cpshmap_then {D : PreCategory} {X Y Z : CodePsh U El D} (f : CpshMap U El X Y)
    (g : CpshMap U El Y Z) : CpshMap U El X Z
    := (fun a u => g.1 a (f.1 a u); fun a b h u => ap (g.1 b) (f.2 a b h u) @ g.2 a b h (f.1 a u)).

  Example cpshmap_then_value {D : PreCategory} {X Y Z : CodePsh U El D} (f : CpshMap U El X Y)
    (g : CpshMap U El Y Z) (a : D) (u : El (cpsh_ob X a))
    : (cpshmap_then f g).1 a u = g.1 a (f.1 a u)
    := idpath.

  (** [coe^{0→i}] along any Kan type [Q] over [Γ × I], into [Q]. *)
  Definition coe_from0 {Γ : Psh} (P : CodePsh U El (elements (ctx_int Γ))) (K : KanStr P)
    : CpshMap U El (cl_ty (int_line_pr1 Γ) P (de_const (ctx_int Γ) false)) P
    := cpshmap_transport U El idpath
         (ap (fun σ => sub σ P) (int_line_pr1_end Γ) @ ty_subst_id (psh_ty U El cart_cube) P)
         (coe_map (int_line_pr1 Γ) K (de_const (ctx_int Γ) false) (int_end Γ)).

  (** At the end [0], [P] along [(γ, i) ↦ (γ, 0)] is [A] along [pr1]. *)
  Definition coe_start_ty {Γ : Psh} (A B : CodePsh U El (elements Γ)) (w : CpshMap U El A B)
    : cl_ty (int_line_pr1 Γ) (line_ty A B w) (de_const (ctx_int Γ) false) = sub (pr1 Γ) A
    := ap (fun σ => sub σ (line_ty A B w)) (int_line_pr1_start Γ)
       @ ty_subst_comp (psh_ty U El cart_cube) _ _ (line_ty A B w)
       @ ap (sub (pr1 Γ)) (line_ty_end A B w false).

  (** * 3. The path from [w] to [coerce] *)

  (** [(γ, i) ↦ unglue ∘ coe^{0→i}], a natural map [A → B] over [Γ ×
      I]. *)
  Definition ua_htpy {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A) (β : KanStr B)
    (w : CpshMap U El A B) (E : EquivStr w)
    : CpshMap U El (sub (pr1 Γ) A) (sub (pr1 Γ) B)
    := cpshmap_transport U El (coe_start_ty A B w) idpath
         (cpshmap_then (coe_from0 (line_ty A B w) (line_kan A B α β w E))
            (ungl (sides_map_partial U El cofc El_cofc A B w))).

  Example ua_htpy_value {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A)
    (β : KanStr B) (w : CpshMap U El A B) (E : EquivStr w)
    : ua_htpy A B α β w E
      = cpshmap_transport U El (coe_start_ty A B w) idpath
          (cpshmap_then (coe_from0 (line_ty A B w) (line_kan A B α β w E))
             (ungl (sides_map_partial U El cofc El_cofc A B w)))
    := idpath.

  (** At [0] it is [w]. *)
  Theorem ua_htpy_start {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A)
    (β : KanStr B) (w : CpshMap U El A B) (E : EquivStr w) (n : nat) (γ : Γ (cube n))
    (a : El (cpsh_ob A (cube n; γ)))
    : (ua_htpy A B α β w E).1 (cube n; ctx_end Γ false (cube n) γ) a = w.1 (cube n; γ) a.
  Proof.
    apply elv_inj.
    pose (u := transport (fun Z : CodePsh U El (elements (ctx_int Γ))
                            => El (cpsh_ob Z (cube n; ctx_end Γ false (cube n) γ)))
                 (coe_start_ty A B w)^ a).
    refine (elv_cpshmap_transport U El (D := elements (ctx_int Γ))
              (X := cl_ty (int_line_pr1 Γ) (line_ty A B w) (de_const (ctx_int Γ) false))
              (X' := sub (pr1 Γ) A) _ _ _ (cube n; ctx_end Γ false (cube n) γ) a u
              (elv_transport_ty U El (coe_start_ty A B w)^ (cube n; ctx_end Γ false (cube n) γ) a)^
            @ _).
    apply (ap elv). apply (ap (w.1 (cube n; γ))). apply elv_inj. unfold coe_from0.
    refine (elv_cpshmap_transport U El (D := elements (ctx_int Γ))
              (X := cl_ty (int_line_pr1 Γ) (line_ty A B w) (de_const (ctx_int Γ) false))
              (X' := cl_ty (int_line_pr1 Γ) (line_ty A B w) (de_const (ctx_int Γ) false))
              (Y := cl_ty (int_line_pr1 Γ) (line_ty A B w) (int_end Γ)) (Y' := line_ty A B w)
              _ _ _ (cube n; ctx_end Γ false (cube n) γ) u u idpath @ _).
    rewrite (coe_map_value (int_line_pr1 Γ) (line_kan A B α β w E) (de_const (ctx_int Γ) false)
               (int_end Γ) n (ctx_end Γ false (cube n) γ) u).
    unfold kan_coe.
    pose proof (kan_coe_fill_end (line_kan A B α β w E)
                  (genel_point (cl_at (int_line_pr1 Γ) n (ctx_end Γ false (cube n) γ)))
                  (isnaturalel_point _)
                  (de_at (de_const (ctx_int Γ) false) n (ctx_end Γ false (cube n) γ)) u 1) as q.
    pose proof (elv_transport_ty U El (coe_start_ty A B w)^ (cube n; ctx_end Γ false (cube n) γ) a)
      as r.
    exact (ap (@elv U El _) q @ r).
  Qed.

  (** At [1] it is [coerce]. *)
  Theorem ua_htpy_end {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A)
    (β : KanStr B) (w : CpshMap U El A B) (E : EquivStr w) (n : nat) (γ : Γ (cube n))
    (a : El (cpsh_ob A (cube n; γ)))
    : (ua_htpy A B α β w E).1 (cube n; ctx_end Γ true (cube n) γ) a
      = (coerce A B α β w E).1 (cube n; γ) a.
  Proof.
    apply elv_inj.
    pose (u := transport (fun Z : CodePsh U El (elements (ctx_int Γ))
                            => El (cpsh_ob Z (cube n; ctx_end Γ true (cube n) γ)))
                 (coe_start_ty A B w)^ a).
    refine (elv_cpshmap_transport U El (D := elements (ctx_int Γ))
              (X := cl_ty (int_line_pr1 Γ) (line_ty A B w) (de_const (ctx_int Γ) false))
              (X' := sub (pr1 Γ) A) _ _ _ (cube n; ctx_end Γ true (cube n) γ) a u
              (elv_transport_ty U El (coe_start_ty A B w)^ (cube n; ctx_end Γ true (cube n) γ) a)^
            @ _).
    unfold cpshmap_then, coe_from0.
    refine (elv_cpshmap_transport U El (D := elements (ctx_int Γ))
              (X := cl_ty (int_line_pr1 Γ) (line_ty A B w) (de_const (ctx_int Γ) false))
              (X' := cl_ty (int_line_pr1 Γ) (line_ty A B w) (de_const (ctx_int Γ) false))
              (Y := cl_ty (int_line_pr1 Γ) (line_ty A B w) (int_end Γ)) (Y' := line_ty A B w)
              _ _ _ (cube n; ctx_end Γ true (cube n) γ) u u idpath @ _).
    refine (_ @ (elv_coerce U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                   A B α β w E n γ a u
                   (elv_transport_ty U El (coe_start_ty A B w)^ (cube n; ctx_end Γ true (cube n) γ)
                      a)^)^).
    reflexivity.
  Qed.

  (** [ua_htpy] as a path from [w] to [coerce]. *)
  Corollary ua_htpy_ends {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A)
    (β : KanStr B) (w : CpshMap U El A B) (E : EquivStr w)
    : (forall (n : nat) (γ : Γ (cube n)) (a : El (cpsh_ob A (cube n; γ))),
          (ua_htpy A B α β w E).1 (cube n; ctx_end Γ false (cube n) γ) a = w.1 (cube n; γ) a)
      * (forall (n : nat) (γ : Γ (cube n)) (a : El (cpsh_ob A (cube n; γ))),
          (ua_htpy A B α β w E).1 (cube n; ctx_end Γ true (cube n) γ) a
          = (coerce A B α β w E).1 (cube n; γ) a).
  Proof. exact (ua_htpy_start A B α β w E, ua_htpy_end A B α β w E). Qed.

End UaCoercePath.
