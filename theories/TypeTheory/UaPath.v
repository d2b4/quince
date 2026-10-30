(** Univalence for the Glue line (Orton and Pitts's Theorem 7.4) in the
    model's path types: over [Γ.A], the term of the path type of [B] from
    [w a] to [coerce a] whose line at [(γ, a)] is [UaCoercePath.ua_htpy]
    along [(γ wk, z)] at [a] weakened. Section 1 turns any natural map
    [H : A → B] over [Γ × I] into a path from its end [0] to its end
    [1]; section 2 applies it to [ua_htpy].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 7.4, page 25: given an equivalence [f] "there exists a path
    f ∼ coerce(equivToPath f e)". Their path is in the function type,
    from a path [f x a ∼ coerce (P, ρ) x a] at each point by function
    extensionality; here the path type over [Γ.A] is that pointwise
    path, and the line is [unglue] after coercion from [0] to [i], not
    their two trivial compositions ([UaCoercePath]).

    Contents:
    1. A natural map over [Γ × I] as a path
    2. The path from [w] to [coerce]

    Layer: TypeTheory.
    Dependencies: UaCoercePath, UaCoerce, PresheafPath, PresheafPartialMap,
    GlueEquivStr, IntervalCof, PresheafCwF, PresheafPiData, PresheafTerms,
    PresheafTypes, CubeCofibration, CubicalSet, CartesianCube, KanStructure;
    Categories Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import PresheafTypes PresheafTerms PresheafCwF PresheafPiData
  CartesianCube CubicalSet CubeCofibration KanStructure PresheafPartialMap PresheafPath
  GlueEquivStr IntervalCof UaCoerce UaCoercePath.

Section UaPath.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (pathc : forall u0 u1 : U, (El u1 -> El u0) -> (El u1 -> El u0) -> El u0 -> El u0 -> U)
    (El_pathc : forall (u0 u1 : U) (f0 f1 : El u1 -> El u0) (a0 a1 : El u0),
        El (pathc u0 u1 f0 f1 a0 a1) <~> {p : El u1 & (f0 p = a0) * (f1 p = a1)}).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation sub := (psh_ty_mor U El cart_cube).
  Local Notation I := (cube_interval : Psh).
  Local Notation pr1 Γ := (presheaf_pr1 cart_cube Γ I).
  Local Notation ext := (psh_ext U El cart_cube).
  Local Notation p Γ A := (psh_p U El cart_cube Γ A).

  (** * 1. A natural map over [Γ × I] as a path *)

  (** [w] at the variable of [Γ.A], a term of [B[p]]. *)
  Definition map_tm {Γ : Psh} {A B : CodePsh U El (elements Γ)} (w : CpshMap U El A B)
    : PshTm U El cart_cube (ext Γ A) (sub (p Γ A) B)
    := pshtm_map U El (cpshmap_pre U El (elements_on_nattrans (p Γ A)) w)
         (psh_q U El cart_cube Γ A).

  Example map_tm_value {Γ : Psh} {A B : CodePsh U El (elements Γ)} (w : CpshMap U El A B)
    (c : cart_cube) (γ : Γ c) (a : El (cpsh_ob A (c; γ)))
    : (map_tm w).1 (c; (γ; a)) = w.1 (c; γ) a
    := idpath.

  (** The weakening [e → line_el e]. *)
  Definition line_wk {Γ : Psh} (e : elements Γ) : hom e (line_el e)
    := (cube_wk (rkl_ob e.1); idpath).

  Example line_wk_arrow {Γ : Psh} (e : elements Γ) : (line_wk e).1 = cube_wk (rkl_ob e.1)
    := idpath.

  (** The point [(γ wk, z)] of [Γ × I] over [line_el e]. *)
  Definition int_line_el {Γ : Psh} (e : elements Γ) : elements (ctx_int Γ)
    := ((line_el e).1; ((line_el e).2, fun _ => dim_last (rkl_ob e.1))).

  Example int_line_el_value {Γ : Psh} (n : nat) (γ : Γ (cube n))
    : int_line_el (cube n; γ) = (cube (S n); int_line_at Γ n γ)
    := idpath.

  (** The end [b] of the line, [(γ wk, z) → (γ, b)]. *)
  Definition int_line_el_end {Γ : Psh} (e : elements Γ) (b : Bool)
    : hom (int_line_el e) (e.1; ctx_end Γ b e.1 e.2).
  Proof.
    exists (line_end e b).1. apply path_prod; [exact (line_el_inst e (inr b)) | reflexivity].
  Defined. (* data: its arrow is read by [int_line_el_end_arrow] *)

  Example int_line_el_end_arrow {Γ : Psh} (e : elements Γ) (b : Bool)
    : (int_line_el_end e b).1 = dim_inst (rkl_ob e.1) (inr b)
    := idpath.

  (** The line of [H] at [(e, a)]: [H] at [(γ wk, z)] applied to [a] weakened. *)
  Definition htpy_line {Γ : Psh} {A B : CodePsh U El (elements Γ)}
    (Hm : CpshMap U El (sub (pr1 Γ) A) (sub (pr1 Γ) B)) (e : elements Γ) (a : El (cpsh_ob A e))
    : El (cpsh_ob B (line_el e))
    := Hm.1 (int_line_el e) (cpsh_mor A (line_wk e) a).

  Example htpy_line_value {Γ : Psh} {A B : CodePsh U El (elements Γ)}
    (Hm : CpshMap U El (sub (pr1 Γ) A) (sub (pr1 Γ) B)) (n : nat) (γ : Γ (cube n))
    (a : El (cpsh_ob A (cube n; γ)))
    : htpy_line Hm (cube n; γ) a
      = Hm.1 (cube (S n); int_line_at Γ n γ) (cpsh_mor A (line_wk (cube n; γ)) a)
    := idpath.

  Lemma htpy_line_end {Γ : Psh} {A B : CodePsh U El (elements Γ)}
    (Hm : CpshMap U El (sub (pr1 Γ) A) (sub (pr1 Γ) B)) (e : elements Γ) (a : El (cpsh_ob A e))
    (b : Bool)
    : cpsh_mor B (line_end e b) (htpy_line Hm e a) = Hm.1 (e.1; ctx_end Γ b e.1 e.2) a.
  Proof.
    unfold htpy_line.
    refine (_ @ (Hm.2 _ _ (int_line_el_end e b) (cpsh_mor A (line_wk e) a))^ @ _).
    - exact (cpsh_mor_arrow B (line_end e b)
               (fmor (elements_on_nattrans (pr1 Γ)) (int_line_el_end e b)) idpath _).
    - apply ap. refine ((cpsh_comp A (line_wk e) _ a)^ @ _ @ cpsh_id A e a).
      apply cpsh_mor_arrow. exact (dim_inst_wk _ _).
  Qed.

  (** [k] extended by the direction of the line, in [Γ × I]. *)
  Definition int_line_el_mor {Γ : Psh} {e e' : elements Γ} (k : hom e e')
    : hom (int_line_el e) (int_line_el e')
    := ((line_el_mor k).1; path_prod' (line_el_mor k).2 idpath).

  Example int_line_el_mor_arrow {Γ : Psh} {e e' : elements Γ} (k : hom e e')
    : (int_line_el_mor k).1 = cube_lift k.1
    := idpath.

  Lemma htpy_line_mor {Γ : Psh} {A B : CodePsh U El (elements Γ)}
    (Hm : CpshMap U El (sub (pr1 Γ) A) (sub (pr1 Γ) B)) {e e' : elements Γ} (k : hom e e')
    (a : El (cpsh_ob A e))
    : cpsh_mor B (line_el_mor k) (htpy_line Hm e a) = htpy_line Hm e' (cpsh_mor A k a).
  Proof.
    unfold htpy_line.
    refine (_ @ (Hm.2 _ _ (int_line_el_mor k) (cpsh_mor A (line_wk e) a))^ @ _).
    - exact (cpsh_mor_arrow B (line_el_mor k)
               (fmor (elements_on_nattrans (pr1 Γ)) (int_line_el_mor k)) idpath _).
    - apply ap. refine ((cpsh_comp A (line_wk e) _ a)^ @ _ @ cpsh_comp A k (line_wk e') a).
      apply cpsh_mor_arrow. exact (cube_lift_wk k.1).
  Qed.

  (** [H] as a path from [f] to [g], when [H] is [f] at [0] and [g] at
      [1]. *)
  Definition htpy_path {Γ : Psh} {A B : CodePsh U El (elements Γ)}
    (Hm : CpshMap U El (sub (pr1 Γ) A) (sub (pr1 Γ) B)) (f g : CpshMap U El A B)
    (h0 : forall (e : elements Γ) (a : El (cpsh_ob A e)),
        Hm.1 (e.1; ctx_end Γ false e.1 e.2) a = f.1 e a)
    (h1 : forall (e : elements Γ) (a : El (cpsh_ob A e)),
        Hm.1 (e.1; ctx_end Γ true e.1 e.2) a = g.1 e a)
    : PshTm U El cart_cube (ext Γ A) (psh_path_ty pathc El_pathc B (p Γ A) (map_tm f) (map_tm g)).
  Proof.
    snapply exist.
    - intros [c [γ a]]. apply (El_path_code El_pathc B (c; γ) _ _)^-1.
      exact (htpy_line Hm (c; γ) a;
             (htpy_line_end Hm (c; γ) a false @ h0 (c; γ) a,
              htpy_line_end Hm (c; γ) a true @ h1 (c; γ) a)).
    - intros [c [γ a]] [c' [γ' a']] k.
      refine (ap (El_path_code El_pathc B _ _ _)^-1 _). apply path_path_fib.
      refine (ap (fun P => cpsh_mor B (line_el_mor (fmor (elements_on_nattrans (p Γ A)) k)) P.1)
                (eisretr _ _) @ _).
      refine (htpy_line_mor Hm _ a @ _).
      exact (ap (htpy_line Hm (c'; γ')) ((psh_q U El cart_cube Γ A).2 _ _ k)).
  Defined. (* data: the path's line is read by [htpy_path_line] *)

  Example htpy_path_value {Γ : Psh} {A B : CodePsh U El (elements Γ)}
    (Hm : CpshMap U El (sub (pr1 Γ) A) (sub (pr1 Γ) B)) (f g : CpshMap U El A B)
    (h0 : forall (e : elements Γ) (a : El (cpsh_ob A e)),
        Hm.1 (e.1; ctx_end Γ false e.1 e.2) a = f.1 e a)
    (h1 : forall (e : elements Γ) (a : El (cpsh_ob A e)),
        Hm.1 (e.1; ctx_end Γ true e.1 e.2) a = g.1 e a)
    (c : cart_cube) (γ : Γ c) (a : El (cpsh_ob A (c; γ)))
    : (htpy_path Hm f g h0 h1).1 (c; (γ; a))
      = (El_path_code El_pathc B (c; γ) _ _)^-1
          (htpy_line Hm (c; γ) a;
           (htpy_line_end Hm (c; γ) a false @ h0 (c; γ) a,
            htpy_line_end Hm (c; γ) a true @ h1 (c; γ) a))
    := idpath.

  (** Its line at [(γ, a)] is [htpy_line]. *)
  Lemma htpy_path_line {Γ : Psh} {A B : CodePsh U El (elements Γ)}
    (Hm : CpshMap U El (sub (pr1 Γ) A) (sub (pr1 Γ) B)) (f g : CpshMap U El A B)
    (h0 : forall (e : elements Γ) (a : El (cpsh_ob A e)),
        Hm.1 (e.1; ctx_end Γ false e.1 e.2) a = f.1 e a)
    (h1 : forall (e : elements Γ) (a : El (cpsh_ob A e)),
        Hm.1 (e.1; ctx_end Γ true e.1 e.2) a = g.1 e a)
    (c : cart_cube) (γ : Γ c) (a : El (cpsh_ob A (c; γ)))
    : (El_path_code El_pathc B (c; γ) _ _ ((htpy_path Hm f g h0 h1).1 (c; (γ; a)))).1
      = htpy_line Hm (c; γ) a.
  Proof. exact (ap (fun P => P.1) (eisretr _ _)). Qed.

  (** * 2. The path from [w] to [coerce] *)

  Context (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U El cart_cube (yoneda_obj cart_cube I) -> U)
    (El_pshpic : forall (I : cart_cube) (W : PiData U El cart_cube (yoneda_obj cart_cube I)),
        El (pshpic I W) <~> PiTm U El cart_cube W)
    (sigc : forall u : U, (El u -> U) -> U)
    (El_sigc : forall (u : U) (b : El u -> U), El (sigc u b) <~> {x : El u & El (b x)})
    (idc : forall u : U, El u -> El u -> U)
    (El_idc : forall (u : U) (x y : El u), El (idc u x y) <~> x = y).

  Local Notation coerce := (coerce U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation ua_htpy := (ua_htpy U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).

  (** Theorem 7.4: over [Γ.A], a path from [w a] to [coerce a] in [B],
      whose line is [ua_htpy]. *)
  Definition ua_path {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A) (β : KanStr B)
    (w : CpshMap U El A B) (E : EquivStr w)
    : PshTm U El cart_cube (ext Γ A)
        (psh_path_ty pathc El_pathc B (p Γ A) (map_tm w) (map_tm (coerce A B α β w E)))
    := htpy_path (ua_htpy A B α β w E) w (coerce A B α β w E)
         (fun e a => ua_htpy_start U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                       A B α β w E (rkl_ob e.1) e.2 a)
         (fun e a => ua_htpy_end U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                       A B α β w E (rkl_ob e.1) e.2 a).

  Example ua_path_at {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A)
    (β : KanStr B) (w : CpshMap U El A B) (E : EquivStr w) (c : cart_cube) (γ : Γ c)
    (a : El (cpsh_ob A (c; γ)))
    : (ua_path A B α β w E).1 (c; (γ; a))
      = (htpy_path (ua_htpy A B α β w E) w (coerce A B α β w E) _ _).1 (c; (γ; a))
    := idpath.

  (** Its line at [(γ, a)] is [ua_htpy] at [(γ wk, z)], at [a] weakened. *)
  Theorem ua_path_line {Γ : Psh} (A B : CodePsh U El (elements Γ)) (α : KanStr A)
    (β : KanStr B) (w : CpshMap U El A B) (E : EquivStr w) (n : nat) (γ : Γ (cube n))
    (a : El (cpsh_ob A (cube n; γ)))
    : (El_path_code El_pathc B (cube n; γ) _ _ ((ua_path A B α β w E).1 (cube n; (γ; a)))).1
      = (ua_htpy A B α β w E).1 (cube (S n); int_line_at Γ n γ)
          (cpsh_mor A (line_wk (cube n; γ)) a).
  Proof. exact (htpy_path_line _ _ _ _ _ (cube n) γ a). Qed.

End UaPath.
