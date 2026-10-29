(** Semantic Glue at each element, in the presheaf model over the
    Cartesian cubes. The Glue fibre at [ρ] is chosen by [if] on [φρ = 1]:
    [T]'s code where [φ] holds, and otherwise a code for the glued pairs
    [(t, a)] of a partial element [t] of [T] and an element [a] of [A] with
    [app(wρ, t) = aι], given codes [sigc] for Σ-types and [idc] for
    identity types. [glue] and [unglue] act at each element. So
    [Glue(1, T, A, w) = T] at each element by computation, and
    [unglue(glue(t, a)) = a].

    Original over PresheafPartialMap and PresheafCofType, following Cohen,
    Coquand, Huber and Mörtberg, "Cubical type theory: a constructive
    interpretation of the univalence axiom", TYPES 2015, arXiv
    1611.02108v1, section 8.2, "Semantic glueing", Definition 15 and
    equations (3), p. 20: [u ∈ Glue(φ, T, A, w)ρ] iff [u ∈ Tρ] and
    [φρ = 1], or [u = glue(φρ, t, a)] and [φρ ≠ 1], with
    [app(wρ, t) = aι]; [glue(1, t, a) = t_id]; [Glue(1, T, A, w) = T];
    [unglue(φ, w)(ρ, glue(φ, t, a)) = a]. The action of the fibres along
    maps, which makes Glue a type, is not yet given.

    Layer: TypeTheory.
    Dependencies: CwF, PresheafTypes, PresheafCwF, PresheafPiData,
    PresheafPi, KanPiApp, CartesianCube, CubeSieve, PresheafCofType,
    PresheafPartialMap; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData PresheafPi
  CartesianCube CubeSieve KanPiApp PresheafCofType PresheafPartialMap.

Section GlueFibre.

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
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation CofTy := (psh_cof_ty U El cofc El_cofc).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_eval := (partial_eval U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_map_at := (partial_map_at U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_of_el := (partial_of_el U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_eval_map := (partial_eval_map U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_eval_of_el := (partial_eval_of_el U El cofc El_cofc pshpic El_pshpic).

  (** The code of Cohen et al.'s [glue(φρ, t, a)]: a partial element [t] of [T], an
      element [a] of [A], and [app(wρ, t) = aι]. *)
  Definition glue_pairs {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) : U
    := sigc (cpsh_ob (PartTy φ T) a)
         (fun t => sigc (cpsh_ob A a)
                     (fun y => idc _ (partial_map_at w a t) (partial_of_el φ a y))).

  (** The fibre chosen by [if] on [φρ = 1]. *)
  Definition glue_code_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b : Bool) : cof_at φ a = b -> U
    := match b with
       | true => fun e => cpsh_ob T (a.1; (a.2; (El_cofc _)^-1 e))
       | false => fun _ => glue_pairs w a
       end.

  Definition glue_code {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) : U
    := glue_code_at w a (cof_at φ a) idpath.

  Lemma glue_code_at_true {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b : Bool) (e : cof_at φ a = b)
    (p : cof_at φ a = true)
    : glue_code_at w a b e = cpsh_ob T (a.1; (a.2; (El_cofc _)^-1 p)).
  Proof.
    destruct b.
    - exact (ap (fun q => cpsh_ob T (a.1; (a.2; (El_cofc _)^-1 q))) (path_ishprop e p)).
    - destruct (false_ne_true (e^ @ p)).
  Qed.

  Lemma glue_code_at_false {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b : Bool) (e : cof_at φ a = b)
    (n : cof_at φ a = false)
    : glue_code_at w a b e = glue_pairs w a.
  Proof.
    destruct b.
    - destruct (false_ne_true (n^ @ e)).
    - reflexivity.
  Qed.

  (** Where [φ] holds, the fibre is [T]'s. *)
  Definition glue_fibre_true {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Γ) (p : cof_at φ a = true)
    : El (glue_code w a) <~> El (cpsh_ob T (a.1; (a.2; (El_cofc _)^-1 p)))
    := equiv_transport El (glue_code_at_true w a _ idpath p).

  (** Elsewhere, it is the glued pairs. *)
  Definition glue_fibre_false {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Γ) (n : cof_at φ a = false)
    : El (glue_code w a)
      <~> {t : El (cpsh_ob (PartTy φ T) a) & {y : El (cpsh_ob A a)
           & partial_map_at w a t = partial_of_el φ a y}}
    := equiv_functor_sigma_id (fun t => equiv_functor_sigma_id (fun y => El_idc _ _ _)
                                          oE El_sigc _ _)
         oE El_sigc _ _ oE equiv_transport El (glue_code_at_false w a _ idpath n).

  (** [unglue]: [w] where [φ] holds, the second component elsewhere. *)
  Definition unglue_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b : Bool)
    : forall e : cof_at φ a = b, El (glue_code_at w a b e) -> El (cpsh_ob A a)
    := match b with
       | true => fun e u => w.1 (a.1; (a.2; (El_cofc _)^-1 e)) u
       | false => fun _ u => (El_sigc _ _ ((El_sigc _ _ u).2)).1
       end.

  Definition unglue {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (u : El (glue_code w a)) : El (cpsh_ob A a)
    := unglue_at w a (cof_at φ a) idpath u.

  (** [glue(φρ, t, a)], with [glue(1, t, a) = t] at the identity. *)
  Definition glue_in_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b : Bool) (e : cof_at φ a = b)
    (t : El (cpsh_ob (PartTy φ T) a)) (y : El (cpsh_ob A a))
    (q : partial_map_at w a t = partial_of_el φ a y) : El (glue_code_at w a b e)
    := match b return forall e : cof_at φ a = b, El (glue_code_at w a b e) with
       | true => fun e => partial_eval φ T (c := a.1) (ρ := a.2) ((El_cofc _)^-1 e) t
       | false => fun _ => (El_sigc _ _)^-1 (t; (El_sigc _ _)^-1 (y; (El_idc _ _ _)^-1 q))
       end e.

  Definition glue_in {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (t : El (cpsh_ob (PartTy φ T) a))
    (y : El (cpsh_ob A a)) (q : partial_map_at w a t = partial_of_el φ a y)
    : El (glue_code w a)
    := glue_in_at w a (cof_at φ a) idpath t y q.

  Lemma unglue_glue_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b : Bool) (e : cof_at φ a = b)
    (t : El (cpsh_ob (PartTy φ T) a)) (y : El (cpsh_ob A a))
    (q : partial_map_at w a t = partial_of_el φ a y)
    : unglue_at w a b e (glue_in_at w a b e t y q) = y.
  Proof.
    destruct a as [c ρ]. destruct b.
    - apply elv_inj. refine ((partial_eval_map w _ t)^ @ _).
      exact (ap (fun v => elv (partial_eval φ (psh_ty_mor U El cart_cube (incl Γ φ) A) _ v)) q
             @ partial_eval_of_el φ _ y).
    - cbn. rewrite !eisretr. reflexivity.
  Qed.

  (** Cohen et al.'s [unglue(glue(φ, t, a)) = a]. *)
  Lemma unglue_glue {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (t : El (cpsh_ob (PartTy φ T) a))
    (y : El (cpsh_ob A a)) (q : partial_map_at w a t = partial_of_el φ a y)
    : unglue w a (glue_in w a t y q) = y.
  Proof. exact (unglue_glue_at w a _ idpath t y q). Qed.

  (** [Glue(1, T, A, w) = T] at each element, by computation, and [unglue] is [w]. *)
  Example glue_code_top {Γ : Psh} {T : Ty (Restr Γ (cof_top Γ))} {A : Ty Γ}
    (w : PshPartialMap (cof_top Γ) T A) (a : elements Γ)
    : glue_code w a = cpsh_ob T (a.1; (a.2; (El_cofc true)^-1 idpath))
    := idpath.

  Example unglue_top {Γ : Psh} {T : Ty (Restr Γ (cof_top Γ))} {A : Ty Γ}
    (w : PshPartialMap (cof_top Γ) T A) (a : elements Γ) (u : El (glue_code w a))
    : unglue w a u = w.1 (a.1; (a.2; (El_cofc true)^-1 idpath)) u
    := idpath.

  Example glue_in_top {Γ : Psh} {T : Ty (Restr Γ (cof_top Γ))} {A : Ty Γ}
    (w : PshPartialMap (cof_top Γ) T A) (a : elements Γ) (t : El (cpsh_ob (PartTy _ T) a))
    (y : El (cpsh_ob A a)) (q : partial_map_at w a t = partial_of_el _ a y)
    : glue_in w a t y q = partial_eval _ T (c := a.1) (ρ := a.2) ((El_cofc true)^-1 idpath) t
    := idpath.

  (** [Glue(0, T, A, w)] is the glued pairs, by computation. *)
  Example glue_code_bot {Γ : Psh} {T : Ty (Restr Γ (cof_bot Γ))} {A : Ty Γ}
    (w : PshPartialMap (cof_bot Γ) T A) (a : elements Γ)
    : glue_code w a = glue_pairs w a
    := idpath.

End GlueFibre.
