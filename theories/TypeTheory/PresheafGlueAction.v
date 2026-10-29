(** Glue as a type, in the presheaf model over the Cartesian cubes. The
    Glue fibres of PresheafGlueFibre act along a map [f : (I, ρ) → (J, ρf)]
    of elements by cases on [φ]: by [T]'s action where [φρ = 1]; by the
    restricted partial element evaluated at the identity where only
    [φρf = 1]; and on glued pairs componentwise elsewhere, the condition
    carried by PresheafPartialMapNat. The action is functorial, so
    [Glue(φ, T, A, w)] is a type [glue_ty w] in [Γ]; where [φ] is [1] its
    action is [T]'s.

    Original over PresheafGlueFibre and PresheafPartialMapNat, following
    Cohen, Coquand, Huber and Mörtberg, "Cubical type theory: a
    constructive interpretation of the univalence axiom", TYPES 2015,
    arXiv 1611.02108v1, section 8.2, "Semantic glueing", Definition 15,
    p. 20: for [f : J → I], [uf] is the restriction of [Tρ] in the first
    case; if [φρ ≠ 1], [uf = glue(φρ, t, a)f = t_f ∈ Tρf] in case
    [φρf = 1], and otherwise [uf = glue(φρf, tf, af)].

    Contents:
    1. Glued pairs
    2. The action of the Glue fibres

    Layer: TypeTheory.
    Dependencies: CwF, PresheafTypes, PresheafCwF, PresheafPiData,
    PresheafPi, CartesianCube, CubeSieve, KanPiApp, PresheafCofType,
    PresheafPartialMap, PresheafPartialMapNat, PresheafGlueFibre;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData PresheafPi
  CartesianCube CubeSieve KanPiApp PresheafCofType PresheafPartialMap PresheafPartialMapNat
  PresheafGlueFibre.

Section GlueAction.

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
  Local Notation glue_pairs := (glue_pairs U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation glue_code_at := (glue_code_at U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation glue_code := (glue_code U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation partial_map_at_mor := (partial_map_at_mor U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_of_el_mor := (partial_of_el_mor U El cofc El_cofc pshpic El_pshpic).

  #[local] Instance ishprop_El_cofc_act (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. Glued pairs *)

  Definition gp_in {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (t : El (cpsh_ob (PartTy φ T) a))
    (y : El (cpsh_ob A a)) (q : partial_map_at w a t = partial_of_el φ a y)
    : El (glue_pairs w a)
    := (El_sigc _ _)^-1 (t; (El_sigc _ _)^-1 (y; (El_idc _ _ _)^-1 q)).

  Example gp_in_glue_in_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (e : cof_at φ a = false)
    (t : El (cpsh_ob (PartTy φ T) a)) (y : El (cpsh_ob A a))
    (q : partial_map_at w a t = partial_of_el φ a y)
    : gp_in w a t y q
      = glue_in_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc w a false e t y q
    := idpath.

  Definition gp_t {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (u : El (glue_pairs w a))
    : El (cpsh_ob (PartTy φ T) a)
    := (El_sigc _ _ u).1.

  Definition gp_y {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (u : El (glue_pairs w a)) : El (cpsh_ob A a)
    := (El_sigc _ _ (El_sigc _ _ u).2).1.

  Definition gp_q {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (u : El (glue_pairs w a))
    : partial_map_at w a (gp_t w a u) = partial_of_el φ a (gp_y w a u)
    := El_idc _ _ _ (El_sigc _ _ (El_sigc _ _ u).2).2.

  Lemma gp_t_in {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (t : El (cpsh_ob (PartTy φ T) a))
    (y : El (cpsh_ob A a)) (q : partial_map_at w a t = partial_of_el φ a y)
    : gp_t w a (gp_in w a t y q) = t.
  Proof. unfold gp_t, gp_in. rewrite eisretr. reflexivity. Qed.

  Lemma gp_y_in {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (t : El (cpsh_ob (PartTy φ T) a))
    (y : El (cpsh_ob A a)) (q : partial_map_at w a t = partial_of_el φ a y)
    : gp_y w a (gp_in w a t y q) = y.
  Proof. unfold gp_y, gp_in. rewrite !eisretr. reflexivity. Qed.

  Lemma gp_eta {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (u : El (glue_pairs w a))
    : gp_in w a (gp_t w a u) (gp_y w a u) (gp_q w a u) = u.
  Proof. unfold gp_in, gp_t, gp_y, gp_q. rewrite !eissect. reflexivity. Qed.

  Lemma path_gp_in {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) {t t' : El (cpsh_ob (PartTy φ T) a)}
    {y y' : El (cpsh_ob A a)} (pt : t = t') (py : y = y')
    (q : partial_map_at w a t = partial_of_el φ a y)
    (q' : partial_map_at w a t' = partial_of_el φ a y')
    : gp_in w a t y q = gp_in w a t' y' q'.
  Proof. destruct pt, py. exact (ap (gp_in w a t y) (path_ishprop q q')). Qed.

  (** * 2. The action of the Glue fibres *)

  (** [f : (a, x1) → (b, x2)] in the elements of [Γ, φ]. *)
  Definition restr_lift {Γ : Psh} (φ : NatTrans Γ cof_psh) {a b : elements Γ} (f : hom a b)
    (x1 : El (cpsh_ob (CofTy φ) a)) (x2 : El (cpsh_ob (CofTy φ) b))
    : hom ((a.1; (a.2; x1)) : elements (Restr Γ φ)) (b.1; (b.2; x2))
    := (f.1; path_sigma' _ f.2 (path_ishprop _ _)).

  Example restr_lift_arrow {Γ : Psh} (φ : NatTrans Γ cof_psh) {a b : elements Γ}
    (f : hom a b) (x1 : El (cpsh_ob (CofTy φ) a)) (x2 : El (cpsh_ob (CofTy φ) b))
    : (restr_lift φ f x1 x2).1 = f.1 := idpath.

  (** Cohen et al.'s restriction [uf]: [T]'s where [φρ = 1], [t_f] where only
      [φρf = 1], and [glue(φρf, tf, af)] elsewhere. *)
  Definition glue_mor_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) {a b : elements Γ} (f : hom a b) (b1 : Bool)
    (e1 : cof_at φ a = b1) (b2 : Bool) (e2 : cof_at φ b = b2)
    : El (glue_code_at w a b1 e1) -> El (glue_code_at w b b2 e2).
  Proof.
    destruct b1, b2.
    - exact (cpsh_mor T (restr_lift φ f _ _)).
    - intros _. destruct (false_ne_true (e2^ @ cof_at_mor φ f e1)).
    - intro u. exact (partial_eval φ T (c := b.1) (ρ := b.2) ((El_cofc _)^-1 e2)
                        (cpsh_mor (PartTy φ T) f (gp_t w a u))).
    - intro u. refine (gp_in w b (cpsh_mor _ f (gp_t w a u)) (cpsh_mor A f (gp_y w a u)) _).
      refine (partial_map_at_mor w f _ @ _). refine (ap _ (gp_q w a u) @ _).
      exact (partial_of_el_mor φ f _)^.
  Defined. (* data: the action of [glue_ty] *)

  Lemma glue_mor_at_id {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b1 : Bool) (e1 : cof_at φ a = b1)
    (u : El (glue_code_at w a b1 e1))
    : glue_mor_at w (cat_id a) b1 e1 b1 e1 u = u.
  Proof.
    destruct b1.
    - refine (_ @ cpsh_id T _ u).
      apply (ap (fun m => cpsh_mor T m u)). apply path_elem_mor. reflexivity.
    - refine (_ @ gp_eta w a u). apply path_gp_in; apply cpsh_id.
  Qed.

  Lemma glue_mor_at_comp {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) {a b c : elements Γ} (f : hom a b) (g : hom b c)
    (b1 : Bool) (e1 : cof_at φ a = b1) (b2 : Bool) (e2 : cof_at φ b = b2) (b3 : Bool)
    (e3 : cof_at φ c = b3) (u : El (glue_code_at w a b1 e1))
    : glue_mor_at w (cat_comp f g) b1 e1 b3 e3 u
      = glue_mor_at w g b2 e2 b3 e3 (glue_mor_at w f b1 e1 b2 e2 u).
  Proof.
    destruct b1, b2;
      try solve [destruct (false_ne_true (e2^ @ cof_at_mor φ f e1))];
      destruct b3;
      try solve [destruct (false_ne_true (e3^ @ cof_at_mor φ g e2))].
    - refine (_ @ cpsh_comp T _ _ u).
      apply (ap (fun m => cpsh_mor T m u)). apply path_elem_mor. reflexivity.
    - apply elv_inj.
      refine (ap (fun v => elv (partial_eval φ T (c := c.1) (ρ := c.2) _ v))
                (cpsh_comp (PartTy φ T) f g _) @ _).
      exact (psh_pi_app_nat U El (CofTy φ) T pshpic El_pshpic g.1 g.2 _ _ _
               (restr_lift φ g _ _).2)^.
    - apply (ap (partial_eval φ T (c := c.1) (ρ := c.2) _)).
      refine (cpsh_comp (PartTy φ T) f g _ @ _).
      exact (ap (cpsh_mor (PartTy φ T) g) (gp_t_in w b _ _ _)^).
    - apply path_gp_in.
      + refine (cpsh_comp (PartTy φ T) f g _ @ _).
        exact (ap (cpsh_mor (PartTy φ T) g) (gp_t_in w b _ _ _)^).
      + refine (cpsh_comp A f g _ @ _). exact (ap (cpsh_mor A g) (gp_y_in w b _ _ _)^).
  Qed.

  (** [Glue(φ, T, A, w)], a type in [Γ]. *)
  Definition glue_ty {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) : Ty Γ
    := Build_CodePsh U El (elements Γ) (glue_code w)
         (fun a b f => glue_mor_at w f _ idpath _ idpath)
         (fun a u => glue_mor_at_id w a _ idpath u)
         (fun a b c f g u => glue_mor_at_comp w f g _ idpath _ idpath _ idpath u).

  Example glue_ty_ob {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ)
    : cpsh_ob (glue_ty w) a = glue_code w a := idpath.

  (** Where [φ] is [1], the action is [T]'s. *)
  Example glue_ty_mor_top {Γ : Psh} {T : Ty (Restr Γ (cof_top Γ))} {A : Ty Γ}
    (w : PshPartialMap (cof_top Γ) T A) {a b : elements Γ} (f : hom a b)
    (u : El (cpsh_ob (glue_ty w) a))
    : cpsh_mor (glue_ty w) f u = cpsh_mor T (restr_lift (cof_top Γ) f _ _) u := idpath.

End GlueAction.
