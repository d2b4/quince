(** The restriction of a glued element, and Glue elements where the
    cofibration holds. Along [f : a → b], [glue(φ, t, y)] restricts to
    [glue(φ, tf, yf)], whatever [φ] is at [a] and [b]. Where [φ] holds,
    [glue(φ, t, y)] is [t] at the identity, and [unglue] is [w].

    Cohen et al. define the restriction of [u ∈ Glue(φ, T, A, w)] by
    cases; for a glued element the cases give back a glued element, by
    [psh_pi_app_nat] where [φ] holds at both ends and by the projections
    of glued pairs elsewhere.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    8.2, Definition 15, page 20 ([uf = glue(φρf, tf, af)] where [φρf ≠
    1_F], [uf = t_f] where only [φρf = 1_F]; [glue(1_F, t, a) = t
    ι]; [unglue(φ, w)(ρ, t) = app(wρ, t)id] where [φρ = 1_F]).

    Contents:
    1. The restriction of glue
    2. Glue and unglue where φ holds
    3. Glue elements are determined where φ holds

    Layer: TypeTheory.
    Dependencies: PresheafGlueAction, PresheafGlueFibre,
    PresheafPartialMap, PresheafCofType, KanPiApp, CubeSieve, PresheafTerms,
    CartesianCube, PresheafPiData, PresheafCwF, PresheafTypes, CwF;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafTerms PresheafCwF PresheafPiData
  CartesianCube CubeSieve KanPiApp PresheafCofType PresheafPartialMap PresheafGlueFibre
  PresheafGlueAction.

Section GlueInMor.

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
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation CofTy := (psh_cof_ty U El cofc El_cofc).
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_eval := (partial_eval U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_map_at := (partial_map_at U El cofc El_cofc pshpic El_pshpic).
  Local Notation partial_of_el := (partial_of_el U El cofc El_cofc pshpic El_pshpic).
  Local Notation glue_code_at := (glue_code_at U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation glue_code_at_true
    := (glue_code_at_true U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation glue_in_at
    := (glue_in_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_in := (glue_in U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation unglue_at := (unglue_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc).
  Local Notation unglue := (unglue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc).
  Local Notation glue_mor_at
    := (glue_mor_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation gp_t_in := (gp_t_in U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation gp_y_in := (gp_y_in U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation path_gp_in
    := (path_gp_in U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).

  (** * 1. The restriction of glue *)

  Lemma glue_mor_in_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) {a b : elements Γ} (f : hom a b) (b1 : Bool)
    (e1 : cof_at φ a = b1) (b2 : Bool) (e2 : cof_at φ b = b2)
    (v : El (cpsh_ob (PartTy φ T) a)) (y : El (cpsh_ob A a))
    (q : partial_map_at w a v = partial_of_el φ a y)
    (q' : partial_map_at w b (cpsh_mor (PartTy φ T) f v) = partial_of_el φ b (cpsh_mor A f y))
    : glue_mor_at w f b1 e1 b2 e2 (glue_in_at w a b1 e1 v y q)
      = glue_in_at w b b2 e2 (cpsh_mor (PartTy φ T) f v) (cpsh_mor A f y) q'.
  Proof.
    destruct b1, b2.
    - apply elv_inj.
      exact (psh_pi_app_nat U El (CofTy φ) T pshpic El_pshpic f.1 f.2 _ _ _
               (restr_lift U El cofc El_cofc φ f _ _).2).
    - destruct (false_ne_true (e2^ @ cof_at_mor φ f e1)).
    - apply (ap (partial_eval φ T (c := b.1) (ρ := b.2) _)).
      exact (ap (cpsh_mor (PartTy φ T) f) (gp_t_in w a _ _ _)).
    - apply path_gp_in.
      + exact (ap (cpsh_mor (PartTy φ T) f) (gp_t_in w a _ _ _)).
      + exact (ap (cpsh_mor A f) (gp_y_in w a _ _ _)).
  Qed.

  (** Glued elements with equal parts are equal. *)
  Lemma path_glue_in {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) {v v' : El (cpsh_ob (PartTy φ T) a)}
    {y y' : El (cpsh_ob A a)} (pv : v = v') (py : y = y')
    (q : partial_map_at w a v = partial_of_el φ a y)
    (q' : partial_map_at w a v' = partial_of_el φ a y')
    : glue_in w a v y q = glue_in w a v' y' q'.
  Proof. destruct pv, py. exact (ap (glue_in w a v y) (path_ishprop q q')). Qed.

  (** Cohen et al.'s [glue(φ, t, a)f = glue(φf, tf, af)]. *)
  Lemma glue_in_mor {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) {a b : elements Γ} (f : hom a b)
    (v : El (cpsh_ob (PartTy φ T) a)) (y : El (cpsh_ob A a))
    (q : partial_map_at w a v = partial_of_el φ a y)
    (q' : partial_map_at w b (cpsh_mor (PartTy φ T) f v) = partial_of_el φ b (cpsh_mor A f y))
    : cpsh_mor (glue_ty w) f (glue_in w a v y q)
      = glue_in w b (cpsh_mor (PartTy φ T) f v) (cpsh_mor A f y) q'.
  Proof. exact (glue_mor_in_at w f _ idpath _ idpath v y q q'). Qed.

  (** * 2. Glue and unglue where φ holds *)

  (** Where [φ] holds, [glue(φ, t, y)] is [t] at the identity. *)
  Lemma glue_in_at_true {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b : Bool) (e : cof_at φ a = b)
    (p : cof_at φ a = true) (v : El (cpsh_ob (PartTy φ T) a)) (y : El (cpsh_ob A a))
    (q : partial_map_at w a v = partial_of_el φ a y)
    : elv (glue_in_at w a b e v y q)
      = elv (partial_eval φ T (c := a.1) (ρ := a.2) ((El_cofc _)^-1 p) v).
  Proof.
    destruct b.
    - destruct (path_ishprop e p). reflexivity.
    - destruct (false_ne_true (e^ @ p)).
  Qed.

  Example glue_in_true {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (p : cof_at φ a = true)
    (v : El (cpsh_ob (PartTy φ T) a)) (y : El (cpsh_ob A a))
    (q : partial_map_at w a v = partial_of_el φ a y)
    : elv (glue_in w a v y q) = elv (partial_eval φ T (c := a.1) (ρ := a.2) ((El_cofc _)^-1 p) v)
    := glue_in_at_true w a _ idpath p v y q.

  (** Where [φ] holds, [unglue] is [w] at the element read in [T]. *)
  Lemma unglue_at_true {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b : Bool) (e : cof_at φ a = b)
    (p : cof_at φ a = true) (u : El (glue_code_at w a b e))
    : elv (unglue_at w a b e u)
      = elv (w.1 (a.1; (a.2; (El_cofc _)^-1 p)) (transport El (glue_code_at_true w a b e p) u)).
  Proof.
    destruct b.
    - exact (elv_cpshmap U El w
               (ap (fun r => ((a.1; (a.2; (El_cofc _)^-1 r)) : elements (Restr Γ φ)))
                  (path_ishprop e p))
               (elv_transport_El _ _)^).
    - destruct (false_ne_true (e^ @ p)).
  Qed.

  (** * 3. Glue elements are determined where φ holds *)

  (** Elements with the same [unglue] whose restrictions to every point
      where [φ] holds are equal, are equal. *)
  Lemma glue_ext_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (b : Bool) (e : cof_at φ a = b)
    (u u' : El (glue_code_at w a b e)) (hu : unglue_at w a b e u = unglue_at w a b e u')
    (hr : forall (a' : elements Γ) (g : hom a a') (b2 : Bool) (e2 : cof_at φ a' = b2),
          b2 = true -> elv (glue_mor_at w g b e b2 e2 u) = elv (glue_mor_at w g b e b2 e2 u'))
    : u = u'.
  Proof.
    destruct a as [c ρ]. destruct b.
    - refine ((glue_mor_at_id U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 w _ true e u)^ @ _).
      refine (_ @ glue_mor_at_id U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                    w _ true e u').
      apply elv_inj. exact (hr _ (cat_id _) true e idpath).
    - refine ((gp_eta U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc w _ u)^ @ _).
      refine (_ @ gp_eta U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc w _ u').
      apply path_gp_in; [| exact hu].
      apply (equiv_inj (El_pshpic _ _)). apply path_pshtm. intros [L [g y]]. apply elv_inj.
      pose (e2 := El_cofc _ y : cof_at φ (L; fmor Γ g ρ) = true).
      refine ((psh_pi_app_restr U El (CofTy φ) T pshpic El_pshpic g idpath _
                 ((El_cofc _)^-1 e2) y _)^ @ _
              @ psh_pi_app_restr U El (CofTy φ) T pshpic El_pshpic g idpath _
                  ((El_cofc _)^-1 e2) y _).
      1, 3: (apply ap; exact (eissect _ y)^).
      exact (hr (L; fmor Γ g ρ) (g; idpath) true e2 idpath).
  Qed.

  Lemma glue_ext {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (u u' : El (cpsh_ob (glue_ty w) a))
    (hu : unglue w a u = unglue w a u')
    (hr : forall (a' : elements Γ) (g : hom a a'), cof_at φ a' = true
          -> cpsh_mor (glue_ty w) g u = cpsh_mor (glue_ty w) g u')
    : u = u'.
  Proof.
    apply (glue_ext_at w a _ idpath u u' hu).
    intros a' g b2 e2 p. destruct e2. exact (ap elv (hr a' g p)).
  Qed.

End GlueInMor.

Arguments glue_mor_in_at {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w {a b} f b1 e1 b2 e2 v y q q'.
Arguments glue_in_mor {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w {a b} f v y q q'.
Arguments glue_in_at_true {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w a b e p v y q.
Arguments unglue_at_true {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc Γ φ T A}
  w a b e p u.
Arguments glue_ext_at {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w a b e u u' hu hr.
Arguments glue_ext {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w a u u' hu hr.
Arguments path_glue_in {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w a {v v' y y'} pv py q q'.
