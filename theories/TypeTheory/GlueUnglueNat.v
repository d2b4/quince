(** [unglue] is natural, so it is a map of presheaves of codes from
    [Glue(φ, T, A, w)] to [A], and carries a family of Glue elements to
    one of [A]. Also the sieve where a cofibration holds along a natural
    generalised element, on which a Glue family is a family of [T].

    The naturality is by cases on [φ] at both ends: [w]'s naturality
    where [φ] holds at both, [unglue(glue(φ, t, a)) = a] where it holds
    at neither, and where it holds only at the end, [app(wρf, tf) = (af)ι]
    evaluated at the identity.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    8.2, Definition 15, page 20 ([unglue(φ, w)(ρ, t) = app(wρ, t)id] where
    [φρ = 1], [unglue(φ, w)(ρ, glue(φ, t, a)) = a] otherwise, and the
    restriction of glued elements).

    Contents:
    1. The naturality of unglue
    2. The sieve of a cofibration along a generalised element

    Layer: TypeTheory.
    Dependencies: PresheafGlueAction, PresheafGlueFibre,
    PresheafPartialMapNat, PresheafPartialMap, PresheafCofType, KanFamily,
    KanPiApp, CubeSieve, CartesianCube, PresheafPiData, PresheafCwF,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData PresheafPi
  CartesianCube CubeSieve KanFamily KanPiApp PresheafCofType PresheafPartialMap
  PresheafPartialMapNat PresheafGlueFibre PresheafGlueAction.

Section GlueUnglueNat.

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
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation PartTy := (psh_partial_ty U El cofc El_cofc pshpic El_pshpic).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_eval := (partial_eval U El cofc El_cofc pshpic El_pshpic).
  Local Notation glue_code_at := (glue_code_at U El cofc El_cofc pshpic El_pshpic sigc idc).
  Local Notation unglue_at := (unglue_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc).
  Local Notation unglue := (unglue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc).
  Local Notation glue_mor_at
    := (glue_mor_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation gp_t := (gp_t U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc).
  Local Notation gp_y := (gp_y U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc).
  Local Notation gp_q := (gp_q U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).

  (** * 1. The naturality of unglue *)

  Lemma unglue_mor_at {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) {a b : elements Γ} (f : hom a b) (b1 : Bool)
    (e1 : cof_at φ a = b1) (b2 : Bool) (e2 : cof_at φ b = b2)
    (u : El (glue_code_at w a b1 e1))
    : unglue_at w b b2 e2 (glue_mor_at w f b1 e1 b2 e2 u) = cpsh_mor A f (unglue_at w a b1 e1 u).
  Proof.
    destruct b1, b2.
    - refine (w.2 (a.1; (a.2; _)) (b.1; (b.2; _)) (restr_lift U El cofc El_cofc φ f _ _) u
              @ _).
      apply (ap (fun g => cpsh_mor A g _)). apply path_elem_mor. reflexivity.
    - destruct (false_ne_true (e2^ @ cof_at_mor φ f e1)).
    - apply elv_inj. destruct b as [cb ρb].
      refine ((partial_eval_map U El cofc El_cofc pshpic El_pshpic w _ _)^ @ _).
      refine (ap (fun v => elv (partial_eval φ (psh_ty_mor U El cart_cube (incl Γ φ) A) _ v))
                (partial_map_at_mor U El cofc El_cofc pshpic El_pshpic w f _
                 @ ap _ (gp_q w a u)
                 @ (partial_of_el_mor U El cofc El_cofc pshpic El_pshpic φ f _)^) @ _).
      exact (partial_eval_of_el U El cofc El_cofc pshpic El_pshpic φ _ _).
    - exact (gp_y_in U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc w b _ _ _).
  Qed.

  (** [unglue], a natural map from [Glue(φ, T, A, w)] to [A]. *)
  Definition unglue_map {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) : CpshMap U El (glue_ty w) A
    := (fun a => unglue w a; fun a b f => unglue_mor_at w f _ idpath _ idpath).

  Example unglue_map_value {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) (a : elements Γ) (u : El (cpsh_ob (glue_ty w) a))
    : (unglue_map w).1 a u = unglue w a u
    := idpath.

  (** * 2. The sieve of a cofibration along a generalised element *)

  (** The maps [f] with [φ] holding at [x f]. *)
  Definition cof_sieve {Γ : Psh} (φ : NatTrans Γ cof_psh) {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) : DSieve c.
  Proof.
    snapply Build_DSieve.
    - exact (fun m f => cof_at φ (m; x m f)).
    - intros m k g f p.
      exact (transport (fun r => cof_at φ (k; r) = true) (xn m k g f)
               (cof_at_mor φ ((g; idpath) : hom ((m; x m f) : elements Γ) (k; fmor Γ g (x m f)))
                  p)).
  Defined. (* data: membership is computed with *)

  Example cof_sieve_mem {Γ : Psh} (φ : NatTrans Γ cof_psh) {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) {m : cart_cube} (f : hom m c)
    : ds_mem (cof_sieve φ xn) f = cof_at φ (m; x m f)
    := idpath.

  (** Where [φ] holds at the identity, it holds everywhere. *)
  Lemma cof_sieve_id {Γ : Psh} (φ : NatTrans Γ cof_psh) {c : cart_cube}
    {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x) (p : ds_holds (cof_sieve φ xn) (cat_id c))
    {m : cart_cube} (f : hom m c) : ds_holds (cof_sieve φ xn) f.
  Proof.
    refine (transport (fun g => ds_holds (cof_sieve φ xn) g) (id_right f)
              (ds_closed (cof_sieve φ xn) f (cat_id c) p)).
  Qed.

  (** Where [φ] holds, a Glue element is an element of [T]. *)
  Definition glue_fam_val {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)} {A : Ty Γ}
    (w : PshPartialMap φ T A) {c : cart_cube} {x : GenEl (Γ := Γ) c} (xn : IsNaturalEl x)
    {S : DSieve c} (t : PFam (glue_ty w) x S) {m : cart_cube} (f : hom m c)
    (h : ds_holds S f) (p : ds_holds (cof_sieve φ xn) f)
    : El (cpsh_ob T (m; (x m f; (El_cofc _)^-1 p)))
    := glue_fibre_true U El cofc El_cofc pshpic El_pshpic sigc idc w _ p
         (t.1 m f h).

  Example glue_fam_val_value {Γ : Psh} {φ : NatTrans Γ cof_psh} {T : Ty (Restr Γ φ)}
    {A : Ty Γ} (w : PshPartialMap φ T A) {c : cart_cube} {x : GenEl (Γ := Γ) c}
    (xn : IsNaturalEl x) {S : DSieve c} (t : PFam (glue_ty w) x S) {m : cart_cube}
    (f : hom m c) (h : ds_holds S f) (p : ds_holds (cof_sieve φ xn) f)
    : glue_fam_val w xn t f h p
      = transport El (glue_code_at_true U El cofc El_cofc pshpic El_pshpic sigc idc w _ _ idpath p)
          (t.1 m f h)
    := idpath.

End GlueUnglueNat.

Arguments unglue_mor_at {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w {a b} f b1 e1 b2 e2 u.
Arguments unglue_map {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A} w.
Arguments cof_sieve {_ Γ} φ {c x} xn.
Arguments cof_sieve_id {_ Γ} φ {c x} xn p {m} f.
Arguments glue_fam_val {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ φ T A}
  w {c x} xn {S} t {m} f h p.
