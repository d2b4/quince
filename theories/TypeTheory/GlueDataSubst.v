(** Glue's data along a substitution. For [σ : Δ → Γ], the partial map
    [w[σ]] of [Glue(φσ, Tσ, Aσ, wσ)] is [w] restricted along [σ⁺ : Δ, φσ
    → Γ, φ], its codomain carried along [Aι[σ⁺] = (Aσ)ι]; an
    equivalence structure [E] of [w] so gives one of [w[σ]], whose
    extension along a line [x] is [E]'s along [σ⁺ ∘ x]
    ([GlueEquivSubst.eqv_subst]). And [unglue] of an element of
    [Glue(φ, T, A, w)] at [σ a], carried along [glue_ty_subst], is
    [unglue] of the element: where [φ] holds both are [w] of it, and
    elsewhere the glued pair keeps its element of [A].

    Original over GlueEquivSubst, EquivStrTransport and
    PresheafGlueSubst, following Cohen, Coquand, Huber and Mörtberg,
    "Cubical type theory: a constructive interpretation of the
    univalence axiom", TYPES 2015, arXiv 1611.02108v1, section 8.2,
    equations (3), p. 20, which ask Glue's composition structure to be
    stable under substitution; these are the data it is built from.

    Contents:
    1. Values of equivalence structures along paths of lines
    2. The equivalence structure of [w[σ]]
    3. [unglue] along the substitution

    Layer: TypeTheory.
    Dependencies: PresheafGlueSubst, PresheafPartialMapSubst,
    PresheafPartialSubst, GlueEquivSubst, EquivStrTransport, CpshMapJoin,
    GlueEquivStr, PresheafGlueAction, PresheafGlueFibre,
    PresheafPartialMap, PresheafCofType, KanCwF, KanPiApp, KanSubst,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements, Yoneda;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve CubeCofibration KanFamily KanStructure KanSubst KanPiApp KanCwF PresheafCofType
  PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueEquivStr CpshMapJoin EquivStrTransport
  GlueEquivSubst
  PresheafPartialSubst PresheafPartialMapSubst PresheafGlueSubst.

(** * 1. Values of equivalence structures along paths of lines *)

Section EqvLine.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** Along equal lines, inputs with the same values have extensions
      with the same values. *)
  Lemma elv_eqv_el_line {Θ : Psh} {X Y : CodePsh U El (elements Θ)} {w : CpshMap U El X Y}
    (E : EquivStr w) {n : nat} {x x' : GenEl (cube n)} (Q : x = x') (xn : IsNaturalEl x)
    (xn' : IsNaturalEl x') (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    (b' : PFam Y x' (ds_top (cube n))) (a' : PFam X x' ψ) (ω' : Tube Y (wk x') ψ)
    (e' : IsFibrePath w b' a' ω')
    (pb : forall m f h, elv (b'.1 m f h) = elv (b.1 m f h))
    (pa : forall m f h, elv (a'.1 m f h) = elv (a.1 m f h))
    (pω : forall m f h, elv (ω'.1 m f h) = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube n)) (u : ds_holds (ds_top (cube n)) f)
    : elv ((eqv_el E x' xn' ψ b' a' ω' e').1 m f u) = elv ((eqv_el E x xn ψ b a ω e).1 m f u).
  Proof.
    destruct Q.
    pose (Pb := path_pfam b' b (fun m0 f0 h0 => elv_inj (pb m0 f0 h0))). destruct Pb.
    pose (Pa := path_pfam a' a (fun m0 f0 h0 => elv_inj (pa m0 f0 h0))). destruct Pa.
    pose (Pω := path_pfam (A := Y) ω' ω (fun m0 f0 h0 => elv_inj (pω m0 f0 h0))). destruct Pω.
    destruct (path_ishprop xn xn'), (path_ishprop e e'). reflexivity.
  Qed.

End EqvLine.

Section GlueDataSubst.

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
  Local Notation rmor := (psh_restrict_mor U El cofc El_cofc).
  Local Notation PshPartialMap := (PshPartialMap U El cofc El_cofc).
  Local Notation partial_map_subst := (partial_map_subst U El cofc El_cofc).
  Local Notation glue_ty := (glue_ty U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation glue_ty_subst :=
    (glue_ty_subst U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 2. The equivalence structure of [w[σ]] *)

  (** [w[σ]] is [w] restricted along [σ⁺], its codomain carried along
      [Aι[σ⁺] = (Aσ)ι]. *)
  Lemma partial_map_subst_path {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    : cpshmap_transport U El idpath (psh_restrict_mor_incl_ty U El cofc El_cofc σ φ A)
        (cpshmap_pre U El (elements_on_nattrans (rmor σ φ)) w)
      = (partial_map_subst σ w : CpshMap U El _ _).
  Proof.
    apply path_sigma_hprop. apply path_forall; intro z. apply path_forall; intro u.
    apply elv_inj. exact (elv_cpshmap_transport U El idpath _ _ z u u idpath).
  Qed.

  (** [E] restricted along [σ⁺] and carried to [w[σ]]. *)
  Definition glue_eqv_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    : EquivStr (partial_map_subst σ w : CpshMap U El _ _)
    := transport (fun v => EquivStr v) (partial_map_subst_path σ w)
         (equivstr_transport U El idpath (psh_restrict_mor_incl_ty U El cofc El_cofc σ φ A)
            (eqv_subst (rmor σ φ) E)).

  Example glue_eqv_subst_back {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    : transport (fun v => EquivStr v) (partial_map_subst_path σ w)^ (glue_eqv_subst σ w E)
      = equivstr_transport U El idpath (psh_restrict_mor_incl_ty U El cofc El_cofc σ φ A)
          (eqv_subst (rmor σ φ) E)
    := transport_Vp _ _ _.

  (** Its extension along [x] has the values of [E]'s along any line
      equal to [σ⁺ ∘ x], from inputs with the same values. *)
  Theorem elv_glue_eqv_subst_el {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A)
    (E : EquivStr (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)))
    {n : nat} (x : GenEl (Γ := Restr Δ (nattrans_comp σ φ)) (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n))
    (b : PFam (psh_ty_mor U El cart_cube (incl Δ (nattrans_comp σ φ))
                 (psh_ty_mor U El cart_cube σ A)) x (ds_top (cube n)))
    (a : PFam (psh_ty_mor U El cart_cube (rmor σ φ) T) x ψ)
    (ω : Tube (psh_ty_mor U El cart_cube (incl Δ (nattrans_comp σ φ))
                 (psh_ty_mor U El cart_cube σ A)) (wk x) ψ)
    (e : IsFibrePath (partial_map_subst σ w : CpshMap U El _ _) b a ω)
    (x' : GenEl (Γ := Restr Γ φ) (cube n)) (Q : genel_push (rmor σ φ) x = x')
    (xn' : IsNaturalEl x')
    (b' : PFam (psh_ty_mor U El cart_cube (incl Γ φ) A) x' (ds_top (cube n)))
    (a' : PFam T x' ψ) (ω' : Tube (psh_ty_mor U El cart_cube (incl Γ φ) A) (wk x') ψ)
    (e' : IsFibrePath (w : CpshMap U El T (psh_ty_mor U El cart_cube (incl Γ φ) A)) b' a' ω')
    (pb : forall m f h, elv (b'.1 m f h) = elv (b.1 m f h))
    (pa : forall m f h, elv (a'.1 m f h) = elv (a.1 m f h))
    (pω : forall m f h, elv (ω'.1 m f h) = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube n)) (u : ds_holds (ds_top (cube n)) f)
    : elv ((eqv_el (glue_eqv_subst σ w E) x xn ψ b a ω e).1 m f u)
      = elv ((eqv_el E x' xn' ψ b' a' ω' e').1 m f u).
  Proof.
    pose (eY := psh_restrict_mor_incl_ty U El cofc El_cofc σ φ A).
    refine (ap (fun z : PFam _ x _ => elv (z.1 m f u))
              (fst (eqv_el_map_path U El (partial_map_subst_path σ w) _ x xn ψ b a ω e)) @ _).
    refine (elv_eqv_el_transport U El idpath eY (eqv_subst (rmor σ φ) E) x xn ψ b a ω _ m f u
            @ _).
    symmetry. unshelve refine (elv_eqv_el_line U El E Q _ xn' ψ _ _ _ _ b' a' ω' e' _ _ _ m f u).
    - intros m0 f0 h0. exact (pb m0 f0 h0 @ (elv_pfam_ty U El eY^ b m0 f0 h0)^).
    - intros m0 f0 h0. exact (pa m0 f0 h0).
    - intros m0 f0 h0. exact (pω m0 f0 h0 @ (elv_pfam_ty U El eY^ ω m0 f0 h0)^).
  Qed.

  (** * 3. [unglue] along the substitution *)

  Lemma unglue_subst_at {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ) (b : Bool)
    (e : cof_at φ (elements_on_nattrans σ a) = b)
    (u : El (glue_code_at U El cofc El_cofc pshpic El_pshpic sigc idc w
               (elements_on_nattrans σ a) b e))
    : unglue_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc (partial_map_subst σ w) a b e
        (transport El (glue_code_subst_at U El cofc El_cofc pshpic El_pshpic sigc idc σ w a b e) u)
      = unglue_at U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc w
          (elements_on_nattrans σ a) b e u.
  Proof.
    destruct b.
    - reflexivity.
    - exact (snd (gp_subst_transport U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                    σ w a e u)).
  Qed.

  (** [unglue] of an element carried along [glue_ty_subst] is [unglue]
      of the element. *)
  Theorem unglue_glue_ty_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ)
    (u : El (cpsh_ob (glue_ty w) (elements_on_nattrans σ a)))
    : unglue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc (partial_map_subst σ w) a
        (transport (fun B => El (cpsh_ob B a)) (glue_ty_subst σ w) u)
      = unglue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc w (elements_on_nattrans σ a) u.
  Proof.
    refine (ap _ (transport_El_code U El (glue_ty_subst σ w) a
                    (glue_code_subst_at U El cofc El_cofc pshpic El_pshpic sigc idc σ w a _ idpath)
                    u) @ _).
    exact (unglue_subst_at σ w a _ idpath u).
  Qed.

End GlueDataSubst.

Arguments elv_eqv_el_line {_ U El Θ X Y w} E {n x x'} Q xn xn' ψ b a ω e b' a' ω' e' pb pa pω
  m f u.
Arguments partial_map_subst_path {_ U El cofc El_cofc Γ Δ} σ {φ T A} w.
Arguments glue_eqv_subst {_ U El cofc El_cofc Γ Δ} σ {φ T A} w E.
Arguments elv_glue_eqv_subst_el {_ U El cofc El_cofc Γ Δ} σ {φ T A} w E {n} x xn ψ b a ω e x' Q
  xn' b' a' ω' e' pb pa pω m f u.
Arguments unglue_glue_ty_subst
  {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ {φ T A} w a u.
