(** Values along a substitution of equivalence structures and of
    [unglue]. Equal lines and inputs with equal values give equivalence
    structures' paths with equal values ([elv_eqv_path_line]); for
    [σ : Δ → Γ], the path of the structure [glue_eqv_subst σ w E] of
    [w[σ]] has the values of [E]'s path at inputs with the same values
    over a line equal to [σ ∘ x] ([elv_glue_eqv_subst_path]); and
    [unglue] in [Glue(φσ, Tσ, Aσ, w[σ])] and in [Glue(φ, T, A, w)] of
    elements with the same value have the same value
    ([elv_unglue_subst]).

    Original over GlueDataSubst and EquivStrTransport, following
    Cohen, Coquand, Huber and Mörtberg, "Cubical type theory: a
    constructive interpretation of the univalence axiom", TYPES 2015,
    arXiv 1611.02108v1, section 8.2, equations (3), p. 20, which ask
    Glue's composition structure to be stable under substitution; these
    are the values that weak glueing ([GlueWeakSubst]) and [unglue]'s
    equivalence ([UnglueSubst], [UnglueEquivFamSubst]) compare along
    [σ]. Split from GlueWeakSubst (S17-8).

    Contents:
    1. Paths of equivalence structures along paths of lines
    2. Paths of [w[σ]]'s equivalence structure
    3. [unglue] of elements with the same value

    Layer: TypeTheory.
    Dependencies: GlueDataSubst, PresheafGlueSubst,
    PresheafPartialMapSubst, PresheafPartialSubst, GlueEquivSubst,
    EquivStrTransport, GlueEquivStr, GlueUnglueNat, PresheafGlueAction,
    PresheafGlueFibre, PresheafPartialMap, PresheafCofType, KanPiApp,
    KanSubst, KanStructure, KanFamily, CubeCofibration, CubeSieve,
    CartesianCube, PresheafPiData, PresheafCwF, PresheafTypes, CwF;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF PresheafPiData CartesianCube
  CubeSieve CubeCofibration KanFamily KanStructure KanSubst KanPiApp PresheafCofType
  PresheafPartialMap PresheafGlueFibre PresheafGlueAction GlueUnglueNat GlueEquivStr
  EquivStrTransport GlueEquivSubst PresheafPartialSubst PresheafPartialMapSubst PresheafGlueSubst
  GlueDataSubst.

(** * 1. Paths of equivalence structures along paths of lines *)

Section EqvPathLine.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation wk x := (genel_restrict (cube_wk _) x).

  Lemma elv_eqv_path_line {Θ : Psh} {X Y : CodePsh U El (elements Θ)} {w : CpshMap U El X Y}
    (E : EquivStr w) {n : nat} {x x' : GenEl (cube n)} (Q : x = x') (xn : IsNaturalEl x)
    (xn' : IsNaturalEl x') (ψ : DSieve (cube n)) (b : PFam Y x (ds_top (cube n)))
    (a : PFam X x ψ) (ω : Tube Y (wk x) ψ) (e : IsFibrePath w b a ω)
    (b' : PFam Y x' (ds_top (cube n))) (a' : PFam X x' ψ) (ω' : Tube Y (wk x') ψ)
    (e' : IsFibrePath w b' a' ω')
    (pb : forall m f h, elv (b'.1 m f h) = elv (b.1 m f h))
    (pa : forall m f h, elv (a'.1 m f h) = elv (a.1 m f h))
    (pω : forall m f h, elv (ω'.1 m f h) = elv (ω.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n))) (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
    : elv ((eqv_path E x' xn' ψ b' a' ω' e').1 m f u) = elv ((eqv_path E x xn ψ b a ω e).1 m f u).
  Proof.
    destruct Q.
    pose (Pb := path_pfam b' b (fun m0 f0 h0 => elv_inj (pb m0 f0 h0))). destruct Pb.
    pose (Pa := path_pfam a' a (fun m0 f0 h0 => elv_inj (pa m0 f0 h0))). destruct Pa.
    pose (Pω := path_pfam (A := Y) ω' ω (fun m0 f0 h0 => elv_inj (pω m0 f0 h0))). destruct Pω.
    destruct (path_ishprop xn xn'), (path_ishprop e e'). reflexivity.
  Qed.

  (** A family's value restricted along an arrow is its value at the
      composite. *)
  Lemma elv_pfam_mor {Θ : Psh} (C : CodePsh U El (elements Θ)) {n : nat}
    {x : GenEl (Γ := Θ) (cube n)} (xn : IsNaturalEl x) {S : DSieve (cube n)} (G : PFam C x S)
    {m : cart_cube} (f : hom m (cube n)) (u : ds_holds S f) {L : cart_cube} {δ : Θ L}
    (g0 : hom ((m; x m f) : elements Θ) (L; δ))
    (u' : ds_holds S (cat_comp (g0.1 : hom (A := cart_cube) L m) f))
    : elv (cpsh_mor C g0 (G.1 m f u))
      = elv (G.1 L (cat_comp (g0.1 : hom (A := cart_cube) L m) f) u').
  Proof.
    destruct g0 as [h0 e1]. pose (h1 := h0 : hom (A := cart_cube) L m).
    refine (elv_cpsh_mor C idpath (e1^ @ xn m L h1 f) (h0; e1) (h1; xn m L h1 f) idpath idpath
            @ _).
    exact (ap elv (G.2 m L h1 f _ u u' (xn m L h1 f) idpath)).
  Qed.

  (** Restriction commutes with carrying along a path of types. *)
  Lemma elv_cpsh_mor_transport {Θ : Psh} {B1 B2 : CodePsh U El (elements Θ)} (e : B1 = B2)
    {a a' : elements Θ} (g0 : hom a a') (y : El (cpsh_ob B1 a))
    : elv (cpsh_mor B2 g0 (transport (fun B => El (cpsh_ob B a)) e y)) = elv (cpsh_mor B1 g0 y).
  Proof. destruct e. reflexivity. Qed.

End EqvPathLine.

Section GlueValueSubst.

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

  #[local] Instance ishprop_El_cofc_vsubst (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 2. Paths of [w[σ]]'s equivalence structure *)

  Theorem elv_glue_eqv_subst_path {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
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
    (m : cart_cube) (f : hom m (cube (S n)))
    (u : ds_holds (ds_pull (ds_top (cube n)) (cube_wk n)) f)
    : elv ((eqv_path (glue_eqv_subst σ w E) x xn ψ b a ω e).1 m f u)
      = elv ((eqv_path E x' xn' ψ b' a' ω' e').1 m f u).
  Proof.
    pose (eY := psh_restrict_mor_incl_ty U El cofc El_cofc σ φ A).
    refine (ap (fun z : Tube _ (wk x) _ => elv (z.1 m f u))
              (snd (eqv_el_map_path U El (partial_map_subst_path σ w) _ x xn ψ b a ω e)) @ _).
    refine (elv_eqv_path_transport U El idpath eY (eqv_subst (rmor σ φ) E) x xn ψ b a ω _ m f u
            @ _).
    symmetry. unshelve refine (elv_eqv_path_line U El E Q _ xn' ψ _ _ _ _ b' a' ω' e' _ _ _ m f u).
    - intros m0 f0 h0. exact (pb m0 f0 h0 @ (elv_pfam_ty U El eY^ b m0 f0 h0)^).
    - intros m0 f0 h0. exact (pa m0 f0 h0).
    - intros m0 f0 h0. exact (pω m0 f0 h0 @ (elv_pfam_ty U El eY^ ω m0 f0 h0)^).
  Qed.

  (** * 3. [unglue] of elements with the same value *)

  Lemma elv_unglue_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) {φ : NatTrans Γ cof_psh}
    {T : Ty (Restr Γ φ)} {A : Ty Γ} (w : PshPartialMap φ T A) (a : elements Δ)
    (u : El (cpsh_ob (glue_ty (partial_map_subst σ w)) a))
    (u' : El (cpsh_ob (glue_ty w) (elements_on_nattrans σ a))) (q : elv u = elv u')
    : elv (unglue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc (partial_map_subst σ w) a u)
      = elv (unglue U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc w
               (elements_on_nattrans σ a) u').
  Proof.
    assert (P : transport (fun B => El (cpsh_ob B a)) (glue_ty_subst σ w) u' = u).
    { apply elv_inj. exact (elv_transport (fun B => cpsh_ob B a) (glue_ty_subst σ w) u' @ q^). }
    destruct P. exact (ap elv (unglue_glue_ty_subst σ w a u')).
  Qed.

End GlueValueSubst.

Arguments elv_eqv_path_line {_ U El Θ X Y w} E {n x x'} Q xn xn' ψ b a ω e b' a' ω' e' pb pa pω
  m f u.
Arguments elv_pfam_mor {_ U El Θ} C {n x} xn {S} G {m} f u {L δ} g0 u'.
Arguments elv_cpsh_mor_transport {_ U El Θ B1 B2} e {a a'} g0 y.
Arguments elv_glue_eqv_subst_path {_ U El cofc El_cofc Γ Δ} σ {φ T A} w E {n} x xn ψ b a ω e x'
  Q xn' b' a' ω' e' pb pa pω m f u.
Arguments elv_unglue_subst {_ U El cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc Γ Δ} σ
  {φ T A} w a u u' q.
