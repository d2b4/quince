(** [adjust_com] stable under substitution. Along [σ : Δ → Γ], the
    adjusted structure [kan_adjust φ K KP] ([KanAdjust]) restricted to
    [Δ] is the adjusted structure of the restrictions: [K] restricted
    along [σ], and [KP] restricted along [σ⁺ : Δ, φσ → Γ, φ] and carried
    along [Aι[σ⁺] = (Aσ)ι]. Along a line [x] of [Δ] both are [K]'s
    composite along [σ ∘ x], their tubes extended on [∀z. φ] by [KP]'s
    composites along the same lines of [Γ, φ]. A transport along a
    path of types moves inside [kan_subst] ([kan_subst_transport]) and
    [kan_adjust] ([kan_adjust_transport]).

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.7, page 443, where [adjust_com] is a term in
    context and so commutes with substitution; the commutation is
    proved here.

    Contents:
    1. The partial structure along a substitution
    2. The adjusted structure along a substitution

    Layer: TypeTheory.
    Dependencies: KanAdjust, KanAdjustFill, GlueUnglueNat, KanCwF,
    KanJoin, KanPiApp, PresheafPartialSubst, PresheafCofType, KanSubst, KanStructure,
    KanFamily, CubeCofibration, CubeSieve, CartesianCube, PresheafCwF,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF CartesianCube CubeSieve
  CubeCofibration KanFamily KanStructure KanSubst KanPiApp KanJoin KanCwF PresheafCofType
  PresheafPartialSubst GlueUnglueNat KanAdjustFill KanAdjust.

Section KanAdjustSubst.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation rmor := (psh_restrict_mor U El cofc El_cofc).
  Local Notation kan_adjust := (kan_adjust U El cofc El_cofc).

  #[local] Instance ishprop_El_cofc_kasubst (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. The partial structure along a substitution *)

  (** A value carried along a path of types keeps its code and element. *)
  Lemma elv_transport_code {Θ : Psh} {B1 B2 : CodePsh U El (elements Θ)} (e : B1 = B2)
    (d : elements Θ) (y : El (cpsh_ob B1 d))
    : elv (El := El) (transport (fun B => El (cpsh_ob B d)) e y) = elv y.
  Proof. destruct e. reflexivity. Qed.

  (** A composite of a structure carried along [e] is the composite of
      the inputs carried back. *)
  Lemma elv_kan_transport {Θ : Psh} {B1 B2 : CodePsh U El (elements Θ)} (e : B1 = B2)
    (K : KanStr B1) {n : nat} (x : GenEl (cube n.+1)) (xn : IsNaturalEl x)
    (r r' : dim_term n) (β : DSieve (cube n)) (t : Tube B2 x β) (b : Cap B2 x r)
    (a : PAgree (A := B2) t b)
    (a' : PAgree (A := B1) (transport (fun B => Tube B x β) e^ t)
            (transport (fun B => Cap B x r) e^ b))
    (m : cart_cube) (f : hom m (cube n.+1)) (h : ds_holds (cap_sieve n r') f)
    : elv ((kan_comp (transport KanStr e K) x xn r r' β t b a).1 m f h)
      = elv ((kan_comp K x xn r r' β _ _ a').1 m f h).
  Proof.
    destruct e. exact (ap (fun c => elv ((kan_comp K x xn r r' β t b c).1 m f h))
                         (path_ishprop _ _)).
  Qed.

  (** [KP] restricted along [σ⁺], carried along [Aι[σ⁺] = (Aσ)ι]. *)
  Definition kan_restr_subst {Γ Δ : Psh} (σ : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh) {A : Ty Γ}
    (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A))
    : KanStr (psh_ty_mor U El cart_cube (incl Δ (nattrans_comp σ φ))
                (psh_ty_mor U El cart_cube σ A))
    := transport KanStr (psh_restrict_mor_incl_ty U El cofc El_cofc σ φ A)
         (kan_subst (rmor σ φ) _ KP).

  Example kan_restr_subst_back {Γ Δ : Psh} (σ : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    {A : Ty Γ} (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A))
    : transport KanStr (psh_restrict_mor_incl_ty U El cofc El_cofc σ φ A)^
        (kan_restr_subst σ φ KP)
      = kan_subst (rmor σ φ) _ KP
    := transport_Vp KanStr _ _.

  (** [kan_subst] along a path of types. *)
  Lemma kan_subst_transport {Γ Δ : Psh} (σ : NatTrans Δ Γ) {B1 B2 : Ty Γ} (e : B1 = B2)
    (K : KanStr B1)
    : kan_subst σ B2 (transport KanStr e K)
      = transport KanStr (ap (psh_ty_mor U El cart_cube σ) e) (kan_subst σ B1 K).
  Proof. destruct e. reflexivity. Qed.

  (** [kan_adjust] along a path of types. *)
  Lemma kan_adjust_transport {Δ : Psh} (ψ : NatTrans Δ cof_psh) {B1 B2 : Ty Δ} (e : B1 = B2)
    (K : KanStr B1) (KP : KanStr (psh_ty_mor U El cart_cube (incl Δ ψ) B1))
    : transport KanStr e (kan_adjust ψ K KP)
      = kan_adjust ψ (transport KanStr e K)
          (transport KanStr (ap (psh_ty_mor U El cart_cube (incl Δ ψ)) e) KP).
  Proof. destruct e. reflexivity. Qed.

  (** * 2. The adjusted structure along a substitution *)

  Theorem kan_adjust_subst_along {Γ Δ : Psh} (σ : NatTrans Δ Γ) (φ : NatTrans Γ cof_psh)
    {A : Ty Γ} (K : KanStr A) (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A))
    : kan_subst σ A (kan_adjust φ K KP)
      = kan_adjust (nattrans_comp σ φ) (kan_subst σ A K) (kan_restr_subst σ φ KP).
  Proof.
    apply path_kanstr. intros n x xn r r' β t b a m f h. apply elv_inj.
    pose (Sσ := ds_forall (cof_sieve (nattrans_comp σ φ) xn)).
    pose (Sφ := ds_forall (cof_sieve φ (isnaturalel_push σ xn))).
    assert (eS : ds_or β Sσ = ds_or β Sφ)
      by (apply ap; apply path_dsieve; intros d g; reflexivity).
    cbn [kan_comp kan_subst kan_adjust]. unfold KanAdjust.kadj_comp.
    cbn [kan_comp kan_subst pfam_pull proj1].
    unshelve refine (kan_comp_elv K (isnaturalel_push σ xn) (isnaturalel_push σ xn)
                       (fun _ _ => idpath) idpath idpath eS _ _ _ _ _ _ _ _ m f h h).
    2: { intros m0 f0 h0 h'. exact (ap (fun p => elv (b.1 m0 f0 p)) (path_ishprop _ _)). }
    intros m0 f0 h0 h'.
    pose (pf := pfill U El cofc El_cofc φ KP (isnaturalel_push σ xn) r β
                  (pfam_push σ A xn t) (pfam_push σ A xn b) a).
    pose (pft := pfill_tube U El cofc El_cofc φ KP (isnaturalel_push σ xn) r β
                   (pfam_push σ A xn t) (pfam_push σ A xn b) a).
    pose (pf' := pfill U El cofc El_cofc (nattrans_comp σ φ) (kan_restr_subst σ φ KP) xn r β
                   t b a).
    pose (pft' := pfill_tube U El cofc El_cofc (nattrans_comp σ φ) (kan_restr_subst σ φ KP) xn
                    r β t b a).
    destruct (fst (ds_holds_or (ds_pull β (cube_wk n)) (ds_pull Sσ (cube_wk n)) f0) h0)
      as [p|p].
    - exact ((ap elv (pagree_join_l (A := A) (pfam_push σ A xn t) pf pft m0 f0 p h'))^
             @ ap elv (pagree_join_l (A := psh_ty_mor U El cart_cube σ A) t pf' pft' m0 f0 p h0)).
    - refine ((ap elv (pagree_join_r (A := A) (pfam_push σ A xn t) pf pft m0 f0 p h'))^ @ _
              @ ap elv (pagree_join_r (A := psh_ty_mor U El cart_cube σ A) t pf' pft' m0 f0 p
                          h0)).
      refine (pfill_val_value U El cofc El_cofc φ KP (isnaturalel_push σ xn) r β
                (pfam_push σ A xn t) (pfam_push σ A xn b) a f0 p
              @ _ @ (pfill_val_value U El cofc El_cofc (nattrans_comp σ φ)
                       (kan_restr_subst σ φ KP) xn r β t b a f0 p)^).
      unfold KanAdjustFill.adj_comp, kan_restr_subst.
      pose (e := psh_restrict_mor_incl_ty U El cofc El_cofc σ φ A).
      refine (_ @ (elv_kan_transport e _ _ _ _ _ _ _ _ _
                     (pagree_transport U El e (adj_agree U El cofc El_cofc (nattrans_comp σ φ)
                                                 xn r β t b a (cat_comp f0 (cube_wk n)) p))
                     _ _ _)^).
      cbn [kan_comp kan_subst pfam_pull proj1].
      unshelve refine (kan_comp_elv KP _ _ _ idpath idpath idpath _ _ _ _ _ _ _ _ _ _ _ _).
      + intros l g. apply path_sigma_hprop. reflexivity.
      + intros l g q q'.
        refine (_ @ (ap (elv (El := El)) (tube_transport_value U El e^ _ _ _ _) @ elv_transport_code _ _ _)^).
        exact (ap (fun z => elv (t.1 l _ z)) (path_ishprop _ _)).
      + intros l g q q'.
        refine (_ @ (ap (elv (El := El)) (cap_transport_value U El e^ _ _ _ _) @ elv_transport_code _ _ _)^).
        exact (ap (fun z => elv (b.1 l _ z)) (path_ishprop _ _)).
  Qed.

End KanAdjustSubst.

Arguments kan_restr_subst {_ U El cofc El_cofc Γ Δ} σ φ {A} KP.
Arguments kan_adjust_subst_along {_ U El cofc El_cofc Γ Δ} σ φ {A} K KP.
Arguments kan_subst_transport {_ U El Γ Δ} σ {B1 B2} e K.
Arguments kan_adjust_transport {_ U El cofc El_cofc Δ} ψ {B1 B2} e K KP.
