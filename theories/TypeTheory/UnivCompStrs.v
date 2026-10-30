(** The equivalence structures of the two faces of the universe's
    composite. Over [y[n], φ ∨ (r = r')], the Glue map [T → B] of
    [UnivCompMap.ucomp_map] restricts on [φ] to the coercion
    [coe^{r'→r}] and on [r = r'] to the identity
    ([ucomp_map_sub_l], [ucomp_map_sub_r]). The structures
    [CoeEquivStr.coe_equivstr] and [IdEquivStr.id_equivstr] (with the
    cap's Kan structure) are carried along these paths and along the
    paths of types of [UnivCompType] to structures of the two
    restrictions.

    Original over UnivCompMap, CpshMapJoin, EquivStrTransport,
    CoeEquivStr and IdEquivStr, following Angiuli, Brunerie, Coquand,
    Harper, Hou and Licata, "Syntax and models of Cartesian cubical type
    theory", MSCS 31(4) (2021), section 2.12, page 450: [com^{z:r→r'}_U
    (α ↦ z.T)(B) ≡ Glue [α ↦ (T⟨r'/z⟩, (λx.coe^{z:r'→r} T(x), e)), r =
    r' ↦ (B, (λx.x, e'))] (B)].

    Contents:
    1. The map's restrictions to the two faces
    2. The two structures

    Layer: TypeTheory.
    Dependencies: UnivCompMap, EquivStrTransport, CoeEquivStr,
    IdEquivStr, CpshMapJoin, UnivCompType, UnivPartial, FibDecode,
    KanSubst, LineEnds, CoeMap, GlueEquivStr, KanPiApp,
    PresheafPartialMap, KanStructure, KanFamily, FibUniverse,
    PresheafCofType, PresheafCwF, PresheafTypes, CubeCofibration,
    CubeSieve, CartesianCube; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafCofType KanFamily KanStructure KanSubst KanPiApp PresheafPartialMap
  LineEnds CoeMap GlueEquivStr CoeEquivStr IdEquivStr FibUniverse FibDecode UnivPartial
  UnivCompType CpshMapJoin UnivCompMap EquivStrTransport.

Section UnivCompStrs.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (** The variables are binders of each declaration: with them in a
      section [Context], applying [UnivCompMap.ucomp_map_l] to them did
      not finish in 100 s, and as binders took 0.05 s. *)

  (** * 1. The map's restrictions to the two faces *)

  Lemma ucomp_map_sub_l (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : ucomp_map_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a
      = cpshmap_pre U0 El0
          (elements_on_nattrans (restr_l U0 El0 cofc El_cofc (S := φ) (S' := ds_eq r r')))
          (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).
  Proof.
    pose proof (fun b0 => istrunc_equiv_istrunc _ (El_cofc b0)^-1 : IsHProp (El0 (cofc b0))).
    apply path_sigma_hprop. apply path_forall; intro c0. apply path_forall; intro u.
    apply elv_inj. symmetry.
    pose (pz := ap (fun z => (c0.1; z))
                  (path_sigma_hprop (cof_point U0 El0 cofc El_cofc φ c0.2.1
                                       (cof_holds U0 El0 cofc El_cofc φ c0.2)) c0.2 idpath)
                : ((c0.1; cof_point U0 El0 cofc El_cofc φ c0.2.1
                            (cof_holds U0 El0 cofc El_cofc φ c0.2))
                   : elements (psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ))) = c0).
    refine (elv_join_l U0 El0 cofc El_cofc
        (ucomp_map_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
        (ucomp_map_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
              (ucomp_maps_agree U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                  (c0.1; restr_l U0 El0 cofc El_cofc c0.1 c0.2) u
              (cof_holds U0 El0 cofc El_cofc φ c0.2)
              (transport (fun d => El0 (cpsh_ob (psh_ty_mor U0 El0 cart_cube
                  (restr_l U0 El0 cofc El_cofc)
                  (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)) d)) pz^ u) _ @ _).
    - exact (elv_transport (fun d => cpsh_ob (psh_ty_mor U0 El0 cart_cube
        (restr_l U0 El0 cofc El_cofc)
        (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)) d) pz^ u)^.
    - exact (elv_cpshmap U0 El0 (ucomp_map_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) pz
        (elv_transport (fun d => cpsh_ob (psh_ty_mor U0 El0 cart_cube (restr_l U0 El0 cofc El_cofc)
        (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)) d) pz^ u)).
  Qed.

  Lemma ucomp_map_sub_r (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : ucomp_map_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a
      = cpshmap_pre U0 El0
          (elements_on_nattrans (restr_r U0 El0 cofc El_cofc (S := φ) (S' := ds_eq r r')))
          (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).
  Proof.
    pose proof (fun b0 => istrunc_equiv_istrunc _ (El_cofc b0)^-1 : IsHProp (El0 (cofc b0))).
    apply path_sigma_hprop. apply path_forall; intro c0. apply path_forall; intro u.
    apply elv_inj. symmetry.
    pose (pz := ap (fun z => (c0.1; z))
                  (path_sigma_hprop (cof_point U0 El0 cofc El_cofc (ds_eq r r') c0.2.1
                                       (cof_holds U0 El0 cofc El_cofc
                                           (ds_eq r r') c0.2)) c0.2 idpath)
                : ((c0.1; cof_point U0 El0 cofc El_cofc (ds_eq r r') c0.2.1
                            (cof_holds U0 El0 cofc El_cofc (ds_eq r r') c0.2))
                   : elements (psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof
                       (ds_eq r r')))) = c0).
    refine (elv_join_r U0 El0 cofc El_cofc
        (ucomp_map_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
        (ucomp_map_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
              (ucomp_maps_agree U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                  (c0.1; restr_r U0 El0 cofc El_cofc c0.1 c0.2) u
              (cof_holds U0 El0 cofc El_cofc (ds_eq r r') c0.2)
              (transport (fun d => El0 (cpsh_ob (psh_ty_mor U0 El0 cart_cube
                  (restr_r U0 El0 cofc El_cofc)
                  (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)) d)) pz^ u) _ @ _).
    - exact (elv_transport (fun d => cpsh_ob (psh_ty_mor U0 El0 cart_cube
        (restr_r U0 El0 cofc El_cofc)
        (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)) d) pz^ u)^.
    - exact (elv_cpshmap U0 El0 (ucomp_map_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) pz
        (elv_transport (fun d => cpsh_ob (psh_ty_mor U0 El0 cart_cube (restr_r U0 El0 cofc El_cofc)
        (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)) d) pz^ u)).
  Qed.

  (** * 2. The two structures *)

  (** On [φ]: the structure of [coe^{r'→r}] ([CoeEquivStr]). *)
  Definition ucomp_str_l (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : EquivStr (cpshmap_pre U0 El0
                  (elements_on_nattrans (restr_l U0 El0 cofc El_cofc (S := φ) (S' := ds_eq r r')))
                  (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
    := transport EquivStr (ucomp_map_sub_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
         (equivstr_transport U0 El0 (ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^
            (tube_end_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r t b a
             @ (cap_sub_l U0 El0 cofc El_cofc U El uf e_uf xn r r' b)^)
            (coe_equivstr (cube_line U0 El0 cofc El_cofc φ)
               (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn t)
               (de_term U0 El0 cofc El_cofc φ r') (de_term U0 El0 cofc El_cofc φ r))).

  (** On [r = r']: the structure of the identity ([IdEquivStr]), with
      the cap's Kan structure. *)
  Definition ucomp_str_r (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : EquivStr (cpshmap_pre U0 El0
                  (elements_on_nattrans (restr_r U0 El0 cofc El_cofc (S := φ) (S' := ds_eq r r')))
                  (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
    := transport EquivStr (ucomp_map_sub_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
         (equivstr_transport U0 El0 (ucomp_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^
            (cap_sub_r U0 El0 cofc El_cofc U El uf e_uf xn r r' b)^
            (id_equivstr (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n))
                                       (ds_cof (ds_eq r r')))
                            (cap_end_ty U0 El0 U El uf e_uf xn r b)
                            (cap_end_kan U0 El0 U El uf e_uf xn r b)))).

  (** On [φ], the extension is the coercion's at the fibre path carried back. *)
  Example ucomp_str_l_el (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n)
    (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    {k : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube k)}
    (zn : IsNaturalEl z) (χ : DSieve (cube k)) (bb : PFam _ z (ds_top (cube k)))
    (aa : PFam _ z χ) (ωω : Tube _ (genel_restrict (cube_wk k) z) χ)
    (ee : IsFibrePath
            (cpshmap_pre U0 El0
               (elements_on_nattrans (restr_l U0 El0 cofc El_cofc (S := φ) (S' := ds_eq r r')))
               (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a
                : CpshMap U0 El0 (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) _))
            bb aa ωω)
    : eqv_el (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) z zn χ bb aa ωω ee
      = eqv_el (equivstr_transport U0 El0
                  (ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^
                  (tube_end_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r t b a
                   @ (cap_sub_l U0 El0 cofc El_cofc U El uf e_uf xn r r' b)^)
                  (coe_equivstr (cube_line U0 El0 cofc El_cofc φ)
                     (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn t)
                     (de_term U0 El0 cofc El_cofc φ r') (de_term U0 El0 cofc El_cofc φ r)))
          z zn χ bb aa ωω
          (transport (fun v => IsFibrePath v bb aa ωω)
              (ucomp_map_sub_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^ ee)
    := fst (eqv_el_map_path U0 El0
             (ucomp_map_sub_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) _ z zn χ bb aa ωω ee).

  (** On [r = r'], the extension is the identity's at the fibre path carried back. *)
  Example ucomp_str_r_el (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n)
    (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    {k : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r')))
        (cube k)}
    (zn : IsNaturalEl z) (χ : DSieve (cube k)) (bb : PFam _ z (ds_top (cube k)))
    (aa : PFam _ z χ) (ωω : Tube _ (genel_restrict (cube_wk k) z) χ)
    (ee : IsFibrePath
            (cpshmap_pre U0 El0
               (elements_on_nattrans (restr_r U0 El0 cofc El_cofc (S := φ) (S' := ds_eq r r')))
               (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a
                : CpshMap U0 El0 (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) _))
            bb aa ωω)
    : eqv_el (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) z zn χ bb aa ωω ee
      = eqv_el (equivstr_transport U0 El0
                  (ucomp_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^
                  (cap_sub_r U0 El0 cofc El_cofc U El uf e_uf xn r r' b)^
                  (id_equivstr (kan_subst
                                  (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n))
                                     (ds_cof (ds_eq r r')))
                                  (cap_end_ty U0 El0 U El uf e_uf xn r b)
                                  (cap_end_kan U0 El0 U El uf e_uf xn r b))))
          z zn χ bb aa ωω
          (transport (fun v => IsFibrePath v bb aa ωω)
              (ucomp_map_sub_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^ ee)
    := fst (eqv_el_map_path U0 El0
             (ucomp_map_sub_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) _ z zn χ bb aa ωω ee).

End UnivCompStrs.
