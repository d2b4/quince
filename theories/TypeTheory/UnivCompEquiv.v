(** The equivalence structure of the universe's composite. On the
    face [φ] of [y[n], φ ∨ (r = r')] the Glue map of
    [UnivCompMap.ucomp_map] has the structure of coercion, on [r = r']
    that of the identity ([UnivCompStrs]). Where both faces hold the
    two give the same extension and path: coercion between agreeing
    ends has the identity's on [E(r)] ([CoeSameEnds]), and the Kan
    structures of [E(r)] and of the cap are both decoded from the
    universe, along maps that agree there
    ([UnivCompType.tube_end_tm_cap]), so their fillers have the same
    values ([KanFillSubst]). The join ([EquivStrJoin.equivstr_join]) is
    the Glue map's equivalence structure.

    Original over UnivCompStrs, EquivStrJoin, KanFillSubst and
    CoeSameEnds, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.12, page 450: the structure [e] of the
    coercion "agrees with [e'] under [r = r']".

    Contents:
    1. The two structures agree
    2. The joined structure

    Layer: TypeTheory.
    Dependencies: UnivCompStrs, UnivCompMap, EquivStrJoin,
    EquivStrSides, EquivStrSubst, EquivStrTransport, KanFillSubst,
    CoeSameEnds, CoeExtend, CoeEquivStr, IdEquivStr, CpshMapJoin,
    UnivCompType, UnivPartial, FibDecode, FibDecodeComp, KanSubst,
    LineEnds, CoeMap, GlueEquivStr, KanPiApp, PresheafPartialMap,
    KanStructure, KanFamily, FibUniverse, PresheafCofType, PresheafCwF,
    PresheafTypes, CubeCofibration, CubeSieve, CartesianCube; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafCofType KanFamily KanStructure KanSubst KanPiApp PresheafPartialMap
  LineEnds CoeMap GlueEquivStr CoeEquivStr IdEquivStr CoeExtend CoeSameEnds FibUniverse
  FibDecode FibDecodeComp UnivPartial UnivCompType CpshMapJoin UnivCompMap EquivStrSubst
  EquivStrSides EquivStrJoin EquivStrTransport KanFillSubst UnivCompStrs.

Section UnivCompEquiv.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (** The variables are binders of each declaration: with them in a
      section [Context], applying [UnivCompMap.ucomp_map_l] to them did
      not finish in 100 s, and as binders took 0.05 s. *)


  (** * 1. The two structures agree *)

  Lemma ucomp_strs_agree (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b)
    : StrsAgree U0 El0 cofc El_cofc (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
        (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).
  Proof.
    intros k z zn p p' χ bb aa ωω ee.
    pose (Y := psh_ty_mor U0 El0 cart_cube
                 (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_or φ
                     (ds_eq r r'))))
                 (cap_end_ty U0 El0 U El uf e_uf xn r b)).
    pose (eR := ((cap_sub_r (φ := φ) U0 El0 cofc El_cofc U El uf e_uf xn r r' b)^)^).
    pose (eL := (tube_end_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r t b a @ (cap_sub_l (φ
        := φ) U0 El0 cofc El_cofc U El uf e_uf xn r r' b)^)^).
    pose (bR := pfam_pull (restr_r U0 El0 cofc El_cofc) Y
                  (transport (fun z0 : GenEl (cube k) => PFam Y z0 (ds_top (cube k)))
                     (genel_r_path U0 El0 cofc El_cofc zn p')^ bb)).
    pose (bL := pfam_pull (restr_l U0 El0 cofc El_cofc) Y
                  (transport (fun z0 : GenEl (cube k) => PFam Y z0 (ds_top (cube k)))
                     (genel_l_path U0 El0 cofc El_cofc zn p)^ bb)).
    pose (wR := pfam_pull (restr_r U0 El0 cofc El_cofc) Y
                  (transport (fun z0 : GenEl (cube k) => Tube Y (genel_restrict (cube_wk k) z0) χ)
                     (genel_r_path U0 El0 cofc El_cofc zn p')^ ωω)).
    pose (wL := pfam_pull (restr_l U0 El0 cofc El_cofc) Y
                  (transport (fun z0 : GenEl (cube k) => Tube Y (genel_restrict (cube_wk k) z0) χ)
                     (genel_l_path U0 El0 cofc El_cofc zn p)^ ωω)).
    (* The two sides' inputs, read through the transports. *)
    pose (pb := fun m0 f0 h0 h0'
                => (elv_pfam_ty U0 El0 eR bR m0 f0 h0'
                    @ elv_pfam_line U0 El0 (genel_r_path U0 El0 cofc El_cofc zn p')^ bb m0 f0 h0')
                   @ ap (fun h1 => elv (bb.1 m0 f0 h1)) (path_ishprop h0' h0)
                   @ (elv_pfam_ty U0 El0 eL bL m0 f0 h0
                      @ elv_pfam_line U0 El0
                          (genel_l_path U0 El0 cofc El_cofc zn p)^ bb m0 f0 h0)^).
    pose (pw := fun m0 f0 h0 h0'
                => (elv_pfam_ty U0 El0 eR wR m0 f0 h0'
                    @ elv_tube_line U0 El0 (genel_r_path U0 El0 cofc El_cofc zn p')^ ωω m0 f0 h0')
                   @ ap (fun h1 => elv (ωω.1 m0 f0 h1)) (path_ishprop h0' h0)
                   @ (elv_pfam_ty U0 El0 eL wL m0 f0 h0
                      @ elv_tube_line U0 El0
                          (genel_l_path U0 El0 cofc El_cofc zn p)^ ωω m0 f0 h0)^).
    (* The two sides' points agree by [UnivCompType.tube_end_tm_cap]. *)
    pose (pt := fun m0 f0
                => ap (fun s : NatTrans (psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ))
                                 (fib_presheaf U0 El0)
                       => s m0 (genel_l U0 El0 cofc El_cofc zn p m0 f0))
                     (tube_end_tm_cap U0 El0 cofc El_cofc U El uf e_uf xn r t b a)).
    pose (es := fun m0 g
                => (fst (ds_holds_eq r r' _) (holds_at U0 El0 cofc El_cofc zn p' m0 g))^).
    pose (SL := cl_end (cube_line U0 El0 cofc El_cofc φ) (de_term U0 El0 cofc El_cofc φ r)).
    pose (SR := psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r'))).
    pose (TL := upart_ty U0 El0 cofc El_cofc U El uf e_uf xn t). pose (KL
        := upart_kan U0 El0 cofc El_cofc U El uf e_uf xn t).
    pose (TR := cap_end_ty U0 El0 U El uf e_uf xn r b).
    pose (KR := cap_end_kan U0 El0 U El uf e_uf xn r b).
    pose (UL := upart U0 El0 cofc El_cofc U El uf e_uf xn t). pose (UR
        := cap_end_tm U0 El0 U El uf e_uf xn r b).
    pose (KF := fib_el_kan U0 El0).
    split.
    - apply path_pfam; intros m f u. apply elv_inj. unfold jl_el, jr_el.
      refine (elv_sub_el U0 El0 _ _ _ _ _ χ bb aa ωω ee m f u @ _
              @ (elv_sub_el U0 El0 _ _ _ _ _ χ bb aa ωω ee m f u)^).
      unfold ucomp_str_l, ucomp_str_r.
      rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
      rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
      refine (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u)^).
      refine (coe_ext_same _ _ _ _ _ ?[es1] _ _ _ _ m f u @ _). [es1]: exact es.
      refine (id_ext_subst SL TL KL _ _ _ _ m f u @ _ @ (id_ext_subst SR TR KR _ _ _ _ m f u)^).
      refine (id_ext_subst UL _ KF _ _ _ _ m f u @ _ @ (id_ext_subst UR _ KF _ _ _ _ m f u)^).
      symmetry. refine (id_ext_line KF _ _ ?[t1] _ _ _ _ _ _ ?[b1] ?[w1] m f u u).
      [t1]: exact pt. [b1]: exact pb. [w1]: exact pw.
    - apply path_pfam; intros m f u. apply elv_inj. unfold jl_path, jr_path.
      refine (elv_sub_path U0 El0 _ _ _ _ _ χ bb aa ωω ee m f u @ _
              @ (elv_sub_path U0 El0 _ _ _ _ _ χ bb aa ωω ee m f u)^).
      unfold ucomp_str_l, ucomp_str_r.
      rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
      rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
      refine (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u)^).
      refine (coe_fib_path_same _ _ _ _ _ ?[es2] _ _ _ _ m f u @ _). [es2]: exact es.
      refine (path_fill_subst SL TL KL _ _ _ _ m f idpath @ _
              @ (path_fill_subst SR TR KR _ _ _ _ m f u)^).
      refine (path_fill_subst UL _ KF _ _ _ _ m f idpath @ _
              @ (path_fill_subst UR _ KF _ _ _ _ m f u)^).
      symmetry. refine (path_fill_line KF _ _ ?[t2] _ _ _ _ _ _ ?[b2] ?[w2] m f idpath u).
      [t2]: exact pt. [b2]: exact pb. [w2]: exact pw.
  Qed.

  (** * 2. The joined structure *)

  (** The equivalence structure of the composite's Glue map on
      [φ ∨ (r = r')]: coercion on [φ], the identity on [r = r']. *)
  Definition ucomp_equivstr (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) : EquivStr
        (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a : CpshMap U0 El0
        (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) _)
    := equivstr_join U0 El0 cofc El_cofc
        (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
        (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
         (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).

  Example ucomp_equivstr_el_r (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} {z : GenEl (Γ
        := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_or φ (ds_eq r r')))) (cube k)}
    (zn : IsNaturalEl z)
    (p' : ds_holds (ds_eq r r') (z (cube k) (cat_id _)).1) (χ : DSieve (cube k))
    (bb : PFam _ z (ds_top (cube k))) (aa : PFam _ z χ) (ωω : Tube _ (genel_restrict
        (cube_wk k) z) χ)
    (ee : IsFibrePath (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a : CpshMap U0 El0
        (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) _) bb aa ωω)
    : eqv_el (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) z zn χ bb aa ωω ee
      = jr_el U0 El0 cofc El_cofc
          (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) z zn p' χ bb aa ωω ee
    := join_el_r U0 El0 cofc El_cofc
        (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) z zn p' χ bb aa ωω ee.

End UnivCompEquiv.
