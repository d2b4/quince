(** The fibrant universe is stable under substitution. Two problems
    in the universe over the same [n], [φ], [r] and [r'], over natural
    lines in two contexts, whose tubes have the same values and whose
    caps do too, have the same code [UnivCompGlue.ucomp_code]
    ([ucomp_code_val]): [GlueAlignedPath.glue_aligned_path] at the
    identity path of cofibrations compares their Glue data, the types by
    [UnivCompTypeVal.ucomp_decode_val] and [cap_end_decode_val], the
    maps by [UnivCompMapVal.ucomp_map_val] and the structures by
    [UnivEquivStrVal.ucomp_equivstr_val_el] and [_path]. Along
    [σ : Δ → Γ], the substituted Kan structure [UnivKan.univ_kan] at
    [Γ], carried along [FibUniverse.fib_univ_ty_subst], has at a problem
    over [Δ] the composite of the pushed problem over [Γ]
    ([KanCwF.kan_transport_value]), whose values are the problem's
    ([UnivCompTypeVal.univ_push_val]); so it is [univ_kan] at [Δ]
    ([univ_kan_subst]), and the universe [UnivKan.univ_fib_ty] is
    stable under substitution in the cwf of fibrant types
    ([univ_fib_ty_subst]).

    Original over UnivKan, GlueAlignedPath and the comparisons above,
    following Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1,
    p. 21, after Definition 18: a composition structure on the semantic
    universe [U], defined by semantic glueing, makes [U ∈ FTy(Γ)]. That
    this structure commutes with substitution, so that [U] is a type of
    the cwf [FTy], is left implicit there; the proof here is original.

    Contents:
    1. The code by values
    2. The Kan structure along a substitution

    Layer: TypeTheory.
    Dependencies: UnivKan, UnivCodeSubst, UnivCompCap, UnivCompGlue, UnivEquivStrVal,
    UnivCompMapVal, UnivCompTypeVal, GlueAlignedPath, UnivCompEquiv,
    UnivCompMap, UnivCompType, UnivPartial, FibCodeSubst, FibCode,
    FibUniverse, KanCwF, GlueAligned, GlueEquivStr, PresheafGlueAction,
    PresheafPartialMap, KanPiApp, KanSubst, KanStructure, KanFamily,
    PresheafCofType, PresheafPiData, PresheafCwF, PresheafTypes, CwF,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafPiData PresheafCofType KanFamily KanStructure KanSubst KanPiApp
  PresheafPartialMap PresheafGlueAction GlueEquivStr GlueAligned KanCwF FibUniverse FibCode
  FibCodeSubst UnivPartial UnivCompType UnivCompMap UnivCompEquiv GlueAlignedPath
  UnivCompTypeVal UnivCompMapVal UnivEquivStrVal UnivCompGlue UnivCompCap UnivCodeSubst UnivKan.

Section UnivKanSubst.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The code by values *)

  (** Two problems with the same values have the same code. *)
  Theorem ucomp_code_val (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    {φ : DSieve (cube n)} (r r' : dim_term n)
    (t1 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 φ)
    (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (a1 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ1) t1 b1)
    (t2 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 φ)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (a2 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ2) t2 b2)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h) (pcap : forall m f h, b1.1 m f h = b2.1 m f h)
    : ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
        U El uf e_uf xn1 r r' t1 b1 a1
      = ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
          U El uf e_uf xn2 r r' t2 b2 a2.
  Proof.
    refine (ap (fun B : cwf_ty (fib_cwf U0 El0) _ => fib_code U0 El0 B.1 B.2)
              (x := (_; _)) (y := (_; _)) _).
    refine (glue_aligned_path U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
              idpath _ _ _ _ _ _ _ _
              (ty_subst_id (cwf_ty (fib_cwf U0 El0)) _
               @ ucomp_decode_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r r'
                   t1 b1 a1 t2 b2 a2 pt pcap)
              (cap_end_decode_val U0 El0 U El uf e_uf xn1 xn2 r b1 b2 pcap)
              _ _ _).
    - (* Both maps at the point [cof_point] of [z]'s map. *)
      intros m z z' pz u u' eu.
      assert (hp : forall c, IsHProp (El0 (cofc c)))
        by (intro c; exact (istrunc_equiv_istrunc _ (El_cofc c)^-1)).
      pose (hf := cof_holds U0 El0 cofc El_cofc _ z).
      pose (e := ap (fun zz => (m; zz) : elements (psh_restrict U0 El0 cofc El_cofc (y (cube n))
                                                    (ds_cof (ds_or φ (ds_eq r r')))))
                   (path_sigma_hprop z (cof_point U0 El0 cofc El_cofc _ z.1 hf) idpath)).
      pose (e' := ap (fun zz => (m; zz) : elements (psh_restrict U0 El0 cofc El_cofc (y (cube n))
                                                     (ds_cof (ds_or φ (ds_eq r r')))))
                    (path_sigma_hprop z' (cof_point U0 El0 cofc El_cofc _ z.1 hf) pz^)).
      refine (elv_fam_path U0 El0 _ _ (fun d => (ucomp_map U0 El0 cofc El_cofc U El uf e_uf
                                                   xn1 r r' t1 b1 a1).1 d) e u @ _
              @ (elv_fam_path U0 El0 _ _ (fun d => (ucomp_map U0 El0 cofc El_cofc U El uf e_uf
                                                      xn2 r r' t2 b2 a2).1 d) e' u')^).
      exact (ucomp_map_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r r' t1 b1 a1 t2 b2 a2 pt
               m z.1 hf _ _ (elv_transport _ e u @ eu @ (elv_transport _ e' u')^)).
    - intros j x0 xn0 z zn pz χ bb aa ωω ee bb' aa' ωω' ee' pb pa pω m f u u'.
      exact (ucomp_equivstr_val_el U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r r'
               t1 b1 a1 t2 b2 a2 pt pcap xn0 zn pz χ bb aa ωω ee bb' aa' ωω' ee' pb pa pω
               m f u u').
    - intros j x0 xn0 z zn pz χ bb aa ωω ee bb' aa' ωω' ee' pb pa pω m f u u'.
      exact (ucomp_equivstr_val_path U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r r'
               t1 b1 a1 t2 b2 a2 pt pcap xn0 zn pz χ bb aa ωω ee bb' aa' ωω' ee' pb pa pω
               m f u u').
  Qed.

  (** * 2. The Kan structure along a substitution *)

(** Along [σ : Δ → Γ], the universe's Kan structure at [Γ],
      substituted and carried along [fib_univ_ty_subst], is the one at
      [Δ]. *)
  Theorem univ_kan_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ Δ : Psh} (σ : NatTrans Δ Γ)
    : transport KanStr (fib_univ_ty_subst U0 El0 U El uf e_uf σ)
        (kan_subst σ (fib_univ_ty U0 El0 U El uf e_uf Γ)
           (univ_kan U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
              U El uf e_uf Γ))
      = univ_kan U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc U El uf e_uf Δ.
  Proof.
    apply path_kanstr. intros n x xn r r' φ t b a m f p.
    refine (kan_transport_value U El (fib_univ_ty_subst U0 El0 U El uf e_uf σ) _ x xn r r' φ
              t b a (pagree_transport U El _ a) m f p @ _).
    refine (transport_El_code U El (fib_univ_ty_subst U0 El0 U El uf e_uf σ) (m; x m f)
              idpath _ @ _).
    (* Both are [ucomp_code] read along the weakening, of the pushed
       problem over [Γ] and of the problem over [Δ]. *)
    exact (ap (fun T : NatTrans (y (cube n)) (fib_presheaf U0 El0)
                 => (e_uf m)^-1 (T m (cat_comp f (cube_wk n))))
             (ucomp_code_val U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                U El uf e_uf (isnaturalel_push σ xn) xn r r' _ _ _ t b a
                (univ_push_val U0 El0 U El uf e_uf σ xn t)
                (univ_push_val U0 El0 U El uf e_uf σ xn b))).
  Qed.

  (** The universe is a type former of the cwf of fibrant types: it is
      stable under substitution. *)
  Theorem univ_fib_ty_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (pshpic : forall I : cart_cube, PiData U0 El0 cart_cube (y I) -> U0)
    (El_pshpic : forall (I : cart_cube) (W : PiData U0 El0 cart_cube (y I)),
        El0 (pshpic I W) <~> PiTm U0 El0 cart_cube W)
    (sigc : forall u : U0, (El0 u -> U0) -> U0)
    (El_sigc : forall (u : U0) (b : El0 u -> U0), El0 (sigc u b) <~> {x : El0 u & El0 (b x)})
    (idc : forall u : U0, El0 u -> El0 u -> U0)
    (El_idc : forall (u : U0) (x y : El0 u), El0 (idc u x y) <~> x = y)
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ Δ : Psh} (σ : NatTrans Δ Γ)
    : ty_subst (cwf_ty (fib_cwf U El)) σ
        (univ_fib_ty U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
           U El uf e_uf Γ)
      = univ_fib_ty U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
          U El uf e_uf Δ.
  Proof.
    exact (path_sigma' _ (fib_univ_ty_subst U0 El0 U El uf e_uf σ)
             (univ_kan_subst U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                U El uf e_uf σ)).
  Qed.

End UnivKanSubst.
