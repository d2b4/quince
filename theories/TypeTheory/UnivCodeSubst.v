(** The universe's composite along a map of cubes. For a tube [t] on
    [φ] and a cap [b] at [r] in the universe, over a natural line [x]
    at [[n + 1]], and a map [h : [k] → [n]], the code
    [UnivCompGlue.ucomp_code] of the problem, read along [y h], is the
    code of the problem restricted along [h] ([ucomp_code_subst]); read
    along the weakening, the composite [UnivCompCap.ucomp_cap] of the
    restricted problem is the composite restricted along [h]
    ([ucomp_cap_subst]), the uniformity a Kan structure on the universe
    asks of it. A code along a substitution is the substituted code
    ([FibCodeSubst.fib_code_subst]), and the Glue type with its aligned
    structure along [y h] is the Glue type of the substituted data
    ([GlueAlignedSubst.glue_kan_aligned_subst]). Those data lie over
    [φ ∨ (r = r')] pulled back along [y h], equal to the restricted
    problem's cofibration [φh ∨ (rh = r'h)] by a path
    ([ucomp_cof_subst]), and [GlueAlignedPath.glue_aligned_path]
    compares them with the restricted problem's: the types by
    [UnivCompTypeSubst.ucomp_decode_subst] and [cap_end_decode_subst],
    the maps by [UnivCompMapSubst.ucomp_map_subst_at], the structures
    by [UnivGlueEqvSubst.glue_ucomp_equivstr_subst_el] and [_path].

    Original over UnivCompGlue, GlueAlignedPath and the comparisons
    above, following Cohen, Coquand, Huber and Mörtberg, arXiv
    1611.02108v1, p. 21, Definition 18: restriction in the semantic
    universe along [f] is substitution along [y f], and the composite
    there is a Glue type; and Angiuli, Brunerie, Coquand, Harper, Hou
    and Licata, "Syntax and models of Cartesian cubical type theory",
    MSCS 31(4) (2021), section 2.12, page 450, where the composite in
    the universe is that Glue type.

    Contents:
    1. The cofibrations along the map
    2. The code along the map
    3. The composite along the map

    Layer: TypeTheory.
    Dependencies: UnivCompCap, UnivCompGlue, UnivGlueEqvSubst,
    UnivCompMapSubst, UnivCompTypeSubst, GlueAlignedPath,
    GlueAlignedSubst, PresheafGlueSubst, GlueDataSubst,
    PresheafPartialMapSubst, UnivCompEquiv, UnivCompMap, UnivCompType,
    UnivPartial, FibCodeSubst, FibCode, FibUniverse, KanCwF,
    GlueAligned, GlueEquivStr, PresheafGlueAction, PresheafPartialMap,
    KanPiApp, KanSubst, KanStructure, KanFamily, PresheafCofType,
    PresheafPiData, PresheafCwF, PresheafTypes, CwF, CubeCofibration,
    CubeSieve, CartesianCube; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafPiData PresheafCofType KanFamily KanStructure KanSubst KanPiApp
  PresheafPartialMap PresheafGlueAction GlueEquivStr GlueAligned KanCwF FibUniverse FibCode
  FibCodeSubst UnivPartial UnivCompType UnivCompMap UnivCompEquiv PresheafPartialMapSubst
  GlueDataSubst PresheafGlueSubst GlueAlignedSubst GlueAlignedPath UnivCompTypeSubst
  UnivCompMapSubst UnivGlueEqvSubst UnivCompGlue UnivCompCap.

Section UnivCodeSubst.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The cofibrations along the map *)

  (** [φ ∨ (r = r')] along [y h] is [φh ∨ (rh = r'h)]. *)
  Lemma ucomp_cof_subst {k n : nat} (h : hom (cube k) (cube n)) (φ : DSieve (cube n))
    (r r' : dim_term n)
    : nattrans_comp (yoneda_mor cart_cube h) (ds_cof (ds_or φ (ds_eq r r')))
      = ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h))).
  Proof.
    refine (_ @ ap ds_cof (ucomp_sieve_pull h φ r r')).
    apply path_nattrans; intro m. apply path_forall; intro f.
    exact (ap10 (ds_pull_comp _ _ _ h f) _).
  Qed.

  (** The cast along that path, after [f ↦ f h], is [ucomp_restr]. *)
  Lemma restr_cast_ucomp (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    {k n : nat} (h : hom (cube k) (cube n)) (φ : DSieve (cube n)) (r r' : dim_term n)
    : nattrans_comp (restr_cast U0 El0 cofc El_cofc (ucomp_cof_subst h φ r r'))
        (psh_restrict_mor U0 El0 cofc El_cofc (yoneda_mor cart_cube h)
           (ds_cof (ds_or φ (ds_eq r r'))))
      = ucomp_restr U0 El0 cofc El_cofc h φ r r'.
  Proof.
    assert (hp : forall b, IsHProp (El0 (cofc b)))
      by (intro b; exact (istrunc_equiv_istrunc _ (El_cofc b)^-1)).
    apply path_nattrans; intro m. apply path_forall; intro z. apply path_sigma_hprop.
    exact (ap (fun g => cat_comp g h) (restr_cast_point U0 El0 cofc El_cofc _ m z)).
  Qed.

  (** Along [y h] and the cast, the composite's fibrant type is the
      restricted problem's. *)
  Lemma ucomp_ty_cast_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    : ty_subst (cwf_ty (fib_cwf U0 El0)) (restr_cast U0 El0 cofc El_cofc (ucomp_cof_subst h φ r r'))
        ((psh_ty_mor U0 El0 cart_cube
            (psh_restrict_mor U0 El0 cofc El_cofc (yoneda_mor cart_cube h)
               (ds_cof (ds_or φ (ds_eq r r'))))
            (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a);
          kan_subst (psh_restrict_mor U0 El0 cofc El_cofc (yoneda_mor cart_cube h)
                       (ds_cof (ds_or φ (ds_eq r r'))))
            (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
            (ucomp_kan U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
         : cwf_ty (fib_cwf U0 El0) _)
      = (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
           (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
           (pagree_tube_cap h a);
         ucomp_kan U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
           (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
           (pagree_tube_cap h a)).
  Proof.
    refine (_ @ ucomp_decode_subst U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h).
    refine ((ty_subst_comp (cwf_ty (fib_cwf U0 El0)) _ _
               (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a;
                ucomp_kan U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))^ @ _).
    exact (ap (fun σ => ty_subst (cwf_ty (fib_cwf U0 El0)) σ
                          (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a;
                           ucomp_kan U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
             (restr_cast_ucomp U0 El0 cofc El_cofc h φ r r')).
  Qed.

  (** A family of maps at two equal indices. *)
  Lemma elv_fam_path (U0 : HSet) (El0 : U0 -> HSet) {D : Type} (X Y : D -> U0)
    (F : forall d : D, El0 (X d) -> El0 (Y d)) {d d' : D} (e : d = d') (u : El0 (X d))
    : elv (F d u) = elv (F d' (transport (fun d0 => El0 (X d0)) e u)).
  Proof. destruct e. reflexivity. Qed.

  (** The Glue map along [y h] has the values of the restricted
      problem's at points with the same map. *)
  Lemma ucomp_map_cast_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    (m : cart_cube)
    (z : psh_restrict U0 El0 cofc El_cofc (y (cube k))
           (nattrans_comp (yoneda_mor cart_cube h) (ds_cof (ds_or φ (ds_eq r r')))) m)
    (z' : psh_restrict U0 El0 cofc El_cofc (y (cube k))
            (ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)))) m)
    (pz : z.1 = z'.1) u u' (eu : elv u = elv u')
    : elv ((partial_map_subst U0 El0 cofc El_cofc (yoneda_mor cart_cube h)
              (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)).1 (m; z) u)
      = elv ((ucomp_map U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
           (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
           (pagree_tube_cap h a)).1 (m; z') u').
  Proof.
    assert (hp : forall c, IsHProp (El0 (cofc c)))
      by (intro c; exact (istrunc_equiv_istrunc _ (El_cofc c)^-1)).
    pose (hf' := transport (fun g => ds_holds (ds_or φ (ds_eq r r')) (cat_comp g h)) pz
                   (cof_holds U0 El0 cofc El_cofc _
                      (psh_restrict_mor U0 El0 cofc El_cofc (yoneda_mor cart_cube h) _ m z))).
    pose (e := ap (fun zz => (m; zz) : elements (psh_restrict U0 El0 cofc El_cofc (y (cube n))
                                                  (ds_cof (ds_or φ (ds_eq r r')))))
                 (path_sigma_hprop
                    (psh_restrict_mor U0 El0 cofc El_cofc (yoneda_mor cart_cube h) _ m z)
                    (cof_point U0 El0 cofc El_cofc _ (cat_comp z'.1 h) hf')
                    (ap (fun g => cat_comp g h) pz))).
    pose (e' := ap (fun zz => (m; zz) : elements (psh_restrict U0 El0 cofc El_cofc (y (cube k))
                                                   (ds_cof (ds_or (ds_pull φ h)
                                                      (ds_eq (dim_subst r h) (dim_subst r' h))))))
                  (path_sigma_hprop z' (cof_point U0 El0 cofc El_cofc _ z'.1
                                          (cof_holds U0 El0 cofc El_cofc _ z'))
                     idpath)).
    refine (elv_fam_path U0 El0 _ _ (fun d => (ucomp_map U0 El0 cofc El_cofc U El uf e_uf
                                                 xn r r' t b a).1 d) e u @ _
            @ (elv_fam_path U0 El0 _ _ (fun d => (ucomp_map U0 El0 cofc El_cofc U El uf e_uf
                                                    (isnaturalel_restrict (cube_lift h) xn)
           (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
           (pagree_tube_cap h a)).1 d) e' u')^).
    symmetry.
    refine (ucomp_map_subst_at U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h m z'.1
              (cof_holds U0 El0 cofc El_cofc _ z') hf' _ _ _).
    exact (elv_transport _ e' u' @ eu^ @ (elv_transport _ e u)^).
  Qed.

  (** * 2. The code along the map *)

  (** [ucomp_code] along [y h] is the restricted problem's. *)
  Theorem ucomp_code_subst (U0 : HSet) (El0 : U0 -> HSet)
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
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    : nattrans_comp (yoneda_mor cart_cube h)
        (ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
           U El uf e_uf xn r r' t b a)
      = ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
          U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
           (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
           (pagree_tube_cap h a).
  Proof.
    refine ((fib_code_subst (yoneda_mor cart_cube h) _ _)^ @ _).
    refine (ap (fun B : cwf_ty (fib_cwf U0 El0) _ => fib_code U0 El0 B.1 B.2)
              (x := (_; _)) (y := (_; _)) _).
    refine (path_sigma' _ (glue_ty_subst U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc
                             idc El_idc (yoneda_mor cart_cube h)
                             (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
              (glue_kan_aligned_subst (yoneda_mor cart_cube h)
                 (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                 (cap_end_kan U0 El0 U El uf e_uf xn r b)
                 (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                 (ucomp_kan U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)) @ _).
    refine (glue_aligned_path U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
              (ucomp_cof_subst h φ r r') _ _ _ _ _ _ _ _
              (ucomp_ty_cast_subst U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h)
              (cap_end_decode_subst U0 El0 U El uf e_uf xn r b h) _ _ _).
    - exact (ucomp_map_cast_subst U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h).
    - intros j x0 xn0 z zn pz χ bb aa ωω ee bb' aa' ωω' ee' pb pa pω m f u u'.
      exact (glue_ucomp_equivstr_subst_el U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h
               xn0 zn pz χ bb aa ωω ee bb' aa' ωω' ee' pb pa pω m f u u').
    - intros j x0 xn0 z zn pz χ bb aa ωω ee bb' aa' ωω' ee' pb pa pω m f u u'.
      exact (glue_ucomp_equivstr_subst_path U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h
               xn0 zn pz χ bb aa ωω ee bb' aa' ωω' ee' pb pa pω m f u u').
  Qed.

  (** * 3. The composite along the map *)

  (** The composite of the restricted problem is the composite
      restricted along [h]. *)
  Theorem ucomp_cap_subst (U0 : HSet) (El0 : U0 -> HSet)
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
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    : ucomp_cap U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
        U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
           (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
           (pagree_tube_cap h a)
      = cap_restrict h (ucomp_cap U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                          U El uf e_uf xn r r' t b a).
  Proof.
    apply path_pfam; intros m f p. apply (ap (e_uf m)^-1).
    refine ((ap (fun T : NatTrans (y (cube k)) (fib_presheaf U0 El0)
                 => T m (cat_comp f (cube_wk k)))
               (ucomp_code_subst U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                  U El uf e_uf xn r r' t b a h))^ @ _).
    exact (ap (ucomp_code U0 El0 cofc El_cofc pshpic El_pshpic sigc El_sigc idc El_idc
                 U El uf e_uf xn r r' t b a m)
             ((assoc _ _ _)^ @ ap (cat_comp f) (cube_lift_wk h)^ @ assoc _ _ _)).
  Qed.

End UnivCodeSubst.
