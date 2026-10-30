(** Coercion's equivalence structure in the universe's composite, along
    a map of cubes. For a tube [t] on [φ] and a cap [b] at [r] in the
    universe, over a natural line [x] at [[n + 1]], and
    [h : [k] → [n]], the structure [UnivCompStrs.ucomp_str_l] of the
    restricted problem, on [φh], has the extension and path of the
    original's on [φ], at lines whose points agree under [h], from
    inputs with the same values. Both structures are coercion's
    ([CoeEquivStr]) in a type decoded from the universe, carried along
    paths of types and maps ([EquivStrTransport]), so [UpartCoeSubst]
    compares them.

    Original over UnivCompStrs, UpartCoeSubst and EquivStrTransport,
    following Angiuli, Brunerie, Coquand, Harper, Hou and Licata,
    "Syntax and models of Cartesian cubical type theory", MSCS 31(4)
    (2021): page 428, where a filling rule "is also implicitly closed
    under substitution for the 'shape' context", and section 2.12,
    page 450, where the composite in the universe glues the
    equivalence of coercion on [α].

    Contents:
    1. The extension
    2. The path

    Layer: TypeTheory.
    Dependencies: UpartCoeSubst, UnivCompStrs, CoeFibPathDecode,
    CoeExtDecode, CoeEquivStr, EquivStrTransport, UnivCompMap, UnivCompType,
    UnivPartial, CpshMapJoin, CoeFibrePath, CoeExtend, CoeMap, LineEnds,
    FibDecode, FibUniverse, GlueEquivStr, KanSubst, KanPiApp,
    KanStructure, KanFamily, PresheafPartialMap, PresheafCofType,
    PresheafTypes, CubeCofibration, CubeSieve, CartesianCube; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType KanFamily KanStructure KanSubst KanPiApp PresheafPartialMap LineEnds CoeMap
  GlueEquivStr CoeExtend CoeFibrePath CoeEquivStr FibUniverse FibDecode UnivPartial
  UnivCompType CpshMapJoin UnivCompMap EquivStrTransport UnivCompStrs CoeExtDecode
  CoeFibPathDecode UpartCoeSubst.

Section UnivStrLSubst.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The extension *)

  (** At lines [z] on [φh] and [z'] on [φ] with [z' = z h], from inputs
      with the same values, the restricted problem's [ucomp_str_l] has
      the extension of the original's. *)
  Theorem ucomp_str_l_subst_el (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k)) (ds_cof (ds_pull φ h)))
                    (cube j)} (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z' m g).1 = cat_comp (z m g).1 h)
    (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath _ bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ) (ee' : IsFibrePath _ bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube j)) (u u' : ds_holds (ds_top (cube j)) f)
    : elv ((eqv_el (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold ucomp_str_l.
    rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
            @ (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
    (* Both are coercion's extension, from the inputs carried along. *)
    refine (coe_ext_upart_subst U0 El0 cofc El_cofc U El uf e_uf xn t h zn zn' pz r r' χ
              _ _ _ _ _ _ _ _ _ _ _ m f u u').
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ bb' m0 f0 q')^).
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ aa m0 f0 q @ pa m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ aa' m0 f0 q')^).
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ ωω' m0 f0 q')^).
  Qed.

  (** * 2. The path *)

  (** The same for the path. *)
  Theorem ucomp_str_l_subst_path (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k)) (ds_cof (ds_pull φ h)))
                    (cube j)} (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z' m g).1 = cat_comp (z m g).1 h)
    (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath _ bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ) (ee' : IsFibrePath _ bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube (S j)))
    (u u' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((eqv_path (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold ucomp_str_l.
    rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
            @ (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
    (* Both are coercion's fibre path, from the inputs carried along. *)
    refine (coe_fib_path_upart_subst U0 El0 cofc El_cofc U El uf e_uf xn t h zn zn' pz r r' χ
              _ _ _ _ _ _ _ _ _ _ _ m f u u').
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ bb' m0 f0 q')^).
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ aa m0 f0 q @ pa m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ aa' m0 f0 q')^).
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ ωω' m0 f0 q')^).
  Qed.

End UnivStrLSubst.
