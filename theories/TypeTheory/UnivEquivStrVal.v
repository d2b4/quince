(** The universe's composite's equivalence structure by values. Take
    two problems in the universe over the same [n], [φ], [r] and [r'],
    one over a natural line [x1] in a context [Γ1], the other over [x2]
    in [Γ2], whose tubes have the same values, and whose caps do too.
    The two structures [UnivCompEquiv.ucomp_equivstr] on
    [φ ∨ (r = r')] have the same extensions and paths at lines whose
    points agree, from inputs with the same values
    ([ucomp_equivstr_val_el], [ucomp_equivstr_val_path]). This is the
    hypothesis form of [GlueAlignedPath.glue_aligned_path] for two such
    structures over one context. Both are joins of two structures
    ([EquivStrJoin]); at a line whose centre lies on [φ] both are
    coercion's ([UnivStrLVal]), and on [r = r'] both are the identity's
    ([UnivStrRVal]).

    Original over UnivCompEquiv, UnivStrLVal, UnivStrRVal and
    EquivStrSides, following Angiuli, Brunerie, Coquand, Harper, Hou
    and Licata, "Syntax and models of Cartesian cubical type theory",
    MSCS 31(4) (2021), section 2.12, page 450, where the composite in
    the universe glues coercion on [α] and the identity on [r = r'],
    and Cohen, Coquand, Huber and Mörtberg, arXiv 1611.02108v1, p. 21,
    where the universe's composition structure is to be a fibrant type
    in every context.

    Contents:
    1. The joined structure by values

    Layer: TypeTheory.
    Dependencies: UnivStrLVal, UnivStrRVal, UnivCompEquiv,
    UnivCompStrs, EquivStrJoin, EquivStrSides, EquivStrSubst,
    EquivStrTransport, FibDecodeComp, UnivCompMap, CpshMapJoin,
    UnivCompType, UnivPartial, FibDecode, FibUniverse, IdEquivStr,
    CoeExtend, GlueEquivStr, CoeMap, LineEnds, PresheafPartialMap,
    KanPiApp, KanSubst, KanStructure, KanFamily, PresheafCofType,
    PresheafTypes, CubeCofibration, CubeSieve, CartesianCube; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType KanFamily KanStructure KanSubst KanPiApp PresheafPartialMap LineEnds CoeMap
  GlueEquivStr CoeExtend IdEquivStr FibUniverse FibDecode UnivPartial UnivCompType CpshMapJoin
  UnivCompMap EquivStrTransport EquivStrSubst EquivStrSides EquivStrJoin FibDecodeComp
  UnivCompStrs UnivCompEquiv UnivStrLVal UnivStrRVal.

Section UnivEquivStrVal.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The joined structure by values *)

  (** At lines [z] and [z'] on [φ ∨ (r = r')] with the same points,
      from inputs with the same values, the two problems'
      [ucomp_equivstr] have the same extension. *)
  Theorem ucomp_equivstr_val_el (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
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
    {j : nat}
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n))
                        (ds_cof (ds_or φ (ds_eq r r')))) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n))
                         (ds_cof (ds_or φ (ds_eq r r')))) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z m g).1 = (z' m g).1)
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
    : elv ((eqv_el (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    pose (c0 := z (cube j) (cat_id _)).
    destruct (fst (ds_holds_or _ _ _) (cof_holds U0 El0 cofc El_cofc _ c0)) as [p|p];
      pose (p' := transport (ds_holds _) (pz (cube j) (cat_id _)) p).
    - (* On [φ] both are coercion's. *)
      refine (ap (fun w => elv (w.1 m f u))
                (join_el_l U0 El0 cofc El_cofc
                   (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
                   z zn p χ bb aa ωω ee) @ _
              @ (ap (fun w => elv (w.1 m f u'))
                   (join_el_l U0 El0 cofc El_cofc
                      (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                      z' zn' p' χ bb' aa' ωω' ee'))^).
      refine (elv_sub_el U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_sub_el U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
      refine (ucomp_str_l_val_el U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r r' t1 b1 a1
                t2 b2 a2 pt (isnaturalel_l U0 El0 cofc El_cofc zn p)
                (isnaturalel_l U0 El0 cofc El_cofc zn' p') pz χ _ _ _ _ _ _ _ _ _ _ _ m f u u').
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ bb' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ aa m0 f0 q @ pa m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ aa' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_tube_line U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
               @ (elv_tube_line U0 El0 _ ωω' m0 f0 q')^).
    - (* On [r = r'] both are the identity's. *)
      refine (ap (fun w => elv (w.1 m f u))
                (join_el_r U0 El0 cofc El_cofc
                   (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
                   z zn p χ bb aa ωω ee) @ _
              @ (ap (fun w => elv (w.1 m f u'))
                   (join_el_r U0 El0 cofc El_cofc
                      (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                      z' zn' p' χ bb' aa' ωω' ee'))^).
      refine (elv_sub_el U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_sub_el U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
      refine (ucomp_str_r_val_el U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r r' t1 b1 a1
                t2 b2 a2 pcap (isnaturalel_r U0 El0 cofc El_cofc zn p)
                (isnaturalel_r U0 El0 cofc El_cofc zn' p') pz χ _ _ _ _ _ _ _ _ _ _ _ m f u u').
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ bb' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ aa m0 f0 q @ pa m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ aa' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_tube_line U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
               @ (elv_tube_line U0 El0 _ ωω' m0 f0 q')^).
  Qed.

  (** The same for the path. *)
  Theorem ucomp_equivstr_val_path (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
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
    {j : nat}
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n))
                        (ds_cof (ds_or φ (ds_eq r r')))) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n))
                         (ds_cof (ds_or φ (ds_eq r r')))) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z m g).1 = (z' m g).1)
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
    : elv ((eqv_path (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    pose (c0 := z (cube j) (cat_id _)).
    destruct (fst (ds_holds_or _ _ _) (cof_holds U0 El0 cofc El_cofc _ c0)) as [p|p];
      pose (p' := transport (ds_holds _) (pz (cube j) (cat_id _)) p).
    - (* On [φ] both are coercion's. *)
      refine (ap (fun w => elv (w.1 m f u))
                (join_path_l U0 El0 cofc El_cofc
                   (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
                   z zn p χ bb aa ωω ee) @ _
              @ (ap (fun w => elv (w.1 m f u'))
                   (join_path_l U0 El0 cofc El_cofc
                      (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                      z' zn' p' χ bb' aa' ωω' ee'))^).
      refine (elv_sub_path U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_sub_path U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
      refine (ucomp_str_l_val_path U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r r' t1 b1 a1
                t2 b2 a2 pt (isnaturalel_l U0 El0 cofc El_cofc zn p)
                (isnaturalel_l U0 El0 cofc El_cofc zn' p') pz χ _ _ _ _ _ _ _ _ _ _ _ m f u u').
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ bb' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ aa m0 f0 q @ pa m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ aa' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_tube_line U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
               @ (elv_tube_line U0 El0 _ ωω' m0 f0 q')^).
    - (* On [r = r'] both are the identity's. *)
      refine (ap (fun w => elv (w.1 m f u))
                (join_path_r U0 El0 cofc El_cofc
                   (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
                   z zn p χ bb aa ωω ee) @ _
              @ (ap (fun w => elv (w.1 m f u'))
                   (join_path_r U0 El0 cofc El_cofc
                      (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                      z' zn' p' χ bb' aa' ωω' ee'))^).
      refine (elv_sub_path U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_sub_path U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
      refine (ucomp_str_r_val_path U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r r' t1 b1 a1
                t2 b2 a2 pcap (isnaturalel_r U0 El0 cofc El_cofc zn p)
                (isnaturalel_r U0 El0 cofc El_cofc zn' p') pz χ _ _ _ _ _ _ _ _ _ _ _ m f u u').
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ bb' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ aa m0 f0 q @ pa m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ aa' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_tube_line U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
               @ (elv_tube_line U0 El0 _ ωω' m0 f0 q')^).
  Qed.

End UnivEquivStrVal.
