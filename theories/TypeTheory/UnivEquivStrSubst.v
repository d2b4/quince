(** The universe's composite's equivalence structure along a map of
    cubes. For a tube [t] on [φ] and a cap [b] at [r] in the universe,
    over a natural line [x] at [[n + 1]], and [h : [k] → [n]], the
    structure [UnivCompEquiv.ucomp_equivstr] of the restricted problem,
    on [φh ∨ (rh = r'h)], has the extension and path of the original's
    on [φ ∨ (r = r')], at lines whose points agree under [h], from
    inputs with the same values. Both are joins of two structures
    ([EquivStrJoin]); at a line whose centre lies on [φh], the point
    under [h] lies on [φ] and both are coercion's ([UnivStrLSubst]), and
    on [rh = r'h] both are the identity's ([UnivStrRSubst]).

    Original over UnivCompEquiv, UnivStrLSubst, UnivStrRSubst and
    EquivStrSides, following Angiuli, Brunerie, Coquand, Harper, Hou
    and Licata, "Syntax and models of Cartesian cubical type theory",
    MSCS 31(4) (2021), section 2.12, page 450, where the composite in
    the universe glues coercion on [α] and the identity on [r = r'].

    Contents:
    1. The joined structure along the map

    Layer: TypeTheory.
    Dependencies: UnivStrLSubst, UnivStrRSubst, UnivCompEquiv,
    UnivCompStrs, EquivStrJoin, EquivStrSides, EquivStrSubst,
    EquivStrTransport, UnivCompMap, CpshMapJoin, UnivCompTypeSubst,
    UnivCompType, UnivPartial, FibDecodeComp, FibDecode, FibUniverse,
    IdEquivStr, CoeExtend, GlueEquivStr, CoeMap, LineEnds,
    PresheafPartialMap, KanPiApp, KanSubst, KanStructure, KanFamily,
    PresheafCofType, PresheafTypes, CubeCofibration, CubeSieve,
    CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, Yoneda, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType KanFamily KanStructure KanSubst KanPiApp PresheafPartialMap LineEnds CoeMap
  GlueEquivStr CoeExtend IdEquivStr FibUniverse FibDecode FibDecodeComp UnivPartial UnivCompType
  UnivCompTypeSubst CpshMapJoin UnivCompMap EquivStrTransport EquivStrSubst EquivStrSides
  EquivStrJoin UnivCompStrs UnivCompEquiv UnivStrLSubst UnivStrRSubst.

Section UnivEquivStrSubst.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The joined structure along the map *)

  (** At lines [z] on [φh ∨ (rh = r'h)] and [z'] on [φ ∨ (r = r')] with
      [z' = z h], from inputs with the same values, the restricted
      problem's [ucomp_equivstr] has the extension of the original's. *)
  Theorem ucomp_equivstr_subst_el (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {j : nat}
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                        (ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)))))
           (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n))
                         (ds_cof (ds_or φ (ds_eq r r')))) (cube j)}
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
    : elv ((eqv_el (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    pose (c0 := z (cube j) (cat_id _)).
    destruct (fst (ds_holds_or _ _ _) (cof_holds U0 El0 cofc El_cofc _ c0)) as [p|p].
    - pose (p' := transport (ds_holds φ) (pz (cube j) (cat_id _))^ p
                  : ds_holds φ (z' (cube j) (cat_id _)).1).
      (* On [φh], and so on [φ] at [z'], both are coercion's. *)
      refine (ap (fun w => elv (w.1 m f u))
                (join_el_l U0 El0 cofc El_cofc
                   (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                   z zn p χ bb aa ωω ee) @ _
              @ (ap (fun w => elv (w.1 m f u'))
                   (join_el_l U0 El0 cofc El_cofc
                      (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                      z' zn' p' χ bb' aa' ωω' ee'))^).
      refine (elv_sub_el U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_sub_el U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
      refine (ucomp_str_l_subst_el U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h
                (isnaturalel_l U0 El0 cofc El_cofc zn p) (isnaturalel_l U0 El0 cofc El_cofc zn' p')
                pz χ _ _ _ _ _ _ _ _ _ _ _ m f u u').
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ bb' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ aa m0 f0 q @ pa m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ aa' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_tube_line U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
               @ (elv_tube_line U0 El0 _ ωω' m0 f0 q')^).
    - pose (p' := transport (ds_holds (ds_eq r r')) (pz (cube j) (cat_id _))^
                    (transport (fun S0 => ds_holds S0 c0.1) (ds_pull_eq r r' h)^ p)
                  : ds_holds (ds_eq r r') (z' (cube j) (cat_id _)).1).
      (* On [rh = r'h], and so on [r = r'] at [z'], both are the identity's. *)
      refine (ap (fun w => elv (w.1 m f u))
                (join_el_r U0 El0 cofc El_cofc
                   (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                   z zn p χ bb aa ωω ee) @ _
              @ (ap (fun w => elv (w.1 m f u'))
                   (join_el_r U0 El0 cofc El_cofc
                      (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                      z' zn' p' χ bb' aa' ωω' ee'))^).
      refine (elv_sub_el U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_sub_el U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
      refine (ucomp_str_r_subst_el U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h
                (isnaturalel_r U0 El0 cofc El_cofc zn p) (isnaturalel_r U0 El0 cofc El_cofc zn' p')
                pz χ _ _ _ _ _ _ _ _ _ _ _ m f u u').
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
  Theorem ucomp_equivstr_subst_path (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {j : nat}
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                        (ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)))))
           (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n))
                         (ds_cof (ds_or φ (ds_eq r r')))) (cube j)}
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
    : elv ((eqv_path (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    pose (c0 := z (cube j) (cat_id _)).
    destruct (fst (ds_holds_or _ _ _) (cof_holds U0 El0 cofc El_cofc _ c0)) as [p|p].
    - pose (p' := transport (ds_holds φ) (pz (cube j) (cat_id _))^ p
                  : ds_holds φ (z' (cube j) (cat_id _)).1).
      (* On [φh], and so on [φ] at [z'], both are coercion's. *)
      refine (ap (fun w => elv (w.1 m f u))
                (join_path_l U0 El0 cofc El_cofc
                   (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                   z zn p χ bb aa ωω ee) @ _
              @ (ap (fun w => elv (w.1 m f u'))
                   (join_path_l U0 El0 cofc El_cofc
                      (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                      z' zn' p' χ bb' aa' ωω' ee'))^).
      refine (elv_sub_path U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_sub_path U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
      refine (ucomp_str_l_subst_path U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h
                (isnaturalel_l U0 El0 cofc El_cofc zn p) (isnaturalel_l U0 El0 cofc El_cofc zn' p')
                pz χ _ _ _ _ _ _ _ _ _ _ _ m f u u').
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ bb' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_pfam_line U0 El0 _ aa m0 f0 q @ pa m0 f0 q q'
               @ (elv_pfam_line U0 El0 _ aa' m0 f0 q')^).
      + intros m0 f0 q q'.
        exact (elv_tube_line U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
               @ (elv_tube_line U0 El0 _ ωω' m0 f0 q')^).
    - pose (p' := transport (ds_holds (ds_eq r r')) (pz (cube j) (cat_id _))^
                    (transport (fun S0 => ds_holds S0 c0.1) (ds_pull_eq r r' h)^ p)
                  : ds_holds (ds_eq r r') (z' (cube j) (cat_id _)).1).
      (* On [rh = r'h], and so on [r = r'] at [z'], both are the identity's. *)
      refine (ap (fun w => elv (w.1 m f u))
                (join_path_r U0 El0 cofc El_cofc
                   (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                   z zn p χ bb aa ωω ee) @ _
              @ (ap (fun w => elv (w.1 m f u'))
                   (join_path_r U0 El0 cofc El_cofc
                      (ucomp_strs_agree U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                      z' zn' p' χ bb' aa' ωω' ee'))^).
      refine (elv_sub_path U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
              @ (elv_sub_path U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
      refine (ucomp_str_r_subst_path U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h
                (isnaturalel_r U0 El0 cofc El_cofc zn p) (isnaturalel_r U0 El0 cofc El_cofc zn' p')
                pz χ _ _ _ _ _ _ _ _ _ _ _ m f u u').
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

End UnivEquivStrSubst.
