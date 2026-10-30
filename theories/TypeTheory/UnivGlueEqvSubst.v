(** The universe's composite's equivalence structure under a
    substitution of Glue data along a map of cubes. For a tube [t] on
    [φ] and a cap [b] at [r] in the universe, over a natural line [x]
    at [[n + 1]], and [h : [k] → [n]], the structure
    [GlueDataSubst.glue_eqv_subst] of [UnivCompEquiv.ucomp_equivstr]
    along [y h], the structure the Glue type of the composite carries
    after substitution, has the extension and path of the restricted
    problem's [ucomp_equivstr], at lines with the same points, from
    inputs with the same values. [glue_eqv_subst] is [eqv_subst] carried
    along paths of types and maps ([EquivStrTransport]), and [eqv_subst]
    reads the structure at the pushed line, so [UnivEquivStrSubst]
    compares them.

    Original over GlueDataSubst, GlueEquivSubst and UnivEquivStrSubst,
    following Angiuli, Brunerie, Coquand, Harper, Hou and Licata,
    "Syntax and models of Cartesian cubical type theory", MSCS 31(4)
    (2021), section 2.12, page 450, where the composite in the universe
    is a Glue type, and Cohen, Coquand, Huber and Mörtberg, "Cubical
    type theory: a constructive interpretation of the univalence
    axiom", arXiv 1611.02108v1, page 21: an equivalence structure
    satisfies [(e_ν(ρ, φ, b, a, ω))f = e_ν(ρf, φf, bf, af, ωf)], and
    (Definition 18) restriction in the semantic universe along
    [f : J → I] "is simply substitution along y f".

    Contents:
    1. The extension
    2. The path

    Layer: TypeTheory.
    Dependencies: UnivEquivStrSubst, GlueDataSubst, GlueEquivSubst,
    PresheafPartialMapSubst, UnivCompEquiv, UnivCompStrs, EquivStrJoin,
    EquivStrSides, EquivStrSubst, EquivStrTransport, UnivCompMap,
    CpshMapJoin, UnivCompType, UnivPartial, FibDecode, FibUniverse,
    GlueEquivStr, CoeMap, LineEnds, PresheafPartialMap, KanPiApp,
    KanSubst, KanStructure, KanFamily, PresheafCofType, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda,
    RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType KanFamily KanStructure KanSubst KanPiApp PresheafPartialMap LineEnds CoeMap
  GlueEquivStr FibUniverse FibDecode UnivPartial UnivCompType CpshMapJoin UnivCompMap
  EquivStrTransport EquivStrSubst EquivStrSides EquivStrJoin UnivCompStrs UnivCompEquiv
  PresheafPartialMapSubst GlueEquivSubst GlueDataSubst UnivEquivStrSubst.

Section UnivGlueEqvSubst.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The extension *)

  (** [eqv_subst σ] of the original's structure, at [x0] with
      [σ x0 = z h], from inputs with the same values, has the extension
      of the restricted problem's at [z]. *)
  Lemma eqv_subst_ucomp_equivstr_el (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {Θ : Psh}
    (σ : NatTrans Θ (psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_or φ (ds_eq r r')))))
    {j : nat} {x0 : GenEl (Γ := Θ) (cube j)} (xn0 : IsNaturalEl x0)
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                        (ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)))))
           (cube j)}
    (zn : IsNaturalEl z)
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (σ m (x0 m g)).1 = cat_comp (z m g).1 h)
    (χ : DSieve (cube j))
    (bb : PFam _ x0 (ds_top (cube j))) (aa : PFam _ x0 χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) x0) χ)
    (ee : IsFibrePath _ bb aa ωω)
    (bb' : PFam _ z (ds_top (cube j))) (aa' : PFam _ z χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z) χ) (ee' : IsFibrePath _ bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube j)) (u u' : ds_holds (ds_top (cube j)) f)
    : elv ((eqv_el (eqv_subst σ (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
              x0 xn0 χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf
                        (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                        (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                z zn χ bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (ucomp_equivstr_subst_el U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h zn
             (isnaturalel_push σ xn0) pz χ bb' aa' ωω' ee'
             (pfam_push σ _ xn0 bb) (pfam_push σ _ xn0 aa)
             (pfam_push σ _ (isnaturalel_restrict _ xn0) ωω) (isfibrepath_push σ xn0 ee)
             (fun m0 f0 q q' => (pb m0 f0 q' q)^) (fun m0 f0 q q' => (pa m0 f0 q' q)^)
             (fun m0 f0 q q' => (pω m0 f0 q' q)^) m f u' u)^.
  Qed.

  (** [glue_eqv_subst] of the original's structure along [y h], at [x0]
      with the points of [z], has the extension of the restricted
      problem's at [z]. *)
  Theorem glue_ucomp_equivstr_subst_el (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {j : nat}
    {x0 : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                         (nattrans_comp (yoneda_mor cart_cube h) (ds_cof (ds_or φ (ds_eq r r')))))
            (cube j)}
    (xn0 : IsNaturalEl x0)
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                        (ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)))))
           (cube j)}
    (zn : IsNaturalEl z)
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (x0 m g).1 = (z m g).1)
    (χ : DSieve (cube j))
    (bb : PFam _ x0 (ds_top (cube j))) (aa : PFam _ x0 χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) x0) χ)
    (ee : IsFibrePath _ bb aa ωω)
    (bb' : PFam _ z (ds_top (cube j))) (aa' : PFam _ z χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z) χ) (ee' : IsFibrePath _ bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube j)) (u u' : ds_holds (ds_top (cube j)) f)
    : elv ((eqv_el (glue_eqv_subst (yoneda_mor cart_cube h)
                      (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a
                       : PshPartialMap U0 El0 cofc El_cofc _ _
                           (cap_end_ty U0 El0 U El uf e_uf xn r b))
                      (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
              x0 xn0 χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf
                        (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                        (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                z zn χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold glue_eqv_subst.
    rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _).
    (* [eqv_subst] of the original's structure, from the inputs carried along. *)
    refine (eqv_subst_ucomp_equivstr_el U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h _ xn0 zn
              (fun m0 g => ap (fun c => cat_comp c h) (pz m0 g)) χ _ _ _ _ bb' aa' ωω' ee'
              _ _ _ m f u u').
    - intros m0 f0 q q'. exact (elv_pfam_ty U0 El0 _ bb m0 f0 q @ pb m0 f0 q q').
    - intros m0 f0 q q'. exact (elv_pfam_ty U0 El0 _ aa m0 f0 q @ pa m0 f0 q q').
    - intros m0 f0 q q'. exact (elv_pfam_ty U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q').
  Qed.

  (** * 2. The path *)

  (** The same for the path. *)
  Lemma eqv_subst_ucomp_equivstr_path (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {Θ : Psh}
    (σ : NatTrans Θ (psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_or φ (ds_eq r r')))))
    {j : nat} {x0 : GenEl (Γ := Θ) (cube j)} (xn0 : IsNaturalEl x0)
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                        (ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)))))
           (cube j)}
    (zn : IsNaturalEl z)
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (σ m (x0 m g)).1 = cat_comp (z m g).1 h)
    (χ : DSieve (cube j))
    (bb : PFam _ x0 (ds_top (cube j))) (aa : PFam _ x0 χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) x0) χ)
    (ee : IsFibrePath _ bb aa ωω)
    (bb' : PFam _ z (ds_top (cube j))) (aa' : PFam _ z χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z) χ) (ee' : IsFibrePath _ bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube (S j)))
    (u u' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((eqv_path (eqv_subst σ (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
              x0 xn0 χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf
                        (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                        (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                z zn χ bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (ucomp_equivstr_subst_path U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h zn
             (isnaturalel_push σ xn0) pz χ bb' aa' ωω' ee'
             (pfam_push σ _ xn0 bb) (pfam_push σ _ xn0 aa)
             (pfam_push σ _ (isnaturalel_restrict _ xn0) ωω) (isfibrepath_push σ xn0 ee)
             (fun m0 f0 q q' => (pb m0 f0 q' q)^) (fun m0 f0 q q' => (pa m0 f0 q' q)^)
             (fun m0 f0 q q' => (pω m0 f0 q' q)^) m f u' u)^.
  Qed.

  Theorem glue_ucomp_equivstr_subst_path (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {j : nat}
    {x0 : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                         (nattrans_comp (yoneda_mor cart_cube h) (ds_cof (ds_or φ (ds_eq r r')))))
            (cube j)}
    (xn0 : IsNaturalEl x0)
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                        (ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)))))
           (cube j)}
    (zn : IsNaturalEl z)
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (x0 m g).1 = (z m g).1)
    (χ : DSieve (cube j))
    (bb : PFam _ x0 (ds_top (cube j))) (aa : PFam _ x0 χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) x0) χ)
    (ee : IsFibrePath _ bb aa ωω)
    (bb' : PFam _ z (ds_top (cube j))) (aa' : PFam _ z χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z) χ) (ee' : IsFibrePath _ bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube (S j)))
    (u u' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((eqv_path (glue_eqv_subst (yoneda_mor cart_cube h)
                      (ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a
                       : PshPartialMap U0 El0 cofc El_cofc _ _
                           (cap_end_ty U0 El0 U El uf e_uf xn r b))
                      (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
              x0 xn0 χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (ucomp_equivstr U0 El0 cofc El_cofc U El uf e_uf
                        (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                        (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                z zn χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold glue_eqv_subst.
    rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _).
    (* [eqv_subst] of the original's structure, from the inputs carried along. *)
    refine (eqv_subst_ucomp_equivstr_path U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a h _ xn0 zn
              (fun m0 g => ap (fun c => cat_comp c h) (pz m0 g)) χ _ _ _ _ bb' aa' ωω' ee'
              _ _ _ m f u u').
    - intros m0 f0 q q'. exact (elv_pfam_ty U0 El0 _ bb m0 f0 q @ pb m0 f0 q q').
    - intros m0 f0 q q'. exact (elv_pfam_ty U0 El0 _ aa m0 f0 q @ pa m0 f0 q q').
    - intros m0 f0 q q'. exact (elv_pfam_ty U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q').
  Qed.

End UnivGlueEqvSubst.
