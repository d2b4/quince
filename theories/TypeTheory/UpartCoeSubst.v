(** Coercion in the universe's partial types along a map of cubes. For
    a tube [t] on [φ] in the universe, over a natural line [x] at
    [[n + 1]], and [h : [k] → [n]], the lines [cube_line (φh)] at [z]
    and [cube_line φ] at [z'], where [z' = z h], have the same points in
    the restricted tube and in [t] ([upart_line_subst]). So coercion's
    extension and fibre path in the two decoded types
    [UnivPartial.upart_ty], from [s'h] to [sh] and from [s'] to [s],
    have the same values from inputs with the same values
    ([coe_ext_upart_subst], [coe_fib_path_upart_subst]), by
    [CoeExtDecode] and [CoeFibPathDecode].

    Original over UnivPartial, CoeExtDecode and CoeFibPathDecode,
    following Angiuli, Brunerie, Coquand, Harper, Hou and Licata,
    "Syntax and models of Cartesian cubical type theory", MSCS 31(4)
    (2021), page 428, where a filling rule "is also implicitly closed
    under substitution for the 'shape' context".

    Contents:
    1. Coercion along the two lines

    Layer: TypeTheory.
    Dependencies: CoeFibPathDecode, CoeExtDecode, CoeFibrePath,
    CoeExtend, CoeMap, LineEnds, UnivCompType, UnivPartial, FibDecode,
    FibUniverse, GlueEquivStr, KanSubst, KanPiApp, KanStructure,
    KanFamily, PresheafCofType, PresheafTypes, CubeCofibration,
    CubeSieve, CartesianCube; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda, RelativeKleisli;
    HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType KanFamily KanStructure KanSubst KanPiApp LineEnds CoeMap GlueEquivStr
  CoeExtend CoeFibrePath FibUniverse FibDecode UnivPartial UnivCompType CoeExtDecode
  CoeFibPathDecode.

Section UpartCoeSubst.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. Coercion along the two lines *)

  (** The lines [z ⊕ 1] in the restricted tube and [z' ⊕ 1] in the
      original have the same points, [t (z ⊕ 1) (h ⊕ 1) = t (z' ⊕ 1)]. *)
  Lemma upart_line_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    {k : nat} (h : hom (cube k) (cube n))
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k)) (ds_cof (ds_pull φ h)))
                    (cube j)} (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z' m g).1 = cat_comp (z m g).1 h)
    (m : cart_cube) (g : hom m (cube j))
    : upart U0 El0 cofc El_cofc U El uf e_uf xn t _
        (cl_at (cube_line U0 El0 cofc El_cofc φ) (rkl_ob m) (z' m g))
      = upart U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
          (tube_restrict h t) _
          (cl_at (cube_line U0 El0 cofc El_cofc (ds_pull φ h)) (rkl_ob m) (z m g)).
  Proof.
    apply (ap (e_uf _)). refine (pfam_ap U0 El0 U El uf e_uf t _ _ _).
    exact (ap cube_lift (pz m g) @ cube_lift_comp _ _).
  Qed.

  (** Coercion's extension along the two lines, from [s'h] to [sh] and
      from [s'] to [s], from inputs with the same values. *)
  Lemma coe_ext_upart_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    {k : nat} (h : hom (cube k) (cube n))
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k)) (ds_cof (ds_pull φ h)))
                    (cube j)} (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z' m g).1 = cat_comp (z m g).1 h)
    (s s' : dim_term n) (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath (coe_map (cube_line U0 El0 cofc El_cofc (ds_pull φ h))
                         (upart_kan U0 El0 cofc El_cofc U El uf e_uf
                            (isnaturalel_restrict (cube_lift h) xn) (tube_restrict h t))
                         (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s' h))
                         (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s h))) bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ)
    (ee' : IsFibrePath (coe_map (cube_line U0 El0 cofc El_cofc φ)
                          (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn t)
                          (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s))
            bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube j)) (u u' : ds_holds (ds_top (cube j)) f)
    : elv ((coe_ext (cube_line U0 El0 cofc El_cofc (ds_pull φ h))
              (upart_kan U0 El0 cofc El_cofc U El uf e_uf
                 (isnaturalel_restrict (cube_lift h) xn) (tube_restrict h t))
              (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s' h))
              (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s h)) zn bb aa ωω ee).1
             m f u)
      = elv ((coe_ext (cube_line U0 El0 cofc El_cofc φ)
                (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn t)
                (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
                zn' bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (coe_ext_decode_elv U0 El0 (cube_line U0 El0 cofc El_cofc φ)
             (cube_line U0 El0 cofc El_cofc (ds_pull φ h))
             (upart U0 El0 cofc El_cofc U El uf e_uf xn t)
             (upart U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                      (tube_restrict h t))
             (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
             (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s' h))
             (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s h)) zn' zn
             (upart_line_subst U0 El0 cofc El_cofc U El uf e_uf xn t h zn zn' pz)
             (fun m0 g => ap (dim_subst s') (pz m0 g) @ dim_subst_comp s' _ h)
             (fun m0 g => ap (dim_subst s) (pz m0 g) @ dim_subst_comp s _ h)
             bb' aa' ωω' ee' bb aa ωω ee (fun m0 f0 q q' => pb m0 f0 q' q)
             (fun m0 f0 q q' => pa m0 f0 q' q) (fun m0 f0 q q' => pω m0 f0 q' q) m f u' u).
  Qed.

  (** Coercion's fibre path along the two lines, the same. *)
  Lemma coe_fib_path_upart_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    {k : nat} (h : hom (cube k) (cube n))
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k)) (ds_cof (ds_pull φ h)))
                    (cube j)} (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z' m g).1 = cat_comp (z m g).1 h)
    (s s' : dim_term n) (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath (coe_map (cube_line U0 El0 cofc El_cofc (ds_pull φ h))
                         (upart_kan U0 El0 cofc El_cofc U El uf e_uf
                            (isnaturalel_restrict (cube_lift h) xn) (tube_restrict h t))
                         (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s' h))
                         (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s h))) bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ)
    (ee' : IsFibrePath (coe_map (cube_line U0 El0 cofc El_cofc φ)
                          (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn t)
                          (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s))
            bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube (S j)))
    (u u' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((coe_fib_path (cube_line U0 El0 cofc El_cofc (ds_pull φ h))
              (upart_kan U0 El0 cofc El_cofc U El uf e_uf
                 (isnaturalel_restrict (cube_lift h) xn) (tube_restrict h t))
              (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s' h))
              (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s h)) zn bb aa ωω ee).1
             m f u)
      = elv ((coe_fib_path (cube_line U0 El0 cofc El_cofc φ)
                (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn t)
                (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
                zn' bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (coe_fib_path_decode_elv U0 El0 (cube_line U0 El0 cofc El_cofc φ)
             (cube_line U0 El0 cofc El_cofc (ds_pull φ h))
             (upart U0 El0 cofc El_cofc U El uf e_uf xn t)
             (upart U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                      (tube_restrict h t))
             (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
             (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s' h))
             (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst s h)) zn' zn
             (upart_line_subst U0 El0 cofc El_cofc U El uf e_uf xn t h zn zn' pz)
             (fun m0 g => ap (dim_subst s') (pz m0 g) @ dim_subst_comp s' _ h)
             (fun m0 g => ap (dim_subst s) (pz m0 g) @ dim_subst_comp s _ h)
             bb' aa' ωω' ee' bb aa ωω ee (fun m0 f0 q q' => pb m0 f0 q' q)
             (fun m0 f0 q q' => pa m0 f0 q' q) (fun m0 f0 q q' => pω m0 f0 q' q) m f u' u).
  Qed.

End UpartCoeSubst.
