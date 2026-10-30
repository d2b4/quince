(** Coercion's equivalence structure in the universe's composite, by
    values. Take two problems in the universe over the same [n], [φ],
    [r] and [r'], one over a natural line [x1] in a context [Γ1], the
    other over [x2] in [Γ2], whose tubes have the same values. The two
    structures [UnivCompStrs.ucomp_str_l] on [φ] have the same
    extensions and paths at lines whose points agree, from inputs with
    the same values ([ucomp_str_l_val_el], [ucomp_str_l_val_path]).
    Both are coercion's ([CoeEquivStr]) in a type decoded from the
    universe, along the same line, whose two classifying maps agree at
    its points ([upart_line_val]); [CoeExtDecode] and
    [CoeFibPathDecode] compare them.

    Original over UnivCompStrs, CoeExtDecode, CoeFibPathDecode and
    EquivStrTransport, following Angiuli, Brunerie, Coquand, Harper,
    Hou and Licata, "Syntax and models of Cartesian cubical type
    theory", MSCS 31(4) (2021): page 428, where a filling rule "is also
    implicitly closed under substitution for the 'shape' context", and
    section 2.12, page 450, where the composite in the universe glues
    the equivalence of coercion on [α].

    Contents:
    1. Coercion along lines with the same points
    2. The structure by values

    Layer: TypeTheory.
    Dependencies: UnivCompStrs, CoeFibPathDecode, CoeExtDecode,
    CoeEquivStr, EquivStrTransport, UnivCompMap, UnivCompType,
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
  CoeFibPathDecode.

Section UnivStrLVal.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. Coercion along lines with the same points *)

  (** At lines [z] and [z'] on [φ] with the same points, the two tubes
      read along [z ⊕ 1] and [z' ⊕ 1] have the same codes. *)
  Lemma upart_line_val (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    {φ : DSieve (cube n)}
    (t1 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 φ)
    (t2 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 φ)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h)
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z m g).1 = (z' m g).1)
    (m : cart_cube) (g : hom m (cube j))
    : upart U0 El0 cofc El_cofc U El uf e_uf xn2 t2 _
        (cl_at (cube_line U0 El0 cofc El_cofc φ) (rkl_ob m) (z' m g))
      = upart U0 El0 cofc El_cofc U El uf e_uf xn1 t1 _
          (cl_at (cube_line U0 El0 cofc El_cofc φ) (rkl_ob m) (z m g)).
  Proof.
    apply (ap (e_uf _)). refine (_ @ (pt _ _ _)^). refine (pfam_ap U0 El0 U El uf e_uf t2 _ _ _).
    exact (ap cube_lift (pz m g)^).
  Qed.

  (** Coercion's extension from [s'] to [s] along the two tubes, from
      inputs with the same values. *)
  Lemma coe_ext_upart_val (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    {φ : DSieve (cube n)}
    (t1 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 φ)
    (t2 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 φ)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h)
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z m g).1 = (z' m g).1)
    (s s' : dim_term n) (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath (coe_map (cube_line U0 El0 cofc El_cofc φ)
                         (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn1 t1)
                         (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s))
            bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ)
    (ee' : IsFibrePath (coe_map (cube_line U0 El0 cofc El_cofc φ)
                          (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn2 t2)
                          (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s))
            bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube j)) (u u' : ds_holds (ds_top (cube j)) f)
    : elv ((coe_ext (cube_line U0 El0 cofc El_cofc φ)
              (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn1 t1)
              (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
              zn bb aa ωω ee).1 m f u)
      = elv ((coe_ext (cube_line U0 El0 cofc El_cofc φ)
                (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn2 t2)
                (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
                zn' bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (coe_ext_decode_elv U0 El0 (cube_line U0 El0 cofc El_cofc φ)
             (cube_line U0 El0 cofc El_cofc φ)
             (upart U0 El0 cofc El_cofc U El uf e_uf xn2 t2)
             (upart U0 El0 cofc El_cofc U El uf e_uf xn1 t1)
             (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
             (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s) zn' zn
             (upart_line_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 t1 t2 pt zn zn' pz)
             (fun m0 g => ap (dim_subst s') (pz m0 g)^)
             (fun m0 g => ap (dim_subst s) (pz m0 g)^)
             bb' aa' ωω' ee' bb aa ωω ee (fun m0 f0 q q' => pb m0 f0 q' q)
             (fun m0 f0 q q' => pa m0 f0 q' q) (fun m0 f0 q q' => pω m0 f0 q' q) m f u' u).
  Qed.

  (** Coercion's fibre path, the same. *)
  Lemma coe_fib_path_upart_val (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    {φ : DSieve (cube n)}
    (t1 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 φ)
    (t2 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 φ)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h)
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z m g).1 = (z' m g).1)
    (s s' : dim_term n) (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath (coe_map (cube_line U0 El0 cofc El_cofc φ)
                         (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn1 t1)
                         (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s))
            bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ)
    (ee' : IsFibrePath (coe_map (cube_line U0 El0 cofc El_cofc φ)
                          (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn2 t2)
                          (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s))
            bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pa : forall m f q q', elv (aa.1 m f q) = elv (aa'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube (S j)))
    (u u' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((coe_fib_path (cube_line U0 El0 cofc El_cofc φ)
              (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn1 t1)
              (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
              zn bb aa ωω ee).1 m f u)
      = elv ((coe_fib_path (cube_line U0 El0 cofc El_cofc φ)
                (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn2 t2)
                (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
                zn' bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (coe_fib_path_decode_elv U0 El0 (cube_line U0 El0 cofc El_cofc φ)
             (cube_line U0 El0 cofc El_cofc φ)
             (upart U0 El0 cofc El_cofc U El uf e_uf xn2 t2)
             (upart U0 El0 cofc El_cofc U El uf e_uf xn1 t1)
             (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s)
             (de_term U0 El0 cofc El_cofc φ s') (de_term U0 El0 cofc El_cofc φ s) zn' zn
             (upart_line_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 t1 t2 pt zn zn' pz)
             (fun m0 g => ap (dim_subst s') (pz m0 g)^)
             (fun m0 g => ap (dim_subst s) (pz m0 g)^)
             bb' aa' ωω' ee' bb aa ωω ee (fun m0 f0 q q' => pb m0 f0 q' q)
             (fun m0 f0 q q' => pa m0 f0 q' q) (fun m0 f0 q q' => pω m0 f0 q' q) m f u' u).
  Qed.

  (** * 2. The structure by values *)

  (** At lines [z] and [z'] on [φ] with the same points, from inputs
      with the same values, the two problems' [ucomp_str_l] have the
      same extension. *)
  Theorem ucomp_str_l_val_el (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    {φ : DSieve (cube n)}
    (r r' : dim_term n)
    (t1 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 φ)
    (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (a1 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ1) t1 b1)
    (t2 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 φ)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (a2 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ2) t2 b2)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h)
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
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
    : elv ((eqv_el (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold ucomp_str_l.
    rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
            @ (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
    refine (coe_ext_upart_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 t1 t2 pt zn zn' pz r r' χ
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

  (** The same for the path. *)
  Theorem ucomp_str_l_val_path (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    {φ : DSieve (cube n)}
    (r r' : dim_term n)
    (t1 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 φ)
    (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (a1 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ1) t1 b1)
    (t2 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 φ)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (a2 : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ2) t2 b2)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h)
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof φ)) (cube j)}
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
    : elv ((eqv_path (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (ucomp_str_l U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold ucomp_str_l.
    rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
            @ (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
    refine (coe_fib_path_upart_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 t1 t2 pt zn zn' pz
              r r' χ _ _ _ _ _ _ _ _ _ _ _ m f u u').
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

End UnivStrLVal.
