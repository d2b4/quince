(** The universe's composite by values: its Glue map. Take two
    problems in the universe over the same [n], [φ], [r] and [r'], one
    over a natural line [x1] in a context [Γ1], the other over [x2] in
    [Γ2], whose tubes have the same values, and whose caps do too. At
    one point [f] of [φ ∨ (r = r')], the Glue maps
    [UnivCompMap.ucomp_map] of the two problems send inputs with the
    same values to outputs with the same values ([ucomp_map_val]). On
    [φ] both are coercions in types decoded from the universe
    ([UnivPartial.upart_kan]) along the same line, whose classifying
    maps agree at its points ([ucomp_coe_val], from
    [UnivCompMapSubst.kan_coe_decode_elv]); on [r = r'] both are the
    identity.

    Original over UnivCompMap and UnivCompMapSubst, following Angiuli,
    Brunerie, Coquand, Harper, Hou and Licata, "Syntax and models of
    Cartesian cubical type theory", MSCS 31(4) (2021): page 428 (text),
    where a filling rule "is also implicitly closed under substitution
    for the 'shape' context", and section 2.12, page 450, where the
    Glue map is [λx.coe^{z:r'→r} T(x)] on [α] and [λx.x] on [r = r'].

    Contents:
    1. Coercion along the tube by values
    2. The Glue map by values

    Layer: TypeTheory.
    Dependencies: UnivCompMapSubst, UnivCompMap, UnivCompType,
    UnivPartial, CoeMap, KanCoe, KanPiApp, FibDecode, FibUniverse,
    PresheafPartialMap, KanStructure, KanFamily, PresheafCofType,
    PresheafTypes, CubeCofibration, CubeSieve, CartesianCube;
    Categories Category, Functor, NaturalTransformation, Presheaf,
    Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType PresheafPartialMap KanFamily KanStructure KanPiApp KanCoe CoeMap FibUniverse
  FibDecode UnivPartial UnivCompType UnivCompMap UnivCompMapSubst.

Section UnivCompMapVal.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. Coercion along the tube by values *)

  (** At [f] in [φ], coercion from [r'] to [r] along two tubes with the
      same values sends inputs with the same values to outputs with
      the same values. *)
  Theorem ucomp_coe_val (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    {φ : DSieve (cube n)} (r r' : dim_term n)
    (t1 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 φ)
    (t2 : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 φ)
    (pt : forall m f h, t1.1 m f h = t2.1 m f h)
    (m : cart_cube) (f : hom m (cube n)) (p : ds_holds φ f)
    (u : El0 (cpsh_ob (tube_end_ty U0 El0 cofc El_cofc U El uf e_uf xn1 t1 r')
                (m; cof_point U0 El0 cofc El_cofc φ f p)))
    (u' : El0 (cpsh_ob (tube_end_ty U0 El0 cofc El_cofc U El uf e_uf xn2 t2 r')
                 (m; cof_point U0 El0 cofc El_cofc φ f p)))
    (eu : elv u = elv u')
    : elv ((coe_map (cube_line U0 El0 cofc El_cofc φ)
              (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn1 t1)
              (de_term U0 El0 cofc El_cofc φ r') (de_term U0 El0 cofc El_cofc φ r)).1
             (m; cof_point U0 El0 cofc El_cofc φ f p) u)
      = elv ((coe_map (cube_line U0 El0 cofc El_cofc φ)
                (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn2 t2)
                (de_term U0 El0 cofc El_cofc φ r') (de_term U0 El0 cofc El_cofc φ r)).1
               (m; cof_point U0 El0 cofc El_cofc φ f p) u').
  Proof.
    refine (kan_coe_decode_elv U0 El0 (upart U0 El0 cofc El_cofc U El uf e_uf xn1 t1)
              (upart U0 El0 cofc El_cofc U El uf e_uf xn2 t2) _ _ _ idpath idpath u u' eu).
    intros m0 g. apply (ap (e_uf m0)). apply pt.
  Qed.

  (** * 2. The Glue map by values *)

  (** At [f] in [φ ∨ (r = r')], the Glue maps of two problems with the
      same values send inputs with the same values to outputs with the
      same values. *)
  Theorem ucomp_map_val (U0 : HSet) (El0 : U0 -> HSet)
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
    (pt : forall m f h, t1.1 m f h = t2.1 m f h)
    (m : cart_cube) (f : hom m (cube n)) (hf : ds_holds (ds_or φ (ds_eq r r')) f)
    (u : El0 (cpsh_ob (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
                (m; cof_point U0 El0 cofc El_cofc _ f hf)))
    (u' : El0 (cpsh_ob (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                 (m; cof_point U0 El0 cofc El_cofc _ f hf)))
    (eu : elv u = elv u')
    : elv ((ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1).1
             (m; cof_point U0 El0 cofc El_cofc _ f hf) u)
      = elv ((ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2).1
               (m; cof_point U0 El0 cofc El_cofc _ f hf) u').
  Proof.
    destruct (fst (ds_holds_or _ _ f) hf) as [q|q].
    - (* On [φ] both are coercions along the tube. *)
      pose (e1 := ap (fun d => cpsh_ob (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
                                 (m; cof_point U0 El0 cofc El_cofc _ f d))
                    (path_ishprop hf _)
                  @ ap (fun Z : CodePsh U0 El0 (elements (psh_restrict U0 El0 cofc El_cofc
                                                         (y (cube n)) (ds_cof φ)))
                      => cpsh_ob Z (m; cof_point U0 El0 cofc El_cofc φ f q))
                    (ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)).
      pose (e2 := ap (fun d => cpsh_ob (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                                 (m; cof_point U0 El0 cofc El_cofc _ f d))
                    (path_ishprop hf _)
                  @ ap (fun Z : CodePsh U0 El0 (elements (psh_restrict U0 El0 cofc El_cofc
                                                         (y (cube n)) (ds_cof φ)))
                      => cpsh_ob Z (m; cof_point U0 El0 cofc El_cofc φ f q))
                    (ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)).
      refine (ucomp_map_tube U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1 m f q hf u
                (transport (fun z => El0 z) e1 u) (elv_transport idmap e1 u)^ @ _
              @ (ucomp_map_tube U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2 m f q hf u'
                   (transport (fun z => El0 z) e2 u') (elv_transport idmap e2 u')^)^).
      exact (ucomp_coe_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r r' t1 t2 pt m f q _ _
               (elv_transport idmap e1 u @ eu @ (elv_transport idmap e2 u')^)).
    - (* On [r = r'] both are the identity. *)
      exact (ucomp_map_cap U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1 m f q hf u
             @ eu @ (ucomp_map_cap U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2 m f q hf
                       u')^).
  Qed.

End UnivCompMapVal.
