(** The identity's equivalence structure in the universe's composite,
    by values. Take two problems in the universe over the same [n],
    [φ], [r] and [r'], one over a natural line [x1] in a context [Γ1],
    the other over [x2] in [Γ2], whose caps have the same values. The
    two structures [UnivCompStrs.ucomp_str_r] on [r = r'] have the same
    extensions and paths at points that agree, from inputs with the
    same values ([ucomp_str_r_val_el], [ucomp_str_r_val_path]). Both
    are the identity's ([IdEquivStr]) in the cap's decoded type
    restricted to the diagonal, carried along paths of types and maps
    ([EquivStrTransport]); the two caps' codes agree
    ([UnivCompTypeVal.cap_end_tm_val]), so [IdDecodePush] compares the
    two decoded types' fills.

    Original over UnivCompStrs, UnivCompTypeVal, IdDecodePush and
    EquivStrTransport, following Angiuli, Brunerie, Coquand, Harper, Hou
    and Licata, "Syntax and models of Cartesian cubical type theory",
    MSCS 31(4) (2021): page 428, where a filling rule "is also
    implicitly closed under substitution for the 'shape' context", and
    section 2.12, page 450, where the composite in the universe glues
    the identity on [r = r'].

    Contents:
    1. The identity in the two caps' types
    2. The structure by values

    Layer: TypeTheory.
    Dependencies: IdDecodePush, UnivCompStrs, EquivStrTransport,
    UnivCompMap, CpshMapJoin, UnivCompTypeVal, UnivCompType,
    UnivPartial, FibDecode, FibUniverse, IdEquivStr, CoeExtend,
    GlueEquivStr, CoeMap, LineEnds, PresheafPartialMap, KanPiApp,
    KanSubst, KanStructure, KanFamily, PresheafCofType,
    PresheafTypes, CubeCofibration, CubeSieve, CartesianCube; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType KanFamily KanStructure KanSubst KanPiApp PresheafPartialMap LineEnds CoeMap
  GlueEquivStr CoeExtend IdEquivStr FibUniverse FibDecode UnivPartial UnivCompType
  UnivCompTypeVal CpshMapJoin UnivCompMap EquivStrTransport UnivCompStrs IdDecodePush.

Section UnivStrRVal.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The identity in the two caps' types *)

  (** At points [z] and [z'] that agree, the two caps' codes agree. *)
  Lemma cap_end_incl_val (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    (r : dim_term n) (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (pcap : forall m f h, b1.1 m f h = b2.1 m f h) {ψ : DSieve (cube n)}
    {j : nat} {z z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                        (cube j)}
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z m g).1 = (z' m g).1)
    (m : cart_cube) (g : hom m (cube j))
    : cap_end_tm U0 El0 U El uf e_uf xn2 r b2 m
        (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ) m (z' m g))
      = cap_end_tm U0 El0 U El uf e_uf xn1 r b1 m
          (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ) m (z m g)).
  Proof.
    exact ((ap (fun T : NatTrans (y (cube n)) (fib_presheaf U0 El0) => T m (z' m g).1)
              (cap_end_tm_val U0 El0 U El uf e_uf xn1 xn2 r b1 b2 pcap))^
           @ ap (cap_end_tm U0 El0 U El uf e_uf xn1 r b1 m) (pz m g)^).
  Qed.

  (** The identity's extension in the two caps' types, from inputs with
      the same values. *)
  Lemma id_ext_cap_end_val (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    (r : dim_term n) (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (pcap : forall m f h, b1.1 m f h = b2.1 m f h) {ψ : DSieve (cube n)}
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                    (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                     (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z m g).1 = (z' m g).1)
    (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath (cpshmap_id
             (psh_ty_mor U0 El0 cart_cube
                (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                 (cap_end_ty U0 El0 U El uf e_uf xn1 r b1))) bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ)
    (ee' : IsFibrePath (cpshmap_id
              (psh_ty_mor U0 El0 cart_cube
                 (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                  (cap_end_ty U0 El0 U El uf e_uf xn2 r b2))) bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube j)) (u u' : ds_holds (ds_top (cube j)) f)
    : elv ((eqv_el (id_equivstr
                 (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                  (cap_end_ty U0 El0 U El uf e_uf xn1 r b1)
                  (cap_end_kan U0 El0 U El uf e_uf xn1 r b1)))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (id_equivstr
                   (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                    (cap_end_ty U0 El0 U El uf e_uf xn2 r b2)
                    (cap_end_kan U0 El0 U El uf e_uf xn2 r b2)))
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (id_ext_decode_push_elv U0 El0 _ _ _ _ zn' zn
             (cap_end_incl_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r b1 b2 pcap pz)
             bb' ωω' (snd ee') bb ωω (snd ee) (fun m0 f0 q q' => pb m0 f0 q' q)
             (fun m0 f0 q q' => pω m0 f0 q' q) m f u' u).
  Qed.

  (** The same for the filler. *)
  Lemma path_fill_cap_end_val (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ1 Γ2 : Psh} {n : nat} {x1 : GenEl (Γ := Γ1) (cube (S n))}
    {x2 : GenEl (Γ := Γ2) (cube (S n))} (xn1 : IsNaturalEl x1) (xn2 : IsNaturalEl x2)
    (r : dim_term n) (b1 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ1) x1 r)
    (b2 : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ2) x2 r)
    (pcap : forall m f h, b1.1 m f h = b2.1 m f h) {ψ : DSieve (cube n)}
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                    (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                     (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z m g).1 = (z' m g).1)
    (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath (cpshmap_id
             (psh_ty_mor U0 El0 cart_cube
                (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                 (cap_end_ty U0 El0 U El uf e_uf xn1 r b1))) bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ)
    (ee' : IsFibrePath (cpshmap_id
              (psh_ty_mor U0 El0 cart_cube
                 (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                  (cap_end_ty U0 El0 U El uf e_uf xn2 r b2))) bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube (S j)))
    (u u' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((eqv_path (id_equivstr
                 (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                  (cap_end_ty U0 El0 U El uf e_uf xn1 r b1)
                  (cap_end_kan U0 El0 U El uf e_uf xn1 r b1)))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (id_equivstr
                   (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))
                    (cap_end_ty U0 El0 U El uf e_uf xn2 r b2)
                    (cap_end_kan U0 El0 U El uf e_uf xn2 r b2)))
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (path_fill_decode_push_elv U0 El0 _ _ _ _ zn' zn
             (cap_end_incl_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r b1 b2 pcap pz)
             bb' ωω' (snd ee') bb ωω (snd ee) (fun m0 f0 q q' => pb m0 f0 q' q)
             (fun m0 f0 q q' => pω m0 f0 q' q) m f u' u).
  Qed.

  (** * 2. The structure by values *)

  (** At points [z] and [z'] on [r = r'] that agree, from inputs with
      the same values, the two problems' [ucomp_str_r] have the same
      extension. [pa] is not used, as the identity's extension does not
      read [aa]; it keeps the statement that of
      [UnivStrLVal.ucomp_str_l_val_el]. *)
  Theorem ucomp_str_r_val_el (U0 : HSet) (El0 : U0 -> HSet)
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
    (pcap : forall m f h, b1.1 m f h = b2.1 m f h)
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r')))
                    (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r')))
                     (cube j)}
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
    : elv ((eqv_el (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold ucomp_str_r.
    rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
            @ (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
    refine (id_ext_cap_end_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r b1 b2 pcap zn zn' pz χ
              _ _ _ _ _ _ _ _ _ _ m f u u').
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ bb' m0 f0 q')^).
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ ωω' m0 f0 q')^).
  Qed.

  (** The same for the path. *)
  Theorem ucomp_str_r_val_path (U0 : HSet) (El0 : U0 -> HSet)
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
    (pcap : forall m f h, b1.1 m f h = b2.1 m f h)
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r')))
                    (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r')))
                     (cube j)}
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
    : elv ((eqv_path (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn1 r r' t1 b1 a1)
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn2 r r' t2 b2 a2)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold ucomp_str_r.
    rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
            @ (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
    refine (path_fill_cap_end_val U0 El0 cofc El_cofc U El uf e_uf xn1 xn2 r b1 b2 pcap zn zn' pz χ
              _ _ _ _ _ _ _ _ _ _ m f u u').
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ bb' m0 f0 q')^).
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ ωω' m0 f0 q')^).
  Qed.

End UnivStrRVal.
