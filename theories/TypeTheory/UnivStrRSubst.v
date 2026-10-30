(** The identity's equivalence structure in the universe's composite,
    along a map of cubes. For a tube [t] on [φ] and a cap [b] at [r] in
    the universe, over a natural line [x] at [[n + 1]], and
    [h : [k] → [n]], the structure [UnivCompStrs.ucomp_str_r] of the
    restricted problem, on [rh = r'h], has the extension and path of the
    original's on [r = r'], at points that agree under [h], from inputs
    with the same values. Both structures are the identity's
    ([IdEquivStr]) in the cap's decoded type restricted to the
    diagonal, carried along paths of types and maps
    ([EquivStrTransport]); the two caps' codes agree under [h]
    ([UnivCompTypeSubst.cap_end_tm_subst]), so the fills of the two
    decoded types are compared by [IdDecodePush].

    Original over UnivCompStrs, UnivCompTypeSubst, IdDecodePush and
    EquivStrTransport, following Angiuli, Brunerie, Coquand, Harper, Hou
    and Licata, "Syntax and models of Cartesian cubical type theory",
    MSCS 31(4) (2021): page 428, where a filling rule "is also
    implicitly closed under substitution for the 'shape' context", and
    section 2.12, page 450, where the composite in the universe glues
    the identity on [r = r'].

    Contents:
    1. The identity in the two caps' types
    2. The structure along the map

    Layer: TypeTheory.
    Dependencies: IdDecodePush, UnivCompStrs, EquivStrTransport,
    UnivCompMap, CpshMapJoin, UnivCompTypeSubst, UnivCompType,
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
  GlueEquivStr CoeExtend IdEquivStr FibUniverse FibDecode
  UnivPartial UnivCompType UnivCompTypeSubst CpshMapJoin UnivCompMap EquivStrTransport
  UnivCompStrs IdDecodePush.

Section UnivStrRSubst.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. The identity in the two caps' types *)

  (** At points [z] and [z'] with [z' = z h], the restricted cap's code
      at [z] is the cap's code at [z']. *)
  Lemma cap_end_incl_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    (r : dim_term n) (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    {k : nat} (h : hom (cube k) (cube n)) {Sk : DSieve (cube k)} {Sn : DSieve (cube n)}
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k)) (ds_cof Sk)) (cube j)}
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof Sn)) (cube j)}
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z' m g).1 = cat_comp (z m g).1 h)
    (m : cart_cube) (g : hom m (cube j))
    : cap_end_tm U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h)
        (cap_restrict h b) m
        (psh_restrict_incl U0 El0 cofc El_cofc (y (cube k)) (ds_cof Sk) m (z m g))
      = cap_end_tm U0 El0 U El uf e_uf xn r b m
          (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof Sn) m (z' m g)).
  Proof.
    exact ((ap (fun T : NatTrans (y (cube k)) (fib_presheaf U0 El0) => T m (z m g).1)
              (cap_end_tm_subst U0 El0 U El uf e_uf xn r b h))^
           @ ap (cap_end_tm U0 El0 U El uf e_uf xn r b m) (pz m g)^).
  Qed.

  (** The identity's extension in the two caps' types, from inputs with
      the same values. *)
  Lemma id_ext_cap_end_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    (r : dim_term n) (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    {k : nat} (h : hom (cube k) (cube n)) {Sk : DSieve (cube k)} {Sn : DSieve (cube n)}
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k)) (ds_cof Sk)) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof Sn)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z' m g).1 = cat_comp (z m g).1 h)
    (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath (cpshmap_id
             (psh_ty_mor U0 El0 cart_cube
                (psh_restrict_incl U0 El0 cofc El_cofc (y (cube k)) (ds_cof Sk))
                 (cap_end_ty U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                    (dim_subst r h) (cap_restrict h b)))) bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ)
    (ee' : IsFibrePath (cpshmap_id
              (psh_ty_mor U0 El0 cart_cube
                 (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof Sn))
                  (cap_end_ty U0 El0 U El uf e_uf xn r b))) bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube j)) (u u' : ds_holds (ds_top (cube j)) f)
    : elv ((eqv_el (id_equivstr
                 (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube k)) (ds_cof Sk))
                  (cap_end_ty U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                     (dim_subst r h) (cap_restrict h b))
                  (cap_end_kan U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                     (dim_subst r h) (cap_restrict h b))))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (id_equivstr
                   (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof Sn))
                    (cap_end_ty U0 El0 U El uf e_uf xn r b)
                    (cap_end_kan U0 El0 U El uf e_uf xn r b)))
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (id_ext_decode_push_elv U0 El0 _ _ _ _ zn' zn
             (fun m0 g => (cap_end_incl_subst U0 El0 cofc El_cofc U El uf e_uf xn r b h pz m0 g)^)
             bb' ωω' (snd ee') bb ωω (snd ee) (fun m0 f0 q q' => pb m0 f0 q' q)
             (fun m0 f0 q q' => pω m0 f0 q' q) m f u' u).
  Qed.

  (** The same for the filler. *)
  Lemma path_fill_cap_end_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    (r : dim_term n) (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    {k : nat} (h : hom (cube k) (cube n)) {Sk : DSieve (cube k)} {Sn : DSieve (cube n)}
    {j : nat} {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k)) (ds_cof Sk)) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof Sn)) (cube j)}
    (zn' : IsNaturalEl z')
    (pz : forall (m : cart_cube) (g : hom m (cube j)), (z' m g).1 = cat_comp (z m g).1 h)
    (χ : DSieve (cube j))
    (bb : PFam _ z (ds_top (cube j))) (aa : PFam _ z χ)
    (ωω : Tube _ (genel_restrict (cube_wk j) z) χ)
    (ee : IsFibrePath (cpshmap_id
             (psh_ty_mor U0 El0 cart_cube
                (psh_restrict_incl U0 El0 cofc El_cofc (y (cube k)) (ds_cof Sk))
                 (cap_end_ty U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                    (dim_subst r h) (cap_restrict h b)))) bb aa ωω)
    (bb' : PFam _ z' (ds_top (cube j))) (aa' : PFam _ z' χ)
    (ωω' : Tube _ (genel_restrict (cube_wk j) z') χ)
    (ee' : IsFibrePath (cpshmap_id
              (psh_ty_mor U0 El0 cart_cube
                 (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof Sn))
                  (cap_end_ty U0 El0 U El uf e_uf xn r b))) bb' aa' ωω')
    (pb : forall m f q q', elv (bb.1 m f q) = elv (bb'.1 m f q'))
    (pω : forall m f q q', elv (ωω.1 m f q) = elv (ωω'.1 m f q'))
    (m : cart_cube) (f : hom m (cube (S j)))
    (u u' : ds_holds (ds_pull (ds_top (cube j)) (cube_wk j)) f)
    : elv ((eqv_path (id_equivstr
                 (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube k)) (ds_cof Sk))
                  (cap_end_ty U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                     (dim_subst r h) (cap_restrict h b))
                  (cap_end_kan U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                     (dim_subst r h) (cap_restrict h b))))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (id_equivstr
                   (kan_subst (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof Sn))
                    (cap_end_ty U0 El0 U El uf e_uf xn r b)
                    (cap_end_kan U0 El0 U El uf e_uf xn r b)))
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    exact (path_fill_decode_push_elv U0 El0 _ _ _ _ zn' zn
             (fun m0 g => (cap_end_incl_subst U0 El0 cofc El_cofc U El uf e_uf xn r b h pz m0 g)^)
             bb' ωω' (snd ee') bb ωω (snd ee) (fun m0 f0 q q' => pb m0 f0 q' q)
             (fun m0 f0 q q' => pω m0 f0 q' q) m f u' u).
  Qed.

  (** * 2. The structure along the map *)

  (** At points [z] on [rh = r'h] and [z'] on [r = r'] with [z' = z h],
      from inputs with the same values, the restricted problem's
      [ucomp_str_r] has the extension of the original's. [pa] is not
      used, as the identity's extension does not read [aa]; it keeps
      the statement that of [UnivStrLSubst.ucomp_str_l_subst_el]. *)
  Theorem ucomp_str_r_subst_el (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {j : nat}
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                        (ds_cof (ds_eq (dim_subst r h) (dim_subst r' h)))) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r'))) (cube j)}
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
    : elv ((eqv_el (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_el (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold ucomp_str_r.
    rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    rewrite (fst (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
            @ (elv_eqv_el_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
    (* Both are the identity's extension, from the inputs carried along. *)
    refine (id_ext_cap_end_subst U0 El0 cofc El_cofc U El uf e_uf xn r b h zn zn' pz χ
              _ _ _ _ _ _ _ _ _ _ m f u u').
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ bb' m0 f0 q')^).
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ ωω' m0 f0 q')^).
  Qed.

  (** The same for the path. *)
  Theorem ucomp_str_r_subst_path (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    {j : nat}
    {z : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube k))
                        (ds_cof (ds_eq (dim_subst r h) (dim_subst r' h)))) (cube j)}
    (zn : IsNaturalEl z)
    {z' : GenEl (Γ := psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof (ds_eq r r'))) (cube j)}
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
    : elv ((eqv_path (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf
                      (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                      (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
              z zn χ bb aa ωω ee).1 m f u)
      = elv ((eqv_path (ucomp_str_r U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                z' zn' χ bb' aa' ωω' ee').1 m f u').
  Proof.
    unfold ucomp_str_r.
    rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    rewrite (snd (eqv_el_map_path U0 El0 _ _ _ _ _ _ _ _ _)).
    refine (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u @ _
            @ (elv_eqv_path_transport U0 El0 _ _ _ _ _ _ _ _ _ _ m f u')^).
    (* Both are the identity's filler, from the inputs carried along. *)
    refine (path_fill_cap_end_subst U0 El0 cofc El_cofc U El uf e_uf xn r b h zn zn' pz χ
              _ _ _ _ _ _ _ _ _ _ m f u u').
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ bb m0 f0 q @ pb m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ bb' m0 f0 q')^).
    - intros m0 f0 q q'.
      exact (elv_pfam_ty U0 El0 _ ωω m0 f0 q @ pω m0 f0 q q'
             @ (elv_pfam_ty U0 El0 _ ωω' m0 f0 q')^).
  Qed.

End UnivStrRSubst.
