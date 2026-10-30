(** The universe's composite along a map of cubes: its Glue map. For a
    tube [t] on [φ] and a cap [b] at [r] in the universe, over a
    natural line [x] at [[n + 1]], and [h : [k] → [n]], the Glue map
    [UnivCompMap.ucomp_map] of the restricted problem has at a point
    [f] the values of [ucomp_map] at [f h]. On [φh] both are
    coercions along the line of the tube: the Kan structures are
    decoded from the universe ([UnivPartial.upart_kan]), so both
    fillers are fillers of the universe's [fib_el] ([KanFillSubst]),
    along lines with the same points ([KanFillValue.kan_fill_elv]). On
    [rh = r'h] both are the identity.

    Original over UnivCompMap and KanFillSubst, following Angiuli,
    Brunerie, Coquand, Harper, Hou and Licata, "Syntax and models of
    Cartesian cubical type theory", MSCS 31(4) (2021): page 428 (text),
    where a filling rule "is also implicitly closed under substitution
    for the 'shape' context", and section 2.12, page 450, where the
    Glue map is [λx.coe^{z:r'→r} T(x)] on [α] and [λx.x] on [r = r'].

    Contents:
    1. Coercion along the restricted tube
    2. The Glue map along the map

    Layer: TypeTheory.
    Dependencies: UnivCompMap, UnivCompType, UnivPartial, CoeMap,
    KanCoe, KanFillSubst, KanFillValue, KanFill, KanSubst, KanPiApp,
    FibDecode, FibUniverse, LineEnds, PresheafPartialMap, KanStructure,
    KanFamily, PresheafCofType, PresheafTypes, CubeCofibration,
    CubeSieve, CartesianCube; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, Yoneda; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType PresheafPartialMap KanFamily KanStructure KanSubst KanPiApp KanFill
  KanFillValue KanFillSubst KanCoe CoeMap LineEnds FibUniverse FibDecode UnivPartial
  UnivCompType UnivCompMap.

Section UnivCompMapSubst.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).

  (* The variables are binders of each declaration, not a section
     [Context] (pitfalls, "Universes"). *)

  (** * 1. Coercion along the restricted tube *)

  (** Coercion in two types decoded from the universe, along lines at
      whose points the two maps agree, from inputs with the same values. *)
  Lemma kan_coe_decode_elv (U0 : HSet) (El0 : U0 -> HSet) {Θ Θ' : Psh}
    (c : NatTrans Θ (fib_presheaf U0 El0)) (c' : NatTrans Θ' (fib_presheaf U0 El0)) {j : nat}
    (P : Θ (cube (S j))) (P' : Θ' (cube (S j)))
    (pc : forall (m : cart_cube) (g : hom m (cube (S j))),
        c m (genel_point P m g) = c' m (genel_point P' m g))
    {s1 s1' s2 s2' : dim_term j} (es : s1 = s2) (es' : s1' = s2')
    (v : El0 (cpsh_ob (psh_ty_mor U0 El0 cart_cube c (fib_el U0 El0))
                (cube j; genel_point P (cube j) (dim_inst j s1))))
    (v' : El0 (cpsh_ob (psh_ty_mor U0 El0 cart_cube c' (fib_el U0 El0))
                 (cube j; genel_point P' (cube j) (dim_inst j s2))))
    (ev : elv v = elv v')
    : elv (kan_coe (fib_decode_kan U0 El0 c) (genel_point P) (isnaturalel_point P) s1 v s1')
      = elv (kan_coe (fib_decode_kan U0 El0 c') (genel_point P') (isnaturalel_point P') s2 v'
               s2').
  Proof.
    destruct es, es'. unfold kan_coe, kan_coe_fill, fib_decode_kan.
    refine (kan_fill_subst c (fib_el U0 El0) (fib_el_kan U0 El0) (genel_point P)
              (isnaturalel_point P) s1 (ds_bot _) (tube_empty _)
              (pt_cap _ (isnaturalel_point P) s1 v) (pagree_empty _ _) _ _ _ @ _
            @ (kan_fill_subst c' (fib_el U0 El0) (fib_el_kan U0 El0) (genel_point P')
                 (isnaturalel_point P') s1 (ds_bot _) (tube_empty _)
                 (pt_cap _ (isnaturalel_point P') s1 v') (pagree_empty _ _) _ _ _)^).
    (* Both are fillers of [fib_el] along lines with the same points. *)
    refine (kan_fill_elv (fib_el_kan U0 El0) (x := genel_push c' (genel_point P'))
              (x' := genel_push c (genel_point P)) _ _ (fun m g => (pc m g)^) idpath idpath
              _ _ _ _ _ _ _ _ _ _ _ _).
    - intros m g q. destruct (false_ne_true q).
    - intros m g q q'.
      refine (elv_cpsh_mor (fib_el U0 El0) (pc _ _) (pc _ _) _ _ _ ev). reflexivity.
  Qed.

  (** At [f] in [φh], coercion from [r'h] to [rh] along the restricted
      tube has the values of coercion from [r'] to [r] at [f h]. *)
  Theorem ucomp_coe_subst (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    {k : nat} (h : hom (cube k) (cube n)) (m : cart_cube) (f : hom m (cube k))
    (p : ds_holds (ds_pull φ h) f) (p' : ds_holds φ (cat_comp f h))
    (u : El0 (cpsh_ob (tube_end_ty U0 El0 cofc El_cofc U El uf e_uf
                         (isnaturalel_restrict (cube_lift h) xn) (tube_restrict h t)
                         (dim_subst r' h))
                (m; cof_point U0 El0 cofc El_cofc (ds_pull φ h) f p)))
    (u' : El0 (cpsh_ob (tube_end_ty U0 El0 cofc El_cofc U El uf e_uf xn t r')
                 (m; cof_point U0 El0 cofc El_cofc φ (cat_comp f h) p')))
    (eu : elv u = elv u')
    : elv ((coe_map (cube_line U0 El0 cofc El_cofc (ds_pull φ h))
              (upart_kan U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                 (tube_restrict h t))
              (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst r' h))
              (de_term U0 El0 cofc El_cofc (ds_pull φ h) (dim_subst r h))).1
             (m; cof_point U0 El0 cofc El_cofc (ds_pull φ h) f p) u)
      = elv ((coe_map (cube_line U0 El0 cofc El_cofc φ)
                (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn t)
                (de_term U0 El0 cofc El_cofc φ r') (de_term U0 El0 cofc El_cofc φ r)).1
               (m; cof_point U0 El0 cofc El_cofc φ (cat_comp f h) p') u').
  Proof.
    refine (kan_coe_decode_elv U0 El0
              (upart U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
                 (tube_restrict h t))
              (upart U0 El0 cofc El_cofc U El uf e_uf xn t) _ _ _ _ _ u u' eu).
    - (* The two lines have the same points, [g (f ⊕ 1) (h ⊕ 1) = g (f h ⊕ 1)]. *)
      intros m0 g. apply (ap (e_uf m0)). refine (pfam_ap U0 El0 U El uf e_uf t _ _ _).
      exact ((assoc _ _ _)^ @ ap (cat_comp g) (cube_lift_comp f h)^).
    - exact (dim_subst_comp r' f h)^.
    - exact (dim_subst_comp r f h)^.
  Qed.

  (** * 2. The Glue map along the map *)

  (** At [f] in [φh ∨ (rh = r'h)], the Glue map of the restricted
      problem has the values of [ucomp_map] at [f h]. *)
  Theorem ucomp_map_subst_at (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    (m : cart_cube) (f : hom m (cube k))
    (hf : ds_holds (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h))) f)
    (hf' : ds_holds (ds_or φ (ds_eq r r')) (cat_comp f h))
    (u : El0 (cpsh_ob (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf
                         (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                         (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                (m; cof_point U0 El0 cofc El_cofc _ f hf)))
    (u' : El0 (cpsh_ob (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                 (m; cof_point U0 El0 cofc El_cofc _ (cat_comp f h) hf')))
    (eu : elv u = elv u')
    : elv ((ucomp_map U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
              (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
              (pagree_tube_cap h a)).1
             (m; cof_point U0 El0 cofc El_cofc _ f hf) u)
      = elv ((ucomp_map U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).1
               (m; cof_point U0 El0 cofc El_cofc _ (cat_comp f h) hf') u').
  Proof.
    destruct (fst (ds_holds_or _ _ f) hf) as [q|q].
    - (* On [φh] both are coercions along the tube. *)
      pose (e := ap (fun d => cpsh_ob (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf
                                         (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h)
                                         (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
                                         (pagree_tube_cap h a))
                                (m; cof_point U0 El0 cofc El_cofc _ f d))
                   (path_ishprop hf _)
                 @ ap (fun Z : CodePsh U0 El0 (elements (psh_restrict U0 El0 cofc El_cofc
                                                          (y (cube k)) (ds_cof (ds_pull φ h))))
                       => cpsh_ob Z (m; cof_point U0 El0 cofc El_cofc (ds_pull φ h) f q))
                     (ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf
                        (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                        (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))).
      pose (e' := ap (fun d => cpsh_ob (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
                                 (m; cof_point U0 El0 cofc El_cofc _ (cat_comp f h) d))
                    (path_ishprop hf' _)
                  @ ap (fun Z : CodePsh U0 El0 (elements (psh_restrict U0 El0 cofc El_cofc
                                                           (y (cube n)) (ds_cof φ)))
                        => cpsh_ob Z (m; cof_point U0 El0 cofc El_cofc φ (cat_comp f h) q))
                      (ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)).
      refine (ucomp_map_tube U0 El0 cofc El_cofc U El uf e_uf
                (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a) m f q hf u
                (transport (fun z => El0 z) e u) (elv_transport idmap e u)^ @ _
              @ (ucomp_map_tube U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a m
                   (cat_comp f h) q hf' u' (transport (fun z => El0 z) e' u')
                   (elv_transport idmap e' u')^)^).
      exact (ucomp_coe_subst U0 El0 cofc El_cofc U El uf e_uf xn r r' t h m f q q _ _
               (elv_transport idmap e u @ eu @ (elv_transport idmap e' u')^)).
    - (* On [rh = r'h] both are the identity. *)
      refine (ucomp_map_cap U0 El0 cofc El_cofc U El uf e_uf
                (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h) (dim_subst r' h)
                (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a) m f q hf u
              @ eu @ (ucomp_map_cap U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a m
                        (cat_comp f h)
                        (transport (fun S => ds_holds S f) (ds_pull_eq r r' h)^ q) hf' u')^).
  Qed.

End UnivCompMapSubst.
