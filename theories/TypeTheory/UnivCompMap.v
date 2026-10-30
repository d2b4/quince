(** The Glue map of the universe's composite. Over [y[n], φ ∨ (r =
    r')], from the composite's type [T] ([UnivCompType.ucomp_ty]) to
    the cap [B] at [r]: on [φ], [T] is [E(r')] and [B] is [E(r)], and
    the map is the coercion [coe^{r'→r}] along the line of [φ]
    ([CoeMap.coe_map]); on [r = r'], [T] is [B] and the map is the
    identity. Both are carried along [UnivCompType]'s equalities of
    types and joined ([CpshMapJoin.cpshmap_join]); where both faces
    hold, the ends of the coercion agree, so it has the identity's
    values ([CoeSameEnds.coe_map_same_at]).

    Original over UnivCompType, CpshMapJoin and CoeSameEnds, following
    Angiuli, Brunerie, Coquand, Harper, Hou and Licata, "Syntax and
    models of Cartesian cubical type theory", MSCS 31(4) (2021), section
    2.12, page 450: [com^{z:r→r'}_U (α ↦ z.T)(B) ≡ Glue [α ↦ (T⟨r'/z⟩,
    (λx.coe^{z:r'→r} T(x), e)), r = r' ↦ (B, (λx.x, e'))] (B)], here its
    two maps [λx.coe^{z:r'→r} T(x)] and [λx.x] as one partial map.

    Contents:
    1. The cap restricted to either face
    2. The two maps
    3. The join

    Layer: TypeTheory.
    Dependencies: CpshMapJoin, UnivCompType, UnivPartial, CoeSameEnds,
    CoeMap, IdEquivStr, LineEnds, KanPiApp, PresheafPartialMap,
    KanStructure, KanFamily, FibUniverse, PresheafCofType, PresheafTypes,
    CubeCofibration, CubeSieve, CartesianCube; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements, Yoneda; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCwF PresheafCofType KanFamily KanStructure KanPiApp PresheafPartialMap LineEnds
  CoeMap CoeSameEnds IdEquivStr FibUniverse UnivPartial UnivCompType CpshMapJoin.

Section UnivCompMap.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true))
    (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation UTy Γ := (fib_univ_ty U0 El0 U El uf e_uf Γ).
  Local Notation elv := (elv (U := U0) (El := El0)).

  Context {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (UTy Γ) x φ) (b : Cap (UTy Γ) x r)
    (a : PAgree (A := UTy Γ) t b).

  Local Notation ψ := (ds_eq r r').
  Local Notation incl S := (psh_restrict_incl U0 El0 cofc El_cofc (y (cube n)) (ds_cof S)).
  Local Notation T := (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).
  Local Notation B := (cap_end_ty U0 El0 U El uf e_uf xn r b).
  Local Notation rl := (restr_l U0 El0 cofc El_cofc (S := φ) (S' := ψ)).
  Local Notation rr := (restr_r U0 El0 cofc El_cofc (S := φ) (S' := ψ)).
  Local Notation line := (cube_line U0 El0 cofc El_cofc φ).
  Local Notation dt s := (de_term U0 El0 cofc El_cofc φ s).
  Local Notation K := (upart_kan U0 El0 cofc El_cofc U El uf e_uf xn t).
  Local Notation tr_l := (cpshmap_transport U0 El0).

  (** * 1. The cap restricted to either face *)

  Lemma incl_or_l : nattrans_comp rl (incl (ds_or φ ψ)) = incl φ.
  Proof. apply path_nattrans; intro m. reflexivity. Qed.

  Lemma incl_or_r : nattrans_comp rr (incl (ds_or φ ψ)) = incl ψ.
  Proof. apply path_nattrans; intro m. reflexivity. Qed.

  Lemma cap_sub_l
    : psh_ty_mor U0 El0 cart_cube rl (psh_ty_mor U0 El0 cart_cube (incl (ds_or φ ψ)) B)
      = psh_ty_mor U0 El0 cart_cube (incl φ) B.
  Proof.
    refine (psh_ty_mor_comp U0 El0 _ _ _ @ _).
    exact (ap (fun s => psh_ty_mor U0 El0 cart_cube s B) incl_or_l).
  Qed.

  Lemma cap_sub_r
    : psh_ty_mor U0 El0 cart_cube rr (psh_ty_mor U0 El0 cart_cube (incl (ds_or φ ψ)) B)
      = psh_ty_mor U0 El0 cart_cube (incl ψ) B.
  Proof.
    refine (psh_ty_mor_comp U0 El0 _ _ _ @ _).
    exact (ap (fun s => psh_ty_mor U0 El0 cart_cube s B) incl_or_r).
  Qed.

  (** * 2. The two maps *)

  (** On [φ]: [coe^{r'→r}] along the line of [φ], from [E(r')] to [E(r)]. *)
  Definition ucomp_map_l
    : CpshMap U0 El0 (psh_ty_mor U0 El0 cart_cube rl T)
        (psh_ty_mor U0 El0 cart_cube rl (psh_ty_mor U0 El0 cart_cube (incl (ds_or φ ψ)) B))
    := tr_l (ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^
         (tube_end_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r t b a @ cap_sub_l^)
         (coe_map line K (dt r') (dt r)).

  Example ucomp_map_l_value
    : ucomp_map_l
      = tr_l (ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^
          (tube_end_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r t b a @ cap_sub_l^)
          (coe_map line K (dt r') (dt r))
    := idpath.

  (** On [r = r']: the identity of the cap at [r]. *)
  Definition ucomp_map_r
    : CpshMap U0 El0 (psh_ty_mor U0 El0 cart_cube rr T)
        (psh_ty_mor U0 El0 cart_cube rr (psh_ty_mor U0 El0 cart_cube (incl (ds_or φ ψ)) B))
    := tr_l (ucomp_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^ cap_sub_r^
         (cpshmap_id (psh_ty_mor U0 El0 cart_cube (incl ψ) B)).

  Example ucomp_map_r_value
    : ucomp_map_r
      = tr_l (ucomp_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)^ cap_sub_r^
          (cpshmap_id (psh_ty_mor U0 El0 cart_cube (incl ψ) B))
    := idpath.

  (** * 3. The join *)

  Local Notation coe := (coe_map line K (dt r') (dt r)).
  Local Notation cof_point := (cof_point U0 El0 cofc El_cofc).

  (** Where [r = r'] as well, [coe^{r'→r}] has the identity's values
      ([CoeSameEnds.coe_map_same_at]). *)
  Lemma ucomp_maps_agree : MapsAgree U0 El0 cofc El_cofc ucomp_map_l ucomp_map_r.
  Proof.
    intros m f p p' u u' eu.
    refine (elv_cpshmap_transport U0 El0 _ _ coe _ u
              (transport (fun Z => El0 (cpsh_ob Z _))
                 (ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) u)
              (elv_transport_ty U0 El0 _ _ _)^ @ _).
    refine (coe_map_same_at line K (dt r') (dt r) (m; cof_point φ f p) (fst (ds_holds_eq r r' f) p')^ _ @ _).
    refine (elv_transport_ty U0 El0 _ _ _ @ eu @ _).
    refine (_ @ (elv_cpshmap_transport U0 El0 _ _
                   (cpshmap_id (psh_ty_mor U0 El0 cart_cube (incl ψ) B)) _ u'
                   (transport (fun Z => El0 (cpsh_ob Z _))
                      (ucomp_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) u')
                   (elv_transport_ty U0 El0 _ _ _)^)^).
    exact (elv_transport_ty U0 El0 _ _ _)^.
  Qed.

  (** [coe^{r'→r}] on [φ], the identity on [r = r']: the Glue map
      [T → B] over [y[n], φ ∨ (r = r')]. *)
  Definition ucomp_map : PshPartialMap U0 El0 cofc El_cofc (ds_cof (ds_or φ ψ)) T B
    := cpshmap_join U0 El0 cofc El_cofc ucomp_map_l ucomp_map_r ucomp_maps_agree.

  Example ucomp_map_value (c : elements (psh_restrict U0 El0 cofc El_cofc (y (cube n))
                                        (ds_cof (ds_or φ ψ))))
    (u : El0 (cpsh_ob T c))
    : ucomp_map.1 c u = join_at U0 El0 cofc El_cofc ucomp_map_l ucomp_map_r c u := idpath.

  Lemma ucomp_map_tube (m : cart_cube) (f : hom m (cube n)) (p : ds_holds φ f)
    (h : ds_holds (ds_or φ ψ) f) (u : El0 (cpsh_ob T (m; cof_point (ds_or φ ψ) f h)))
    (u' : El0 (cpsh_ob (tube_end_ty U0 El0 cofc El_cofc U El uf e_uf xn t r') (m; cof_point φ f p)))
    (eu : elv u = elv u')
    : elv (ucomp_map.1 (m; cof_point (ds_or φ ψ) f h) u) = elv (coe.1 (m; cof_point φ f p) u').
  Proof.
    pose (e := ucomp_ty_tube U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a).
    refine (elv_join_l U0 El0 cofc El_cofc ucomp_map_l ucomp_map_r ucomp_maps_agree
              (m; cof_point (ds_or φ ψ) f h) u p
              (transport (fun Z => El0 (cpsh_ob Z _)) e^ u')
              (eu @ (elv_transport_ty U0 El0 _ _ _)^) @ _).
    exact (elv_cpshmap_transport U0 El0 _ _ coe _ _ u' (elv_transport_ty U0 El0 _ _ _)).
  Qed.

  Lemma ucomp_map_cap (m : cart_cube) (f : hom m (cube n)) (p : ds_holds ψ f)
    (h : ds_holds (ds_or φ ψ) f) (u : El0 (cpsh_ob T (m; cof_point (ds_or φ ψ) f h)))
    : elv (ucomp_map.1 (m; cof_point (ds_or φ ψ) f h) u) = elv u.
  Proof.
    pose (u'' := transport (fun d => El0 (cpsh_ob T d))
                   (pt_r U0 El0 cofc El_cofc (cof_point (ds_or φ ψ) f h) p) u).
    refine (elv_join_r U0 El0 cofc El_cofc ucomp_map_l ucomp_map_r ucomp_maps_agree
              (m; cof_point (ds_or φ ψ) f h) u p u'' (elv_transport (cpsh_ob T) _ _)^ @ _).
    pose (pt := (m; cof_point ψ f p)
                : elements (psh_restrict U0 El0 cofc El_cofc (y (cube n)) (ds_cof ψ))).
    pose (u3 := u'' : El0 (cpsh_ob (psh_ty_mor U0 El0 cart_cube rr T) pt)).
    refine (elv_cpshmap_transport U0 El0 _ _
              (cpshmap_id (psh_ty_mor U0 El0 cart_cube (incl ψ) B)) pt u3
              (transport (fun Z => El0 (cpsh_ob Z pt))
                 (ucomp_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) u3)
              (elv_transport_ty U0 El0 _ _ _)^ @ _).
    refine (elv_transport_ty U0 El0
              (ucomp_ty_cap U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a) pt u3 @ _).
    exact (elv_transport (cpsh_ob T) _ u).
  Qed.

End UnivCompMap.
