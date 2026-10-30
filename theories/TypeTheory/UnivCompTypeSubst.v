(** The universe's composite along a map of cubes: its classifying
    maps. For a tube [t] on [φ] and a cap [b] at [r] in the universe,
    over a natural line [x] at [[n + 1]], and a map [h : [k] → [n]],
    the restricted problem is [x (h ⊕ 1)] with the tube and the cap
    restricted ([KanStructure.tube_restrict], [cap_restrict]). Its
    cofibration [φh ∨ (rh = r'h)] is [φ ∨ (r = r')] pulled back along
    [h] ([ucomp_sieve_pull]), so [f ↦ f h] maps [y[k], φh ∨ (rh = r'h)]
    to [y[n], φ ∨ (r = r')] ([ucomp_restr]). Along it the classifying
    map [UnivCompType.ucomp_tm] of the composite's type is that of the
    restricted problem, and along [h] so is the cap's
    [UnivCompType.cap_end_tm]; decoding then gives the types and Kan
    structures ([FibCodeSubst.fib_decode_comp]).

    Original over UnivCompType and FibCodeSubst, following Angiuli,
    Brunerie, Coquand, Harper, Hou and Licata, "Syntax and models of
    Cartesian cubical type theory", MSCS 31(4) (2021): page 428 (text),
    where a filling rule "is also implicitly closed under substitution
    for the 'shape' context", and section 2.12, page 450, where the
    composite in the universe is the Glue type of these data.

    Contents:
    1. The restricted context along a map
    2. The classifying maps along the map
    3. The decoded types along the map

    Layer: TypeTheory.
    Dependencies: UnivCompType, UnivPartial, KanJoin, FibCodeSubst,
    FibDecode, KanCwF, FibUniverse, KanSubst, KanStructure, KanFamily,
    PresheafCofType, PresheafTypes, CwF, CubeCofibration, CubeSieve,
    CartesianCube; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda.
From Quince.TypeTheory Require Import CwF CartesianCube CubeSieve CubeCofibration PresheafTypes
  PresheafCofType KanFamily KanStructure KanSubst KanJoin KanCwF FibUniverse FibDecode FibCodeSubst
  UnivPartial UnivCompType.

Section UnivCompTypeSubst.

  Context `{Funext} (U0 : HSet) (El0 : U0 -> HSet)
    (cofc : Bool -> U0) (El_cofc : forall b : Bool, El0 (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation y := (yoneda_obj cart_cube).
  Local Notation Restr := (psh_restrict U0 El0 cofc El_cofc).
  Local Notation cof_point := (cof_point U0 El0 cofc El_cofc).
  Local Notation cof_holds := (cof_holds U0 El0 cofc El_cofc).

  #[local] Instance ishprop_El0_cofc (b : Bool) : IsHProp (El0 (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** * 1. The restricted context along a map *)

  (** [f ↦ f h], from [y[k], S'] to [y[n], S] for [S' ⊆ S h]. *)
  Definition restr_along {k n : nat} (h : hom (cube k) (cube n)) {S' : DSieve (cube k)}
    {S : DSieve (cube n)}
    (i : forall (m : cart_cube) (f : hom m (cube k)), ds_holds S' f -> ds_holds S (cat_comp f h))
    : NatTrans (Restr (y (cube k)) (ds_cof S')) (Restr (y (cube n)) (ds_cof S)).
  Proof.
    snapply (Build_NatTrans _ _ (Restr (y (cube k)) (ds_cof S')) (Restr (y (cube n)) (ds_cof S))
               (fun m z => cof_point S (cat_comp z.1 h) (i m z.1 (cof_holds S' z)))).
    intros m j g. apply path_forall; intro z. apply path_sigma_hprop. exact (assoc _ _ _)^.
  Defined. (* data: the comparisons below are along it *)

  Example restr_along_map {k n : nat} (h : hom (cube k) (cube n)) {S' : DSieve (cube k)}
    {S : DSieve (cube n)}
    (i : forall (m : cart_cube) (f : hom m (cube k)), ds_holds S' f -> ds_holds S (cat_comp f h))
    (m : cart_cube) (z : Restr (y (cube k)) (ds_cof S') m)
    : (restr_along h i m z).1 = cat_comp z.1 h := idpath.

  (** [φ ∨ (r = r')] pulled back along [h] is [φh ∨ (rh = r'h)]. *)
  Lemma ucomp_sieve_pull {k n : nat} (h : hom (cube k) (cube n)) (φ : DSieve (cube n))
    (r r' : dim_term n)
    : ds_pull (ds_or φ (ds_eq r r')) h
      = ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)).
  Proof. exact (ds_pull_or _ _ h @ ap (ds_or (ds_pull φ h)) (ds_pull_eq r r' h)). Qed.

  Definition ucomp_restr {k n : nat} (h : hom (cube k) (cube n)) (φ : DSieve (cube n))
    (r r' : dim_term n)
    : NatTrans (Restr (y (cube k))
                  (ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)))))
        (Restr (y (cube n)) (ds_cof (ds_or φ (ds_eq r r'))))
    := restr_along h (S := ds_or φ (ds_eq r r'))
         (fun m f p => transport (fun S => ds_holds S f) (ucomp_sieve_pull h φ r r')^ p).

  Example ucomp_restr_map {k n : nat} (h : hom (cube k) (cube n)) (φ : DSieve (cube n))
    (r r' : dim_term n) (m : cart_cube)
    (z : Restr (y (cube k))
           (ds_cof (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h)))) m)
    : (ucomp_restr h φ r r' m z).1 = cat_comp z.1 h := idpath.

  (** * 2. The classifying maps along the map *)

  (* The variables below are binders of each declaration, not a
     section [Context] (pitfalls, "Universes"). *)

  (** Along [f ↦ f h], the composite's type is that of the restricted
      problem. *)
  Theorem ucomp_tm_subst (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    : nattrans_comp (ucomp_restr h φ r r')
        (ucomp_tm U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a)
      = ucomp_tm U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
          (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
          (pagree_tube_cap h a).
  Proof.
    apply path_nattrans; intro m. apply path_forall; intro z. cbn. apply (ap (e_uf m)).
    unfold ucomp_fam.
    pose (p := cof_holds (ds_or (ds_pull φ h) (ds_eq (dim_subst r h) (dim_subst r' h))) z).
    destruct (fst (ds_holds_or _ _ _) p) as [c|c].
    - refine ((pagree_join_l (end_tube U0 El0 U El uf e_uf r' t)
                 (end_cap U0 El0 U El uf e_uf r r' b) (pagree_end U0 El0 U El uf e_uf r r' t b a)
                 m _ c _)^ @ _
              @ pagree_join_l (end_tube U0 El0 U El uf e_uf (dim_subst r' h) (tube_restrict h t))
                  (end_cap U0 El0 U El uf e_uf (dim_subst r h) (dim_subst r' h)
                     (cap_restrict h b))
                  (pagree_end U0 El0 U El uf e_uf (dim_subst r h) (dim_subst r' h)
                     (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                  m z.1 c p).
      exact (pfam_ap U0 El0 U El uf e_uf t
               ((assoc _ _ _)^ @ ap (cat_comp z.1) (inst_lift r' h)^ @ assoc _ _ _) _ _).
    - refine ((pagree_join_r (end_tube U0 El0 U El uf e_uf r' t)
                 (end_cap U0 El0 U El uf e_uf r r' b) (pagree_end U0 El0 U El uf e_uf r r' t b a)
                 m _ (transport (fun S => ds_holds S z.1) (ds_pull_eq r r' h)^ c) _)^ @ _
              @ pagree_join_r (end_tube U0 El0 U El uf e_uf (dim_subst r' h) (tube_restrict h t))
                  (end_cap U0 El0 U El uf e_uf (dim_subst r h) (dim_subst r' h)
                     (cap_restrict h b))
                  (pagree_end U0 El0 U El uf e_uf (dim_subst r h) (dim_subst r' h)
                     (tube_restrict h t) (cap_restrict h b) (pagree_tube_cap h a))
                  m z.1 c p).
      exact (pfam_ap U0 El0 U El uf e_uf b
               ((assoc _ _ _)^ @ ap (cat_comp z.1) (inst_lift r' h)^ @ assoc _ _ _) _ _).
  Qed.

  (** Along [h], the cap at the end [r] is the restricted cap at [rh]. *)
  Theorem cap_end_tm_subst (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    (r : dim_term n) (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r) {k : nat}
    (h : hom (cube k) (cube n))
    : nattrans_comp (yoneda_mor cart_cube h) (cap_end_tm U0 El0 U El uf e_uf xn r b)
      = cap_end_tm U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h)
          (cap_restrict h b).
  Proof.
    apply path_nattrans; intro m. apply path_forall; intro f. cbn. apply (ap (e_uf m)).
    exact (pfam_ap U0 El0 U El uf e_uf b
             ((assoc _ _ _)^ @ ap (cat_comp f) (inst_lift r h)^ @ assoc _ _ _) _ _).
  Qed.

  (** * 3. The decoded types along the map *)

  (** Along [f ↦ f h], the composite's type and its Kan structure are
      those of the restricted problem. *)
  Theorem ucomp_decode_subst (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    {φ : DSieve (cube n)} (r r' : dim_term n) (t : Tube (fib_univ_ty U0 El0 U El uf e_uf Γ) x φ)
    (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r)
    (a : PAgree (A := fib_univ_ty U0 El0 U El uf e_uf Γ) t b) {k : nat} (h : hom (cube k) (cube n))
    : ((psh_ty_mor U0 El0 cart_cube (ucomp_restr h φ r r')
          (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a);
        kan_subst (ucomp_restr h φ r r') _
          (ucomp_kan U0 El0 cofc El_cofc U El uf e_uf xn r r' t b a))
       : cwf_ty (fib_cwf U0 El0) _)
      = (ucomp_ty U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
           (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
           (pagree_tube_cap h a);
         ucomp_kan U0 El0 cofc El_cofc U El uf e_uf (isnaturalel_restrict (cube_lift h) xn)
           (dim_subst r h) (dim_subst r' h) (tube_restrict h t) (cap_restrict h b)
           (pagree_tube_cap h a)).
  Proof.
    exact ((fib_decode_comp _ _)^
           @ ap fib_decode (ucomp_tm_subst U El uf e_uf xn r r' t b a h)).
  Qed.

  (** Along [h], the cap's type and its Kan structure are those of the
      restricted cap. *)
  Theorem cap_end_decode_subst (U : HSet) (El : U -> HSet) (uf : cart_cube -> U)
    (e_uf : forall c : cart_cube, El (uf c) <~> fib_ob U0 El0 c)
    {Γ : Psh} {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
    (r : dim_term n) (b : Cap (fib_univ_ty U0 El0 U El uf e_uf Γ) x r) {k : nat}
    (h : hom (cube k) (cube n))
    : ((psh_ty_mor U0 El0 cart_cube (yoneda_mor cart_cube h)
          (cap_end_ty U0 El0 U El uf e_uf xn r b);
        kan_subst (yoneda_mor cart_cube h) _ (cap_end_kan U0 El0 U El uf e_uf xn r b))
       : cwf_ty (fib_cwf U0 El0) _)
      = (cap_end_ty U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h)
           (cap_restrict h b);
         cap_end_kan U0 El0 U El uf e_uf (isnaturalel_restrict (cube_lift h) xn) (dim_subst r h)
           (cap_restrict h b)).
  Proof.
    exact ((fib_decode_comp _ _)^ @ ap fib_decode (cap_end_tm_subst U El uf e_uf xn r b h)).
  Qed.

End UnivCompTypeSubst.
