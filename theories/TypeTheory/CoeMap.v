(** Coercion along a line of contexts, as a natural map. For a line
    [ℓ] from [Γ] to [Δ] with ends [ρ] and [ρ'] and a type [E] over [Δ]
    with a Kan structure, a point [u] of [E(ρ)] over [γ] is moved along
    the line [ℓ γ] from its end [ρ γ] to its end [ρ' γ] by [KanCoe]'s
    coercion; this is natural in [γ], so coercion is a natural map
    [E(ρ) → E(ρ')] of presheaves of codes over [Γ]. Naturality is the
    uniformity of the coercion's filler, read along the paths between
    [ℓ] at a restricted point and [ℓ] restricted.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 15 ([f = λx : A. transpⁱ E x], in context [Γ] and of type
    [A → B]); Angiuli, Brunerie, Coquand, Harper, Hou and Licata,
    "Syntax and models of Cartesian cubical type theory", MSCS 31(4)
    (2021), Definition 1, page 431, for coercion from any end to any end.

    Contents:
    1. Coercion along lines with the same points
    2. Coercion at a point and its naturality, for any ends
    3. The natural map

    Layer: TypeTheory.
    Dependencies: LineEnds, KanCoe, KanFill, KanPiApp, KanPiValue,
    KanStructure, KanFamily, PresheafPartialMap, CubeCofibration,
    CubeSieve, CartesianCube, PresheafTypes; Categories Category,
    Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanFill KanCoe KanPiApp KanPiValue PresheafPartialMap LineEnds.

Section CoeMap.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. Coercion along lines with the same points *)

  Lemma kan_coe_fill_elv {Θ : Psh} {C : CodePsh U El (elements Θ)} (K : KanStr C) {n : nat}
    {x x' : GenEl (Γ := Θ) (cube (S n))} (xn : IsNaturalEl x) (xn' : IsNaturalEl x')
    (p : forall (m : cart_cube) (f : hom m (cube (S n))), x m f = x' m f)
    {s s' : dim_term n} (es : s = s')
    (v : El (cpsh_ob C (cube n; x (cube n) (dim_inst n s))))
    (v' : El (cpsh_ob C (cube n; x' (cube n) (dim_inst n s')))) (ev : elv v = elv v')
    (m : cart_cube) (f : hom m (cube (S n))) (u : ds_holds (ds_top (cube (S n))) f)
    (u' : ds_holds (ds_top (cube (S n))) f)
    : elv ((kan_coe_fill K x xn s v).1 m f u) = elv ((kan_coe_fill K x' xn' s' v').1 m f u').
  Proof.
    assert (P : x = x').
    { apply path_forall; intro m0. apply path_forall; intro f0. exact (p m0 f0). }
    destruct P, es. destruct (elv_inj ev), (path_ishprop xn xn').
    exact (ap (fun z => elv ((kan_coe_fill K x xn s v).1 m f z)) (path_ishprop u u')).
  Qed.

  (** * 2. Coercion at a point and its naturality, for any ends *)

  (** [u] moved along [ℓ γ] from [ρ γ] to [ρ' γ]. *)
  Definition coe_at {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) (n : nat) (γ : Γ (cube n))
    (u : El (cpsh_ob E (cube n; cl_end_at ℓ ρ n γ)))
    : El (cpsh_ob E (cube n; cl_end_at ℓ ρ' n γ))
    := kan_coe K (genel_point (cl_at ℓ n γ)) (isnaturalel_point _) (de_at ρ n γ) u
         (de_at ρ' n γ).

  (** At equal ends, coercion is the identity. *)
  Example coe_at_same {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) (n : nat) (γ : Γ (cube n))
    (u : El (cpsh_ob E (cube n; cl_end_at ℓ ρ n γ)))
    : coe_at ℓ K ρ ρ n γ u = u
    := kan_coe_fill_end K _ _ _ u idpath.

  (** Coercion along a line [P] from [s] to [s'], then restricted along
      [h], is coercion along [P] restricted, from [s h] to [s' h]. *)
  Lemma kan_coe_point_natural {Δ : Psh} {E : CodePsh U El (elements Δ)} (K : KanStr E)
    {k n : nat} (h : hom (cube k) (cube n)) (P : Δ (cube (S n))) (P1 : Δ (cube (S k)))
    (eP : P1 = @fmor _ _ Δ _ _ (cube_lift h) P) {s s' : dim_term n} {s1 s1' : dim_term k}
    (es : s1 = dim_subst s h) (es' : s1' = dim_subst s' h)
    (u : El (cpsh_ob E (cube n; @fmor _ _ Δ _ _ (dim_inst n s) P)))
    (e : @fmor _ _ Δ (cube n) (cube k) h (@fmor _ _ Δ _ _ (dim_inst n s) P)
         = @fmor _ _ Δ _ _ (dim_inst k s1) P1)
    (e' : @fmor _ _ Δ (cube n) (cube k) h (@fmor _ _ Δ _ _ (dim_inst n s') P)
          = @fmor _ _ Δ _ _ (dim_inst k s1') P1)
    : kan_coe K (genel_point P1) (isnaturalel_point P1) s1
        (cpsh_mor E (a := (cube n; _)) (b := (cube k; _)) (h; e) u) s1'
      = cpsh_mor E (a := (cube n; _)) (b := (cube k; _)) (h; e')
          (kan_coe K (genel_point P) (isnaturalel_point P) s u s').
  Proof.
    apply elv_inj. unfold kan_coe.
    pose (e2 := isnaturalel_point P (cube n) (cube k) h (dim_inst n s)
                @ ap (genel_point P (cube k)) (dim_inst_restrict h s)).
    pose (v2 := cpsh_mor E (a := (cube n; _)) (b := (cube k; _)) (h; e2) u).
    (* The restricted point's line is the line restricted. *)
    refine (kan_coe_fill_elv K (isnaturalel_point _)
              (isnaturalel_restrict (cube_lift h) (isnaturalel_point P)) _
              es _ v2 _ _ _ idpath idpath @ _).
    - intros m f. unfold genel_restrict, genel_point.
      refine (ap (@fmor _ _ Δ _ _ f) eP @ _).
      exact (isnaturalel_point P _ _ f (cube_lift h)).
    - exact (elv_cpsh_mor E idpath (e^ @ e2) (h; e) (h; e2) idpath idpath).
    - (* Uniformity, then the filler's naturality at the end [s']. *)
      refine (ap elv (kan_coe_fill_uniform K h (genel_point P) (isnaturalel_point P)
                        s u v2 e2 idpath (cube k) (dim_inst k s1') idpath idpath) @ _).
      refine (elv_pfam (kan_coe_fill K (genel_point P) (isnaturalel_point P) s u)
                (f' := cat_comp h (dim_inst n s'))
                (ap (fun r => cat_comp (dim_inst k r) (cube_lift h)) es'
                 @ (dim_inst_restrict h s')^) idpath idpath @ _).
      pose (e3 := isnaturalel_point P (cube n) (cube k) h (dim_inst n s')).
      refine (ap elv ((kan_coe_fill K (genel_point P) (isnaturalel_point P) s u).2
                        (cube n) (cube k) h (dim_inst n s') _ idpath idpath e3
                        idpath)^ @ _).
      exact (elv_cpsh_mor E idpath (e3^ @ e') (h; e3) (h; e') idpath idpath).
  Qed.

  Lemma coe_at_natural {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {k n : nat} (h : hom (cube k) (cube n))
    (γ : Γ (cube n)) (u : El (cpsh_ob E (cube n; cl_end_at ℓ ρ n γ)))
    (e : @fmor _ _ Δ (cube n) (cube k) h (cl_end_at ℓ ρ n γ)
         = cl_end_at ℓ ρ k (@fmor _ _ Γ (cube n) (cube k) h γ))
    (e' : @fmor _ _ Δ (cube n) (cube k) h (cl_end_at ℓ ρ' n γ)
          = cl_end_at ℓ ρ' k (@fmor _ _ Γ (cube n) (cube k) h γ))
    : coe_at ℓ K ρ ρ' k (@fmor _ _ Γ (cube n) (cube k) h γ)
        (cpsh_mor E (a := (cube n; _)) (b := (cube k; _)) (h; e) u)
      = cpsh_mor E (a := (cube n; _)) (b := (cube k; _)) (h; e') (coe_at ℓ K ρ ρ' n γ u).
  Proof.
    exact (kan_coe_point_natural K h (cl_at ℓ n γ) (cl_at ℓ k _) (cl_natural ℓ h γ)
             (de_natural ρ h γ) (de_natural ρ' h γ) u e e').
  Qed.

  (** The same, at any point equal to the restricted one. *)
  Lemma coe_at_natural_at {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {k n : nat} (h : hom (cube k) (cube n))
    (γ : Γ (cube n)) (δ : Γ (cube k)) (p : @fmor _ _ Γ (cube n) (cube k) h γ = δ)
    (u : El (cpsh_ob E (cube n; cl_end_at ℓ ρ n γ)))
    (e : @fmor _ _ Δ (cube n) (cube k) h (cl_end_at ℓ ρ n γ) = cl_end_at ℓ ρ k δ)
    (e' : @fmor _ _ Δ (cube n) (cube k) h (cl_end_at ℓ ρ' n γ) = cl_end_at ℓ ρ' k δ)
    : coe_at ℓ K ρ ρ' k δ (cpsh_mor E (a := (cube n; _)) (b := (cube k; _)) (h; e) u)
      = cpsh_mor E (a := (cube n; _)) (b := (cube k; _)) (h; e') (coe_at ℓ K ρ ρ' n γ u).
  Proof. destruct p. exact (coe_at_natural ℓ K ρ ρ' h γ u e e'). Qed.

  (** * 3. The natural map *)

  (** [coe^{ρ→ρ'} : E(ρ) → E(ρ')], natural over [Γ]. *)
  Definition coe_map {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) : CpshMap U El (cl_ty ℓ E ρ) (cl_ty ℓ E ρ').
  Proof.
    exists (fun (a : elements Γ) (u : El (cpsh_ob (cl_ty ℓ E ρ) a))
            => coe_at ℓ K ρ ρ' (rkl_ob a.1) a.2 u).
    intros [c γ] [d δ] [h p] u.
    exact (coe_at_natural_at ℓ K ρ ρ' (k := rkl_ob d) (n := rkl_ob c) h γ δ p u _ _).
  Defined. (* data: the map is computed with *)

  Example coe_map_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) (n : nat) (γ : Γ (cube n))
    (u : El (cpsh_ob E (cube n; cl_end_at ℓ ρ n γ)))
    : (coe_map ℓ K ρ ρ').1 (cube n; γ) u
      = kan_coe K (genel_point (cl_at ℓ n γ)) (isnaturalel_point _) (de_at ρ n γ) u
          (de_at ρ' n γ)
    := idpath.

  (** Coercion from an end to itself is the identity map. *)
  Lemma coe_map_same {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) (a : elements Γ) (u : El (cpsh_ob (cl_ty ℓ E ρ) a))
    : (coe_map ℓ K ρ ρ).1 a u = u.
  Proof. exact (kan_coe_fill_end K _ _ _ u idpath). Qed.

End CoeMap.

Arguments kan_coe_fill_elv {_ U El Θ C} K {n x x'} xn xn' p {s s'} es v v' ev m f u u'.
Arguments coe_at {_ U El Γ Δ} ℓ {E} K ρ ρ' n γ u.
Arguments kan_coe_point_natural {_ U El Δ E} K {k n} h P P1 eP {s s' s1 s1'} es es' u e e'.
Arguments coe_at_natural {_ U El Γ Δ} ℓ {E} K ρ ρ' {k n} h γ u e e'.
Arguments coe_at_natural_at {_ U El Γ Δ} ℓ {E} K ρ ρ' {k n} h γ δ p u e e'.
Arguments coe_map {_ U El Γ Δ} ℓ {E} K ρ ρ'.
Arguments coe_map_same {_ U El Γ Δ} ℓ {E} K ρ a u.
