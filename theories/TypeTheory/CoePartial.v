(** Coercion of a partial family along the line of a generalised
    element. A family [a] of [E(ρ)] over a generalised element [y] of [Γ]
    on a sieve [S] gives a family of [E] over the line [cl_genel ℓ y] on
    [S] pulled back to [[c + 1]]: at [f], the value of [a] at [f wk]
    coerced along [ℓ] from [ρ] to the last coordinate of [f]. It is
    natural because coercion at a point is, and on the face where the
    last coordinate is [ρ] it is [a]. Each value is a composite at its
    own point, so [a] need not be total: this is Cohen et al.'s
    [u = λx : A. fillⁱ E [] x] for a partial [x], the tube of the square
    of Glue types (d4b2).

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 15 ([u = λx : A. fillⁱ E [] x], in context [Γ, i : I] and
    of type [A → E], with [u(i0) = λx : A.x]).

    Contents:
    1. Coercion at an end equal to the start, and along equal lines
    2. The coerced family

    Layer: TypeTheory.
    Dependencies: CoeMap, LineGenEl, LineEnds, KanCoe, KanPiApp,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafTypes; Categories Category, Functor, Presheaf, Elements,
    RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanFill KanCoe KanPiApp LineEnds CoeMap LineGenEl.

Section CoePartial.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. Coercion at an end equal to the start, and along equal lines *)

  Lemma elv_kan_coe_same {Δ : Psh} {E : CodePsh U El (elements Δ)} (K : KanStr E) {n : nat}
    (x : GenEl (Γ := Δ) (cube (S n))) (xn : IsNaturalEl x) (s s' : dim_term n) (p : s' = s)
    (v : El (cpsh_ob E (cube n; x (cube n) (dim_inst n s))))
    : elv (kan_coe K x xn s v s') = elv v.
  Proof. destruct p. exact (ap elv (kan_coe_fill_end K x xn s' v idpath)). Qed.

  (** Coercions along equal lines, from equal ends and values. *)
  Lemma elv_kan_coe_point {Δ : Psh} {E : CodePsh U El (elements Δ)} (K : KanStr E) {n : nat}
    {P P' : Δ (cube (S n))} (eP : P = P') {s s' : dim_term n} (es : s = s')
    (v : El (cpsh_ob E (cube n; @fmor _ _ Δ _ _ (dim_inst n s) P)))
    (v' : El (cpsh_ob E (cube n; @fmor _ _ Δ _ _ (dim_inst n s') P'))) (ev : elv v = elv v')
    (t : dim_term n)
    : elv (kan_coe K (genel_point P) (isnaturalel_point P) s v t)
      = elv (kan_coe K (genel_point P') (isnaturalel_point P') s' v' t).
  Proof. destruct eP, es. destruct (elv_inj ev). reflexivity. Qed.

  (** * 2. The coerced family *)

  (** [a (f wk)] coerced from [ρ] to [f z]. *)
  Definition pcoe_at {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) {c : nat} (y : GenEl (Γ := Γ) (cube c))
    {φ : DSieve (cube c)} (a : PFam (cl_ty ℓ E ρ) y φ) (m : cart_cube)
    (f : hom m (cube (S c))) (h : ds_holds (ds_pull φ (cube_wk c)) f)
    : El (cpsh_ob E (m; cl_genel ℓ y m f))
    := kan_coe K (genel_point (cl_at ℓ (rkl_ob m) (y m (cat_comp f (cube_wk c)))))
         (isnaturalel_point _) (de_at ρ (rkl_ob m) (y m (cat_comp f (cube_wk c))))
         (a.1 m (cat_comp f (cube_wk c)) h) (dim_lastof f).

  Lemma pcoe_at_natural {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) {c : nat} (y : GenEl (Γ := Γ) (cube c)) (yn : IsNaturalEl y)
    {φ : DSieve (cube c)} (a : PFam (cl_ty ℓ E ρ) y φ) (m k : cart_cube) (g : hom k m)
    (f : hom m (cube (S c))) (h : ds_holds (ds_pull φ (cube_wk c)) f)
    (h' : ds_holds (ds_pull φ (cube_wk c)) (cat_comp g f))
    (e : @fmor _ _ Δ m k g (cl_genel ℓ y m f) = cl_genel ℓ y k (cat_comp g f))
    : cpsh_mor E (a := (m; _)) (b := (k; _)) (g; e) (pcoe_at ℓ K ρ y a m f h)
      = pcoe_at ℓ K ρ y a k (cat_comp g f) h'.
  Proof.
    unfold pcoe_at.
    pose (γ := y m (cat_comp f (cube_wk c))).
    assert (q : y k (cat_comp (cat_comp g f) (cube_wk c)) = @fmor _ _ Γ _ _ g γ).
    { exact (ap (y k) (assoc _ _ _)^ @ (yn m k g _)^). }
    pose (e1 := (cl_end_at_natural ℓ ρ (k := rkl_ob k) (n := rkl_ob m) g γ)^
                @ ap (cl_end_at ℓ ρ (rkl_ob k)) q^).
    refine ((kan_coe_point_natural K (k := rkl_ob k) (n := rkl_ob m) g _ _
               (ap (cl_at ℓ (rkl_ob k)) q @ cl_natural ℓ g γ)
               (ap (de_at ρ (rkl_ob k)) q @ de_natural ρ g γ) (dim_lastof_comp g f)
               _ e1 e)^ @ _).
    apply (ap (fun v => kan_coe K _ _ _ v _)).
    refine (_ @ a.2 m k g _ _ h h' q^ (assoc _ _ _)).
    apply (ap (fun p => cpsh_mor E (a := (m; _)) (b := (k; _)) (g; p) _)). apply path_ishprop.
  Qed.

  (** The family of coercions of [a], over the line of [y]. *)
  Definition pcoe {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {φ : DSieve (cube c)} (a : PFam (cl_ty ℓ E ρ) y φ)
    : PFam E (cl_genel ℓ y) (ds_pull φ (cube_wk c)).
  Proof.
    exists (pcoe_at ℓ K ρ y a).
    intros m k g f f' h h' e q. destruct q. exact (pcoe_at_natural ℓ K ρ y yn a m k g f h h' e).
  Defined. (* data: the values are the coercions *)

  Example pcoe_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {φ : DSieve (cube c)} (a : PFam (cl_ty ℓ E ρ) y φ) (m : cart_cube)
    (f : hom m (cube (S c))) (h : ds_holds (ds_pull φ (cube_wk c)) f)
    : (pcoe ℓ K ρ yn a).1 m f h
      = kan_coe K (genel_point (cl_at ℓ (rkl_ob m) (y m (cat_comp f (cube_wk c)))))
          (isnaturalel_point _) (de_at ρ (rkl_ob m) (y m (cat_comp f (cube_wk c))))
          (a.1 m (cat_comp f (cube_wk c)) h) (dim_lastof f)
    := idpath.

  (** Where the last coordinate is [ρ], the coercion is [a]. *)
  Lemma pcoe_end {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {φ : DSieve (cube c)} (a : PFam (cl_ty ℓ E ρ) y φ) (m : cart_cube)
    (f : hom m (cube (S c))) (h : ds_holds (ds_pull φ (cube_wk c)) f)
    (p : dim_lastof f = de_at ρ (rkl_ob m) (y m (cat_comp f (cube_wk c))))
    : elv ((pcoe ℓ K ρ yn a).1 m f h) = elv (a.1 m (cat_comp f (cube_wk c)) h).
  Proof. exact (elv_kan_coe_same K _ _ _ _ p _). Qed.

  (** The coercions of [a] restricted along [h] are those of [a] at the
      composed maps. *)
  Lemma pcoe_restrict {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) {j c : nat} (h : hom (cube j) (cube c))
    {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y) {φ : DSieve (cube c)}
    (a : PFam (cl_ty ℓ E ρ) y φ) (a' : PFam (cl_ty ℓ E ρ) (genel_restrict h y) (ds_pull φ h))
    (ea : forall m f ha ha', a'.1 m f ha' = a.1 m (cat_comp f h) ha)
    (m : cart_cube) (f : hom m (cube (S j)))
    (hp : ds_holds (ds_pull φ (cube_wk c)) (cat_comp f (cube_lift h)))
    (hp' : ds_holds (ds_pull (ds_pull φ h) (cube_wk j)) f)
    : elv ((pcoe ℓ K ρ (isnaturalel_restrict h yn) a').1 m f hp')
      = elv ((pcoe ℓ K ρ yn a).1 m (cat_comp f (cube_lift h)) hp).
  Proof.
    pose (r := (assoc _ _ _)^ @ ap (cat_comp f) (cube_lift_wk h) @ assoc _ _ _
               : cat_comp (cat_comp f (cube_lift h)) (cube_wk c)
                 = cat_comp (cat_comp f (cube_wk j)) h).
    apply (elv_kan_coe_point K (ap (fun g => cl_at ℓ (rkl_ob m) (y m g)) r^)
             (ap (fun g => de_at ρ (rkl_ob m) (y m g)) r^)).
    exact (ap elv (ea m _ (hp' : ds_holds φ (cat_comp (cat_comp f (cube_wk j)) h)) hp')
           @ elv_pfam a r^ _ _).
  Qed.

End CoePartial.

Arguments elv_kan_coe_point {_ U El Δ E} K {n P P'} eP {s s'} es v v' ev t.
Arguments pcoe_restrict {_ U El Γ Δ} ℓ {E} K ρ {j c} h {y} yn {φ} a a' ea m f hp hp'.
Arguments elv_kan_coe_same {_ U El Δ E} K {n} x xn s s' p v.
Arguments pcoe_at {_ U El Γ Δ} ℓ {E} K ρ {c} y {φ} a m f h.
Arguments pcoe_at_natural {_ U El Γ Δ} ℓ {E} K ρ {c} y yn {φ} a m k g f h h' e.
Arguments pcoe {_ U El Γ Δ} ℓ {E} K ρ {c y} yn {φ} a.
Arguments pcoe_end {_ U El Γ Δ} ℓ {E} K ρ {c y} yn {φ} a m f h p.
