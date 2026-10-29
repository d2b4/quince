(** The square of the extension for coercion. Coercion [w] along a
    line of contexts from the end [ρ] to the end [ρ'] is to be an
    equivalence; for that, an element [b] of [E(ρ')], an element [a] of
    [E(ρ)] on [ψ] and a path [ω] on [ψ] from [w a] to [b] are to be
    extended to all of [Γ] ([CoeExtend]). Given a total family [T] of
    [E(ρ')] over a generalised element [y] that is [w a] on [φ0], the
    square [Q] is [T] filled along the line [ℓ] from [ρ'] to the last
    name, with tube the coercions of [a] on [φ0]: on the face [z = ρ'],
    where the cap and the tube meet, both are [w a]. The cap lies over
    the points of [E(ρ')], the square over the line of [y]; the two agree
    on that face, so the cap is moved along the paths of points there.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 15 ([θ₁], [E] filled from [i1] back to [i] with the path
    [β j] as cap and [u x] on the face [j = 1]). The source fills along
    the reversed line from [i1]; here the filler runs from any end [ρ'],
    the tube is on [j = 0], and every composite has a total cap.

    Contents:
    1. Families moved along points equal on a sieve
    2. The tube and the cap of the square
    3. The square

    Layer: TypeTheory.
    Dependencies: CoePartial, CoeMap, LineGenEl, LineEnds, GlueEquivStr,
    KanFill, KanSubst, KanCoe, KanPiApp, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafTypes; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanFill KanCoe KanPiApp GlueEquivStr LineEnds CoeMap LineGenEl
  CoePartial.

Section CoeSquare.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  Local Notation wk x := (genel_restrict (cube_wk _) x).

  (** * 1. Families moved along points equal on a sieve *)

  (** [t] moved to a line [x'] with the same points on [T]. *)
  Definition pfam_repoint_on {Θ : Psh} {C : CodePsh U El (elements Θ)} {c : cart_cube}
    {x x' : GenEl (Γ := Θ) c} {T : DSieve c}
    (p : forall (m : cart_cube) (f : hom m c), ds_holds T f -> x m f = x' m f)
    (t : PFam C x T) : PFam C x' T.
  Proof.
    exists (fun m f h => transport (fun w => El (cpsh_ob C (m; w))) (p m f h) (t.1 m f h)).
    intros m k g f f' h h' e q. apply elv_inj.
    refine (elv_cpsh_mor C (p m f h)^ (p k f' h')^ (g; e)
              (g; ap (@fmor _ _ Θ m k g) (p m f h) @ e @ (p k f' h')^) idpath
              (elv_transport (fun w => cpsh_ob C (m; w)) _ _) @ _).
    exact (ap elv (t.2 m k g f f' h h' _ q)
           @ (elv_transport (fun w => cpsh_ob C (k; w)) _ _)^).
  Defined. (* data: the moved values are computed with *)

  Example pfam_repoint_on_value {Θ : Psh} {C : CodePsh U El (elements Θ)} {c : cart_cube}
    {x x' : GenEl (Γ := Θ) c} {T : DSieve c}
    (p : forall (m : cart_cube) (f : hom m c), ds_holds T f -> x m f = x' m f)
    (t : PFam C x T) (m : cart_cube) (f : hom m c) (h : ds_holds T f)
    : (pfam_repoint_on p t).1 m f h
      = transport (fun w => El (cpsh_ob C (m; w))) (p m f h) (t.1 m f h)
    := idpath.

  (** * 2. The tube and the cap of the square *)

  (** The end [ρ] at the centre of [y], [ρ (y id)]. *)
  Definition de_genel {Γ : Psh} (ρ : DimEnd Γ) {c : nat} (y : GenEl (Γ := Γ) (cube c))
    : dim_term c
    := de_at ρ c (y (cube c) (cat_id _)).

  Example de_genel_point {Γ : Psh} (ρ : DimEnd Γ) {c : nat} (γ : Γ (cube c))
    : de_genel ρ (genel_point γ) = de_at ρ c (@fmor _ _ Γ _ _ (cat_id _) γ)
    := idpath.

  (** On the face [z = ρ], the last coordinate of [f] is [ρ] at [y (f wk)]. *)
  Lemma de_genel_face {Γ : Psh} (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {m : cart_cube} (f : hom m (cube (S c)))
    (h : ds_holds (cap_sieve c (de_genel ρ y)) f)
    : de_at ρ (rkl_ob m) (y m (cat_comp f (cube_wk c))) = dim_lastof f.
  Proof.
    refine (ap (fun g => de_at ρ (rkl_ob m) (y m g)) (id_right _)^ @ _).
    refine (ap (de_at ρ (rkl_ob m)) (yn _ _ _ (cat_id _))^ @ _).
    refine (de_natural ρ _ _ @ _).
    refine (dim_subst_comp _ f (cube_wk c) @ _).
    exact (fst (ds_holds_eq _ _ f) h)^.
  Qed.

  (** There the points of [E(ρ)] at [y] are those of the line of [y]. *)
  Definition cl_genel_face {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) (ρ : DimEnd Γ) {c : nat}
    {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y) (m : cart_cube)
    (f : hom m (cube (S c))) (h : ds_holds (cap_sieve c (de_genel ρ y)) f)
    : cl_end_at ℓ ρ (rkl_ob m) (y m (cat_comp f (cube_wk c))) = cl_genel ℓ y m f
    := ap (fun r => @fmor _ _ Δ _ _ (dim_inst (rkl_ob m) r)
                      (cl_at ℓ (rkl_ob m) (y m (cat_comp f (cube_wk c)))))
          (de_genel_face ρ yn f h).

  (** A total family [T] of [E(ρ')] at [y], as a cap on the face [z = ρ']
      of the line of [y]. *)
  Definition sq_cap {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (ρ' : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    (T : PFam (cl_ty ℓ E ρ') y (ds_top (cube c))) : Cap E (cl_genel ℓ y) (de_genel ρ' y)
    := pfam_repoint_on (cl_genel_face ℓ ρ' yn)
         (pfam_mono (A := E) (S' := ds_pull (ds_top (cube c)) (cube_wk c))
            (fun _ _ _ => idpath)
            (pfam_push (cl_end ℓ ρ') E (isnaturalel_restrict _ yn) (tube_const T))).

  Example sq_cap_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (ρ' : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    (T : PFam (cl_ty ℓ E ρ') y (ds_top (cube c))) (m : cart_cube) (f : hom m (cube (S c)))
    (h : ds_holds (cap_sieve c (de_genel ρ' y)) f)
    : (sq_cap ℓ ρ' yn T).1 m f h
      = transport (fun w => El (cpsh_ob E (m; w))) (cl_genel_face ℓ ρ' yn m f h)
          (T.1 m (cat_comp f (cube_wk c)) idpath)
    := idpath.

  (** The coercions of [a] on [φ], cut to [φ0]. *)
  Definition sq_tube {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {φ φ0 : DSieve (cube c)}
    (i : forall (m : cart_cube) (f : hom m (cube c)), ds_holds φ0 f -> ds_holds φ f)
    (a : PFam (cl_ty ℓ E ρ) y φ) : Tube E (cl_genel ℓ y) φ0
    := pfam_mono (A := E) (S := ds_pull φ0 (cube_wk c)) (S' := ds_pull φ (cube_wk c))
         (fun m f h => i m (cat_comp f (cube_wk c)) h) (pcoe ℓ K ρ yn a).

  Example sq_tube_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {φ φ0 : DSieve (cube c)}
    (i : forall (m : cart_cube) (f : hom m (cube c)), ds_holds φ0 f -> ds_holds φ f)
    (a : PFam (cl_ty ℓ E ρ) y φ) (m : cart_cube) (f : hom m (cube (S c)))
    (h : ds_holds (ds_pull φ0 (cube_wk c)) f)
    : (sq_tube ℓ K ρ yn i a).1 m f h
      = (pcoe ℓ K ρ yn a).1 m f (i m (cat_comp f (cube_wk c)) h)
    := idpath.

  (** Where [T] is [coe^{ρ→ρ'} a] on [φ0], the tube and the cap agree. *)
  Lemma sq_agree {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {φ φ0 : DSieve (cube c)}
    (i : forall (m : cart_cube) (f : hom m (cube c)), ds_holds φ0 f -> ds_holds φ f)
    (a : PFam (cl_ty ℓ E ρ) y φ) (T : PFam (cl_ty ℓ E ρ') y (ds_top (cube c)))
    (ea : forall (m : cart_cube) (g : hom m (cube c)) (h0 : ds_holds φ0 g),
          elv (T.1 m g idpath) = elv (coe_at ℓ K ρ ρ' (rkl_ob m) (y m g) (a.1 m g (i m g h0))))
    : PAgree (A := E) (sq_tube ℓ K ρ yn i a) (sq_cap ℓ ρ' yn T).
  Proof.
    intros m f h hc. apply elv_inj.
    refine (_ @ (elv_transport (fun w => cpsh_ob E (m; w)) _ _)^).
    refine (_ @ (ea m _ h)^).
    exact (ap (fun t => elv (kan_coe K _ _ _ _ t)) (de_genel_face ρ' yn f hc)^).
  Qed.

  (** * 3. The square *)

  (** [Q = fill^{ρ'→z} T [φ0 ↦ coe^{ρ→z} a]] over the line of [y]. *)
  Definition coe_square {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {φ φ0 : DSieve (cube c)}
    (i : forall (m : cart_cube) (f : hom m (cube c)), ds_holds φ0 f -> ds_holds φ f)
    (a : PFam (cl_ty ℓ E ρ) y φ) (T : PFam (cl_ty ℓ E ρ') y (ds_top (cube c)))
    (ea : forall (m : cart_cube) (g : hom m (cube c)) (h0 : ds_holds φ0 g),
          elv (T.1 m g idpath) = elv (coe_at ℓ K ρ ρ' (rkl_ob m) (y m g) (a.1 m g (i m g h0))))
    : PFam E (cl_genel ℓ y) (ds_top (cube (S c)))
    := kan_fill K (cl_genel ℓ y) (isnaturalel_cl_genel ℓ yn) (de_genel ρ' y) φ0
         (sq_tube ℓ K ρ yn i a) (sq_cap ℓ ρ' yn T) (sq_agree ℓ K ρ ρ' yn i a T ea).

  (** On [φ0], the square is the coercions of [a]. *)
  Lemma coe_square_tube {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {φ φ0 : DSieve (cube c)}
    (i : forall (m : cart_cube) (f : hom m (cube c)), ds_holds φ0 f -> ds_holds φ f)
    (a : PFam (cl_ty ℓ E ρ) y φ) (T : PFam (cl_ty ℓ E ρ') y (ds_top (cube c)))
    (ea : forall (m : cart_cube) (g : hom m (cube c)) (h0 : ds_holds φ0 g),
          elv (T.1 m g idpath) = elv (coe_at ℓ K ρ ρ' (rkl_ob m) (y m g) (a.1 m g (i m g h0))))
    : PAgree (A := E) (sq_tube ℓ K ρ yn i a) (coe_square ℓ K ρ ρ' yn i a T ea).
  Proof. exact (kan_fill_tube K _ _ _ φ0 _ _ (sq_agree ℓ K ρ ρ' yn i a T ea)). Qed.

  (** On the face [z = ρ'], the square is [T]. *)
  Lemma coe_square_cap {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {φ φ0 : DSieve (cube c)}
    (i : forall (m : cart_cube) (f : hom m (cube c)), ds_holds φ0 f -> ds_holds φ f)
    (a : PFam (cl_ty ℓ E ρ) y φ) (T : PFam (cl_ty ℓ E ρ') y (ds_top (cube c)))
    (ea : forall (m : cart_cube) (g : hom m (cube c)) (h0 : ds_holds φ0 g),
          elv (T.1 m g idpath) = elv (coe_at ℓ K ρ ρ' (rkl_ob m) (y m g) (a.1 m g (i m g h0))))
    : PAgree (A := E) (sq_cap ℓ ρ' yn T) (coe_square ℓ K ρ ρ' yn i a T ea).
  Proof. exact (kan_fill_cap K _ _ _ φ0 _ _ (sq_agree ℓ K ρ ρ' yn i a T ea)). Qed.

End CoeSquare.

Arguments pfam_repoint_on {_ U El Θ C c x x' T} p t.
Arguments de_genel {_ Γ} ρ {c} y.
Arguments de_genel_face {_ Γ} ρ {c y} yn {m} f h.
Arguments cl_genel_face {_ Γ Δ} ℓ ρ {c y} yn m f h.
Arguments sq_cap {_ U El Γ Δ} ℓ {E} ρ' {c y} yn T.
Arguments sq_tube {_ U El Γ Δ} ℓ {E} K ρ {c y} yn {φ φ0} i a.
Arguments sq_agree {_ U El Γ Δ} ℓ {E} K ρ ρ' {c y} yn {φ φ0} i a T ea _ _ _ _.
Arguments coe_square {_ U El Γ Δ} ℓ {E} K ρ ρ' {c y} yn {φ φ0} i a T ea.
Arguments coe_square_tube {_ U El Γ Δ} ℓ {E} K ρ ρ' {c y} yn {φ φ0} i a T ea _ _ _ _.
Arguments coe_square_cap {_ U El Γ Δ} ℓ {E} K ρ ρ' {c y} yn {φ φ0} i a T ea _ _ _ _.
