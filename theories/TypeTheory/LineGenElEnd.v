(** A family over the line of a generalised element, at an end. For a
    line of contexts [ℓ], a total family [Q] of [E] over the line
    [cl_genel ℓ y] of a natural generalised element [y] has a value at
    each end [ρ]: at [g], the value of [Q] at [⟨g, ρ (y g)⟩], whose point
    is that of [E(ρ)] at [y g]. The maps [⟨g, ρ (y g)⟩] are natural in
    [g] because [ρ] and [y] are, so the values form a family of [E(ρ)]
    over [y]. This is Cohen et al.'s [Γ, i : I ⊢ u] read at [i = ρ].

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 15 ([E(i0) = A], a type over [Γ, i : I] at an end).

    Contents:
    1. Ends at a generalised element, and the maps to them
    2. The family at an end

    Layer: TypeTheory.
    Dependencies: LineGenEl, LineEnds, KanFill, KanSubst, KanPiValue,
    KanStructure, KanFamily, CubeCofibration, CubeSieve, CartesianCube,
    PresheafTypes; Categories Category, Functor, NaturalTransformation,
    Presheaf, Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanFill KanPiValue LineEnds LineGenEl.

Section LineGenElEnd.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. Ends at a generalised element, and the maps to them *)

  (** The end [ρ] at the centre of [y], [ρ (y id)]. *)
  Definition de_genel {Γ : Psh} (ρ : DimEnd Γ) {c : nat} (y : GenEl (Γ := Γ) (cube c))
    : dim_term c
    := de_at ρ c (y (cube c) (cat_id _)).

  Example de_genel_point {Γ : Psh} (ρ : DimEnd Γ) {c : nat} (γ : Γ (cube c))
    : de_genel ρ (genel_point γ) = de_at ρ c (@fmor _ _ Γ _ _ (cat_id _) γ)
    := idpath.

  (** [ρ] at [y g] is [ρ (y id)] restricted along [g]. *)
  Lemma de_genel_at {Γ : Psh} (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {m : cart_cube} (g : hom m (cube c))
    : de_at ρ (rkl_ob m) (y m g) = dim_subst (de_genel ρ y) g.
  Proof.
    refine (ap (fun g' => de_at ρ (rkl_ob m) (y m g')) (id_right _)^ @ _).
    refine (ap (de_at ρ (rkl_ob m)) (yn _ _ _ (cat_id _))^ @ _).
    exact (de_natural ρ _ _).
  Qed.

  (** On the face [z = ρ], the last coordinate of [f] is [ρ] at [y (f wk)]. *)
  Lemma de_genel_face {Γ : Psh} (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {m : cart_cube} (f : hom m (cube (S c)))
    (h : ds_holds (cap_sieve c (de_genel ρ y)) f)
    : de_at ρ (rkl_ob m) (y m (cat_comp f (cube_wk c))) = dim_lastof f.
  Proof.
    refine (de_genel_at ρ yn _ @ _).
    refine (dim_subst_comp _ f (cube_wk c) @ _).
    exact (fst (ds_holds_eq _ _ f) h)^.
  Qed.

  (** [⟨g, ρ (y g)⟩ : [m] → [c + 1]]. *)
  Definition end_sect {Γ : Psh} (ρ : DimEnd Γ) {c : nat} (y : GenEl (Γ := Γ) (cube c))
    (m : cart_cube) (g : hom m (cube c)) : hom m (cube (S c))
    := cat_comp (dim_inst (rkl_ob m) (de_at ρ (rkl_ob m) (y m g))) (cube_lift g).

  Example end_sect_last {Γ : Psh} (ρ : DimEnd Γ) {c : nat} (y : GenEl (Γ := Γ) (cube c))
    (m : cart_cube) (g : hom m (cube c))
    : dim_lastof (end_sect ρ y m g) = de_at ρ (rkl_ob m) (y m g)
    := idpath.

  Lemma end_sect_wk {Γ : Psh} (ρ : DimEnd Γ) {c : nat} (y : GenEl (Γ := Γ) (cube c))
    (m : cart_cube) (g : hom m (cube c))
    : cat_comp (end_sect ρ y m g) (cube_wk c) = g.
  Proof.
    unfold end_sect.
    exact ((assoc _ _ _)^ @ ap (cat_comp _) (cube_lift_wk g) @ assoc _ _ _
           @ ap (fun d => cat_comp d g) (dim_inst_wk _ _) @ id_left g).
  Qed.

  Lemma end_sect_natural {Γ : Psh} (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) (m k : cart_cube) (g0 : hom k m) (g : hom m (cube c))
    : cat_comp g0 (end_sect ρ y m g) = end_sect ρ y k (cat_comp g0 g).
  Proof.
    unfold end_sect.
    refine (assoc _ _ _ @ _).
    refine (ap (fun d => cat_comp d (cube_lift g))
              (dim_inst_restrict (j := rkl_ob k) (k := rkl_ob m) g0 _) @ _).
    refine ((assoc _ _ _)^ @ _). refine (ap (cat_comp _) (cube_lift_comp g0 g)^ @ _).
    apply (ap (fun r => cat_comp (dim_inst (rkl_ob k) r) (cube_lift (cat_comp g0 g)))).
    exact ((de_natural ρ g0 _)^ @ ap (de_at ρ (rkl_ob k)) (yn m k g0 g)).
  Qed.

  (** * 2. The family at an end *)

  (** [⟨g, ρ (y g)⟩] lies on the face [z = ρ (y id)]. *)
  Lemma end_sect_holds {Γ : Psh} (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) (m : cart_cube) (g : hom m (cube c))
    : ds_holds (cap_sieve c (de_genel ρ y)) (end_sect ρ y m g).
  Proof.
    apply (snd (ds_holds_eq _ _ _)).
    refine (de_genel_at ρ yn g @ _).
    exact ((ap (dim_subst (de_genel ρ y)) (end_sect_wk ρ y m g))^
           @ dim_subst_comp _ (end_sect ρ y m g) (cube_wk c)).
  Qed.

  (** Every map on that face is [⟨g, ρ (y g)⟩] for its [g = f wk]. *)
  Lemma end_sect_face {Γ : Psh} (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {m : cart_cube} (f : hom m (cube (S c)))
    (h : ds_holds (cap_sieve c (de_genel ρ y)) f)
    : end_sect ρ y m (cat_comp f (cube_wk c)) = f.
  Proof.
    unfold end_sect. refine (_ @ dim_inst_lastof (k := rkl_ob m) f).
    apply (ap (fun r => cat_comp (dim_inst (rkl_ob m) r) (cube_lift (cat_comp f (cube_wk c))))).
    exact (de_genel_face ρ yn f h).
  Qed.

  (** There the line of [y] has the point of [E(ρ)] at [y g]. *)
  Definition end_point {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) (ρ : DimEnd Γ) {c : nat}
    (y : GenEl (Γ := Γ) (cube c)) (m : cart_cube) (g : hom m (cube c))
    : cl_genel ℓ y m (end_sect ρ y m g) = cl_end_at ℓ ρ (rkl_ob m) (y m g)
    := ap (fun g' => @fmor _ _ Δ _ _ (dim_inst (rkl_ob m) (de_at ρ (rkl_ob m) (y m g)))
                       (cl_at ℓ (rkl_ob m) (y m g')))
          (end_sect_wk ρ y m g).

  (** [Q] along the maps [end_sect], for [Q] on a sieve holding them. *)
  Definition pfam_end_sect {Δ : Psh} {E : CodePsh U El (elements Δ)} {Γ : Psh}
    (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {L : GenEl (Γ := Δ) (cube (S c))} {T : DSieve (cube (S c))}
    (hT : forall (m : cart_cube) (g : hom m (cube c)), ds_holds T (end_sect ρ y m g))
    (Q : PFam E L T)
    : PFam E (fun m g => L m (end_sect ρ y m g)) (ds_top (cube c)).
  Proof.
    exists (fun m g _ => Q.1 m (end_sect ρ y m g) (hT m g)).
    intros m k g0 g g' h h' e q.
    exact (Q.2 m k g0 _ _ _ _ e (end_sect_natural ρ yn m k g0 g @ ap _ q)).
  Defined. (* data: the values are those of [Q] *)

  Example pfam_end_sect_value {Δ : Psh} {E : CodePsh U El (elements Δ)} {Γ : Psh}
    (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {L : GenEl (Γ := Δ) (cube (S c))} {T : DSieve (cube (S c))}
    (hT : forall (m : cart_cube) (g : hom m (cube c)), ds_holds T (end_sect ρ y m g))
    (Q : PFam E L T) (m : cart_cube) (g : hom m (cube c)) (u : ds_holds (ds_top (cube c)) g)
    : (pfam_end_sect ρ yn hT Q).1 m g u = Q.1 m (end_sect ρ y m g) (hT m g)
    := idpath.

  (** [Q] at the end [ρ], a family of [E(ρ)] over [y]. *)
  Definition cl_genel_end_on {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {T : DSieve (cube (S c))}
    (hT : forall (m : cart_cube) (g : hom m (cube c)), ds_holds T (end_sect ρ y m g))
    (Q : PFam E (cl_genel ℓ y) T)
    : PFam (cl_ty ℓ E ρ) y (ds_top (cube c))
    := pfam_pull (cl_end ℓ ρ) E
         (pfam_repoint (A := E) (x' := genel_push (cl_end ℓ ρ) y) (end_point ℓ ρ y)
            (pfam_end_sect ρ yn hT Q)).

  Example cl_genel_end_on_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ)
    {E : CodePsh U El (elements Δ)} (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) {T : DSieve (cube (S c))}
    (hT : forall (m : cart_cube) (g : hom m (cube c)), ds_holds T (end_sect ρ y m g))
    (Q : PFam E (cl_genel ℓ y) T) (m : cart_cube) (g : hom m (cube c))
    (u : ds_holds (ds_top (cube c)) g)
    : (cl_genel_end_on ℓ ρ yn hT Q).1 m g u
      = transport (fun w => El (cpsh_ob E (m; w))) (end_point ℓ ρ y m g)
          (Q.1 m (end_sect ρ y m g) (hT m g))
    := idpath.

  (** The same, for a total [Q]. *)
  Definition cl_genel_end {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    (Q : PFam E (cl_genel ℓ y) (ds_top (cube (S c))))
    : PFam (cl_ty ℓ E ρ) y (ds_top (cube c))
    := cl_genel_end_on ℓ ρ yn (T := ds_top (cube (S c))) (fun _ _ => idpath) Q.

  Example cl_genel_end_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    (Q : PFam E (cl_genel ℓ y) (ds_top (cube (S c)))) (m : cart_cube) (g : hom m (cube c))
    (u : ds_holds (ds_top (cube c)) g)
    : (cl_genel_end ℓ ρ yn Q).1 m g u
      = transport (fun w => El (cpsh_ob E (m; w))) (end_point ℓ ρ y m g)
          (Q.1 m (end_sect ρ y m g) idpath)
    := idpath.

End LineGenElEnd.

Arguments end_sect {_ Γ} ρ {c} y m g.
Arguments end_sect_wk {_ Γ} ρ {c} y m g.
Arguments end_sect_natural {_ Γ} ρ {c y} yn m k g0 g.
Arguments end_point {_ Γ Δ} ℓ ρ {c} y m g.
Arguments de_genel {_ Γ} ρ {c} y.
Arguments de_genel_at {_ Γ} ρ {c y} yn {m} g.
Arguments de_genel_face {_ Γ} ρ {c y} yn {m} f h.
Arguments end_sect_holds {_ Γ} ρ {c y} yn m g.
Arguments end_sect_face {_ Γ} ρ {c y} yn {m} f h.
Arguments pfam_end_sect {_ U El Δ E Γ} ρ {c y} yn {L T} hT Q.
Arguments cl_genel_end_on {_ U El Γ Δ} ℓ {E} ρ {c y} yn {T} hT Q.
Arguments cl_genel_end {_ U El Γ Δ} ℓ {E} ρ {c y} yn Q.
