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
    1. The maps to an end
    2. The family at an end

    Layer: TypeTheory.
    Dependencies: LineGenEl, LineEnds, KanFill, KanSubst, KanPiValue,
    KanStructure, KanFamily, CubeCofibration, CartesianCube,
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

  (** * 1. The maps to an end *)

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

  (** There the line of [y] has the point of [E(ρ)] at [y g]. *)
  Definition end_point {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) (ρ : DimEnd Γ) {c : nat}
    (y : GenEl (Γ := Γ) (cube c)) (m : cart_cube) (g : hom m (cube c))
    : cl_genel ℓ y m (end_sect ρ y m g) = cl_end_at ℓ ρ (rkl_ob m) (y m g)
    := ap (fun g' => @fmor _ _ Δ _ _ (dim_inst (rkl_ob m) (de_at ρ (rkl_ob m) (y m g)))
                       (cl_at ℓ (rkl_ob m) (y m g')))
          (end_sect_wk ρ y m g).

  (** [Q] along the maps [end_sect]. *)
  Definition pfam_end_sect {Δ : Psh} {E : CodePsh U El (elements Δ)} {Γ : Psh}
    (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {L : GenEl (Γ := Δ) (cube (S c))} (Q : PFam E L (ds_top (cube (S c))))
    : PFam E (fun m g => L m (end_sect ρ y m g)) (ds_top (cube c)).
  Proof.
    exists (fun m g _ => Q.1 m (end_sect ρ y m g) idpath).
    intros m k g0 g g' h h' e q.
    exact (Q.2 m k g0 _ _ idpath idpath e (end_sect_natural ρ yn m k g0 g @ ap _ q)).
  Defined. (* data: the values are those of [Q] *)

  Example pfam_end_sect_value {Δ : Psh} {E : CodePsh U El (elements Δ)} {Γ : Psh}
    (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    {L : GenEl (Γ := Δ) (cube (S c))} (Q : PFam E L (ds_top (cube (S c)))) (m : cart_cube)
    (g : hom m (cube c)) (u : ds_holds (ds_top (cube c)) g)
    : (pfam_end_sect ρ yn Q).1 m g u = Q.1 m (end_sect ρ y m g) idpath
    := idpath.

  (** [Q] at the end [ρ], a family of [E(ρ)] over [y]. *)
  Definition cl_genel_end {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (ρ : DimEnd Γ) {c : nat} {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    (Q : PFam E (cl_genel ℓ y) (ds_top (cube (S c))))
    : PFam (cl_ty ℓ E ρ) y (ds_top (cube c))
    := pfam_pull (cl_end ℓ ρ) E
         (pfam_repoint (A := E) (x' := genel_push (cl_end ℓ ρ) y) (end_point ℓ ρ y)
            (pfam_end_sect ρ yn Q)).

  Example line_end_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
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
Arguments pfam_end_sect {_ U El Δ E Γ} ρ {c y} yn {L} Q.
Arguments cl_genel_end {_ U El Γ Δ} ℓ {E} ρ {c y} yn Q.
