(** The line in [Δ] of a generalised element of [Γ], for a line of
    contexts [ℓ : Γ(n) → Δ(n + 1)]. A generalised element [y] of [Γ] at
    [[c]] gives one of [Δ] at [[c + 1]]: at [f : [m] → [c + 1]], the
    point [ℓ (y (f wk))] with its last name instantiated by the last
    coordinate of [f]. It is natural when [y] is, it commutes with
    restriction along [h] extended by a fresh name, and for natural [y]
    it has the points of the line [ℓ (y id)]. Composites over it are the
    composites along the line [ℓ] at the points of [y]; its points on
    the face [z = ρ] are those of [E(ρ)] over [y], up to the last
    coordinate only.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 15 (the line [Γ, i : I ⊢ E] at the points of [Γ]).

    Contents:
    1. Maps into a cube with a last name
    2. The line of a generalised element

    Layer: TypeTheory.
    Dependencies: LineEnds, KanPiValue, KanStructure, KanFamily,
    CubeCofibration, CartesianCube; Hierarchy FinSets; Categories Category, Functor,
    Presheaf, Elements, RelativeKleisli; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor Presheaf Elements RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeCofibration KanFamily KanStructure
  KanPiValue LineEnds.

Section LineGenEl.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. Maps into a cube with a last name *)

  (** The last coordinate of [f : [m] → [c + 1]]. *)
  Definition dim_lastof {m : cart_cube} {c : nat} (f : hom m (cube (S c))) : dim_term (rkl_ob m)
    := (f : Fin (S c) -> dim_term (rkl_ob m)) (inr tt).

  Example dim_lastof_inst (c : nat) (r : dim_term c) : dim_lastof (dim_inst c r) = r
    := idpath.

  Lemma dim_lastof_comp {k m : cart_cube} {c : nat} (g : hom k m) (f : hom m (cube (S c)))
    : dim_lastof (cat_comp g f) = dim_subst (dim_lastof f) g.
  Proof. reflexivity. Qed.

  Lemma dim_lastof_lift {m : cart_cube} {k c : nat} (f : hom m (cube (S k)))
    (h : hom (cube k) (cube c))
    : dim_lastof (cat_comp f (cube_lift h)) = dim_lastof f.
  Proof. reflexivity. Qed.

  (** [f] is its first coordinates extended by its last. *)
  Lemma dim_inst_lastof {k c : nat} (f : hom (cube k) (cube (S c)))
    : cat_comp (dim_inst k (dim_lastof f)) (cube_lift (cat_comp f (cube_wk c))) = f.
  Proof.
    apply path_forall. intros [i|[]]; cbn; [|reflexivity].
    change (dim_subst (dim_subst (f (inl i)) (cube_wk k)) (dim_inst k (dim_lastof f))
            = f (inl i)).
    destruct (f (inl i)); reflexivity.
  Qed.

  (** * 2. The line of a generalised element *)

  (** [f ↦ (ℓ (y (f wk)))⟨f z/z⟩]. *)
  Definition cl_genel {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {c : nat} (y : GenEl (Γ := Γ) (cube c))
    : GenEl (Γ := Δ) (cube (S c))
    := fun m f => @fmor _ _ Δ (cube (S (rkl_ob m))) m (dim_inst (rkl_ob m) (dim_lastof f))
                    (cl_at ℓ (rkl_ob m) (y m (cat_comp f (cube_wk c)))).

  Example cl_genel_inst {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {c : nat} (y : GenEl (Γ := Γ) (cube c))
    (r : dim_term c)
    : cl_genel ℓ y (cube c) (dim_inst c r)
      = @fmor _ _ Δ _ _ (dim_inst c r) (cl_at ℓ c (y (cube c) (cat_comp (dim_inst c r) (cube_wk c))))
    := idpath.

  Lemma isnaturalel_cl_genel {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {c : nat}
    {y : GenEl (Γ := Γ) (cube c)} (yn : IsNaturalEl y)
    : IsNaturalEl (cl_genel ℓ y).
  Proof.
    intros m k g f. unfold cl_genel.
    rewrite <- (assoc g f (cube_wk c)), <- (yn m k g _).
    rewrite (cl_natural ℓ (k := rkl_ob k) (n := rkl_ob m) g).
    refine ((ap10 (fmor_comp Δ (dim_inst (rkl_ob m) _) g) _)^ @ _).
    refine (_ @ ap10 (fmor_comp Δ (cube_lift g) (dim_inst (rkl_ob k) _)) _).
    apply (ap (fun e => @fmor _ _ Δ _ _ e _)).
    exact (dim_inst_restrict (j := rkl_ob k) (k := rkl_ob m) g _).
  Qed.

  (** The line of [y] restricted along [h] extended by a fresh name is
      the line of [y] restricted along [h]. *)
  Lemma cl_genel_restrict {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {j c : nat} (h : hom (cube j) (cube c))
    (y : GenEl (Γ := Γ) (cube c)) (m : cart_cube) (f : hom m (cube (S j)))
    : genel_restrict (cube_lift h) (cl_genel ℓ y) m f
      = cl_genel ℓ (genel_restrict h y) m f.
  Proof.
    unfold genel_restrict, cl_genel. rewrite (dim_lastof_lift f h).
    apply (ap (fun g => @fmor _ _ Δ _ _ _ (cl_at ℓ (rkl_ob m) (y m g)))).
    exact ((assoc _ _ _)^ @ ap (cat_comp f) (cube_lift_wk h) @ assoc _ _ _).
  Qed.

  (** For natural [y], the line has the points of the line [ℓ (y id)]. *)
  Lemma cl_genel_point {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {c : nat} {y : GenEl (Γ := Γ) (cube c)}
    (yn : IsNaturalEl y) (m : cart_cube) (f : hom m (cube (S c)))
    : cl_genel ℓ y m f = genel_point (cl_at ℓ c (y (cube c) (cat_id _))) m f.
  Proof.
    unfold cl_genel, genel_point.
    rewrite <- (id_right (cat_comp f (cube_wk c))), <- (yn _ _ _ (cat_id _)).
    rewrite (cl_natural ℓ (k := rkl_ob m) (n := c)).
    refine ((ap10 (fmor_comp Δ (cube_lift _) (dim_inst (rkl_ob m) _)) _)^ @ _).
    apply (ap (fun e => @fmor _ _ Δ _ _ e _)).
    exact (dim_inst_lastof (k := rkl_ob m) f).
  Qed.

End LineGenEl.

Arguments dim_lastof {_ m c} f.
Arguments dim_lastof_comp {_ k m c} g f.
Arguments dim_lastof_lift {_ m k c} f h.
Arguments dim_inst_lastof {_ k c} f.
Arguments cl_genel {_ Γ Δ} ℓ {c} y m f.
Arguments isnaturalel_cl_genel {_ Γ Δ} ℓ {c y} yn m k g f.
Arguments cl_genel_restrict {_ Γ Δ} ℓ {j c} h y m f.
Arguments cl_genel_point {_ Γ Δ} ℓ {c y} yn m f.
