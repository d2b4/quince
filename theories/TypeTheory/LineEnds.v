(** Lines of contexts and their ends. A line of contexts from [Γ] to
    [Δ] sends a point [γ] of [Γ] at [[n]] to a point [ℓ γ] of [Δ] at
    [[n + 1]], whose last name is the line's direction, naturally: the
    point of [γ] moved along [h] is [ℓ γ] moved along [h] extended by a
    fresh name. An end of the line is a dimension term [ρ γ] in [[n]],
    natural in [γ]. The end [ρ] gives a map [Γ → Δ], [γ ↦ ℓ γ⟨ρ γ/z⟩],
    and a type [E] over [Δ] gives the type [E(ρ)] over [Γ], fibrant when
    [E] is.

    Cohen et al.'s [Γ, i : I ⊢ E] with [E(i0) = A] and [E(i1) = B] is
    the case [Δ = Γ × I], [ℓ γ = (γ wk, z)] and the ends [0] and [1];
    the composition of the universe (Glue types (d5)) needs the line
    [f ↦ f] extended by a fresh name from [y[n], φ] to [y[n + 1], φ wk],
    which is not a product with the interval, and ends that are any
    terms.

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 15 ("Given Γ ⊢ A, Γ ⊢ B, and Γ, i : I ⊢ E, such that
    E(i0) = A and E(i1) = B"); Angiuli, Brunerie, Coquand, Harper, Hou
    and Licata, "Syntax and models of Cartesian cubical type theory",
    MSCS 31(4) (2021), Definition 1, page 431, for ends that are any
    dimension terms.

    Contents:
    1. Lines and ends
    2. The map of an end
    3. The type at an end

    Layer: TypeTheory.
    Dependencies: KanSubst, KanStructure, KanFamily, KanPiValue,
    CubeCofibration, CartesianCube, PresheafTypes; Categories Category,
    Functor, NaturalTransformation, Presheaf, Elements; HoTT Basics,
    Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure KanSubst KanPiValue.

Section LineEnds.

  Context `{Funext}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. Lines and ends *)

  (** [ℓ : Γ(n) → Δ(n + 1)], natural along [h] extended by a fresh name. *)
  Record CtxLine (Γ Δ : Psh) := {
    cl_at : forall n : nat, Γ (cube n) -> Δ (cube (S n)) ;
    cl_natural : forall (k n : nat) (h : hom (cube k) (cube n)) (γ : Γ (cube n)),
      cl_at k (@fmor _ _ Γ (cube n) (cube k) h γ)
      = @fmor _ _ Δ (cube (S n)) (cube (S k)) (cube_lift h) (cl_at n γ) }.

  (** [ρ : Γ(n) → I(n)], natural. *)
  Record DimEnd (Γ : Psh) := {
    de_at : forall n : nat, Γ (cube n) -> dim_term n ;
    de_natural : forall (k n : nat) (h : hom (cube k) (cube n)) (γ : Γ (cube n)),
      de_at k (@fmor _ _ Γ (cube n) (cube k) h γ) = dim_subst (de_at n γ) h }.

  (** The constant ends [0] and [1]. *)
  Definition de_const (Γ : Psh) (e : Bool) : DimEnd Γ
    := {| de_at := fun n _ => inr e ; de_natural := fun _ _ _ _ => idpath |}.

  Example de_const_at (Γ : Psh) (e : Bool) (n : nat) (γ : Γ (cube n))
    : de_at Γ (de_const Γ e) n γ = inr e := idpath.

  (** * 2. The map of an end *)

  (** The section declares no presheaf: two presheaves declared by
      [Context] took about 5 s to compare in each statement that
      mentions both (pitfalls, "Universes"), so each declaration binds
      its own. *)

  (** [ℓ γ⟨ρ γ/z⟩]. *)
  Definition cl_end_at {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) (ρ : DimEnd Γ) (n : nat) (γ : Γ (cube n))
    : Δ (cube n)
    := @fmor _ _ Δ (cube (S n)) (cube n) (dim_inst n (de_at Γ ρ n γ)) (cl_at Γ Δ ℓ n γ).

  Lemma cl_end_at_natural {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) (ρ : DimEnd Γ) {k n : nat}
    (h : hom (cube k) (cube n)) (γ : Γ (cube n))
    : cl_end_at ℓ ρ k (@fmor _ _ Γ (cube n) (cube k) h γ)
      = @fmor _ _ Δ (cube n) (cube k) h (cl_end_at ℓ ρ n γ).
  Proof.
    unfold cl_end_at. rewrite (de_natural Γ ρ), (cl_natural Γ Δ ℓ).
    refine ((ap10 (fmor_comp Δ (cube_lift h) (dim_inst k _)) _)^ @ _).
    refine (_ @ ap10 (fmor_comp Δ (dim_inst n _) h) _).
    apply (ap (fun g => @fmor _ _ Δ _ _ g (cl_at Γ Δ ℓ n γ))).
    exact (dim_inst_restrict h _)^.
  Qed.

  Definition cl_end_comp {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) (ρ : DimEnd Γ) (c : cart_cube)
    : Γ c -> Δ c
    := fun γ => cl_end_at ℓ ρ (rkl_ob c) γ.

  Lemma cl_end_comp_natural {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) (ρ : DimEnd Γ) (c d : cart_cube)
    (h : hom d c)
    : @cat_comp hset_precategory _ _ (Γ c) (Γ d) (Δ d) (@fmor _ _ Γ c d h) (cl_end_comp ℓ ρ d)
      = @cat_comp hset_precategory _ _ (Γ c) (Δ c) (Δ d) (cl_end_comp ℓ ρ c) (@fmor _ _ Δ c d h).
  Proof.
    apply path_forall. intro γ.
    exact (cl_end_at_natural ℓ ρ (k := rkl_ob d) (n := rkl_ob c) h γ).
  Qed.

  Definition cl_end {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) (ρ : DimEnd Γ) : NatTrans Γ Δ
    := Build_NatTrans _ _ Γ Δ (cl_end_comp ℓ ρ) (cl_end_comp_natural ℓ ρ).

  Example cl_end_value {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) (ρ : DimEnd Γ) (n : nat)
    (γ : Γ (cube n))
    : cl_end ℓ ρ (cube n) γ
      = @fmor _ _ Δ (cube (S n)) (cube n) (dim_inst n (de_at Γ ρ n γ)) (cl_at Γ Δ ℓ n γ)
    := idpath.

  (** * 3. The type at an end *)

  (** [E(ρ)], a type over [Γ]. *)
  Definition cl_ty {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {U : HSet} {El : U -> HSet}
    (E : CodePsh U El (elements Δ)) (ρ : DimEnd Γ) : CodePsh U El (elements Γ)
    := psh_ty_mor U El cart_cube (cl_end ℓ ρ) E.

  Example cl_ty_ob {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {U : HSet} {El : U -> HSet}
    (E : CodePsh U El (elements Δ)) (ρ : DimEnd Γ) (n : nat) (γ : Γ (cube n))
    : cpsh_ob (cl_ty ℓ E ρ) (cube n; γ) = cpsh_ob E (cube n; cl_end_at ℓ ρ n γ)
    := idpath.

  Definition cl_kan {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {U : HSet} {El : U -> HSet}
    (E : CodePsh U El (elements Δ)) (ρ : DimEnd Γ) (K : KanStr E) : KanStr (cl_ty ℓ E ρ)
    := kan_subst (cl_end ℓ ρ) E K.

End LineEnds.

Arguments CtxLine {_} Γ Δ.
Arguments Build_CtxLine {_ Γ Δ} cl_at cl_natural.
Arguments cl_at {_ Γ Δ} _ n γ.
Arguments cl_natural {_ Γ Δ} _ {k n} h γ.
Arguments DimEnd {_} Γ.
Arguments Build_DimEnd {_ Γ} de_at de_natural.
Arguments de_at {_ Γ} _ n γ.
Arguments de_natural {_ Γ} _ {k n} h γ.
Arguments cl_end_at {_ Γ Δ} ℓ ρ n γ.
Arguments cl_end_at_natural {_ Γ Δ} ℓ ρ {k n} h γ.
Arguments cl_end_comp {_ Γ Δ} ℓ ρ c γ.
Arguments cl_end {_ Γ Δ} ℓ ρ.
Arguments cl_ty {_ Γ Δ} ℓ {U El} E ρ.
Arguments cl_kan {_ Γ Δ} ℓ {U El} E ρ K.
