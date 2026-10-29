(** Coercion along a line of contexts is an equivalence. For a line [ℓ]
    with ends [ρ] and [ρ'] and a Kan structure on [E], coercion
    [coe^{ρ→ρ'} : E(ρ) → E(ρ')] has an equivalence structure: the
    extension of a partial element [a] along a partial fibre path [ω] to
    [b] is [a' = Q(ρ, 0)] ([CoeExtend]), the path from [coe a'] to [b] is
    the composite [ω'] ([CoeFibrePath]), and both are uniform
    ([CoeExtendUniform], [CoeFibreUniform]).

    Original, following Cohen, Coquand, Huber and Mörtberg, "Cubical type
    theory", TYPES 2015 (LIPIcs 69, 2018), arXiv 1611.02108v1, section
    7.1, page 16 ("This concludes the proof that f is an equivalence"),
    as an equivalence structure in the sense of section 8.2, Definition
    16, page 21.

    Contents:
    1. The equivalence structure of coercion

    Layer: TypeTheory.
    Dependencies: CoeFibreUniform, CoeExtendUniform, CoeFibrePath,
    CoeExtend, CoeMap, LineEnds, GlueEquivStr, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafTypes; Categories
    Category, Functor, Presheaf, Elements; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration PresheafTypes
  KanFamily KanStructure GlueEquivStr LineEnds CoeMap CoeExtend CoeFibrePath CoeExtendUniform
  CoeFibreUniform.

Section CoeEquivStr.

  Context `{Funext} {U : HSet} {El : U -> HSet}.

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. The equivalence structure of coercion *)

  Definition coe_equivstr {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) : EquivStr (coe_map ℓ K ρ ρ')
    := {| eqv_el := fun n x xn ψ b a ω e => coe_ext ℓ K ρ ρ' xn b a ω e ;
          eqv_path := fun n x xn ψ b a ω e => coe_fib_path ℓ K ρ ρ' xn b a ω e ;
          eqv_el_agree := fun n x xn ψ b a ω e => coe_ext_agree ℓ K ρ ρ' xn b a ω e ;
          eqv_path_agree := fun n x xn ψ b a ω e => coe_fib_path_agree ℓ K ρ ρ' xn b a ω e ;
          eqv_path_fibre := fun n x xn ψ b a ω e => coe_fib_path_fibre ℓ K ρ ρ' xn b a ω e ;
          eqv_el_uniform := fun j n h x xn ψ b a ω e b' a' ω' e' pb pa pω
            => coe_ext_uniform ℓ K ρ ρ' h xn b a ω e b' a' ω' e' pb pa pω ;
          eqv_path_uniform := fun j n h x xn ψ b a ω e b' a' ω' e' pb pa pω
            => coe_fib_path_uniform ℓ K ρ ρ' h xn b a ω e b' a' ω' e' pb pa pω |}.

  (** Its extension is [a' = Q(ρ, 0)]. *)
  Example coe_equivstr_el {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} (x : GenEl (Γ := Γ) (cube n))
    (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (genel_restrict (cube_wk n) x) ψ)
    (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : eqv_el (coe_equivstr ℓ K ρ ρ') x xn ψ b a ω e = coe_ext ℓ K ρ ρ' xn b a ω e
    := idpath.

  (** Its path is the composite [ω']. *)
  Example coe_equivstr_path {Γ Δ : Psh} (ℓ : CtxLine Γ Δ) {E : CodePsh U El (elements Δ)}
    (K : KanStr E) (ρ ρ' : DimEnd Γ) {n : nat} (x : GenEl (Γ := Γ) (cube n))
    (xn : IsNaturalEl x) (ψ : DSieve (cube n))
    (b : PFam (cl_ty ℓ E ρ') x (ds_top (cube n))) (a : PFam (cl_ty ℓ E ρ) x ψ)
    (ω : Tube (cl_ty ℓ E ρ') (genel_restrict (cube_wk n) x) ψ)
    (e : IsFibrePath (coe_map ℓ K ρ ρ') b a ω)
    : eqv_path (coe_equivstr ℓ K ρ ρ') x xn ψ b a ω e = coe_fib_path ℓ K ρ ρ' xn b a ω e
    := idpath.

End CoeEquivStr.

Arguments coe_equivstr {_ U El Γ Δ} ℓ {E} K ρ ρ'.
