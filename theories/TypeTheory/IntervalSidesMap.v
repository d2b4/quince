(** The partial map [f'] of the Glue type over [Γ × I] and its
    equivalence structure. For a map [w : A → B] over [Γ] with an
    equivalence structure [E], and a Kan structure [β] on [B], the map
    [sides_map] from the partial type [C] of [TypeTheory/IntervalSides]
    to [B] pulled back to [Γ × I] is [w] on the side [0] and the
    identity on [1]; its equivalence structure [sides_equivstr] is [E]
    on [0] and [IdEquivStr.id_equivstr] on [1], both pulled back.
    These are the data [GlueAligned.glue_kan_aligned] takes over
    [Γ × I] and the cofibration [IntervalCof.int_cof].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    proof of Theorem 7.3, page 24: [f' (x, i) ≜ (λ_ : [i = 0] → f x) ∪
    (λ_ : [i = 1] → id)] and [eq' x i ≜ (λu : [i = 0] → eq) ∪ (λu : [i
    = 1] → idEq)]. Their [eq] and [idEq] prove [Equiv], contractible
    fibres (Definition 6.7, page 19); here [E] and [id_equivstr] are
    equivalence structures (Cohen, Coquand, Huber and Mörtberg, arXiv
    1611.02108v1, Definition 16, pages 20–21), which Quince does not yet
    relate to [Equiv] (concept map, section 17, Glue types and a
    univalent universe (c1b)).

    Contents:
    1. The map
    2. The equivalence structure

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements.
From Quince.TypeTheory Require Import CartesianCube CubeSieve CubeCofibration CubicalSet
  PresheafTypes PresheafCofType PresheafPartialMap KanFamily KanStructure KanSubst GlueEquivStr
  GlueEquivSubst IdEquivStr IntervalCof KanCase CaseMap CaseEquivStr IntervalSides.

Section IntervalSidesMap.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation I := (cube_interval : Psh).
  Local Notation sub := (psh_ty_mor U El cart_cube).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation side := (fun c z => int_side U El cofc El_cofc (c := c) z).
  Local Notation side_mor
    := (fun c d u z => int_side_mor U El cofc El_cofc (c := c) (d := d) u z).

  Context {Γ : Psh} (A B : CodePsh U El (elements Γ)) (β : KanStr B)
    (w : CpshMap U El A B) (E : EquivStr w).

  Local Notation pr1 := (presheaf_pr1 cart_cube Γ I).
  Local Notation incl_int := (incl (ctx_int Γ) (int_cof Γ)).
  Local Notation pull X := (sub incl_int (sub pr1 X)).
  Local Notation C := (sides_ty U El cofc El_cofc A B).

  (** * 1. The map *)

  (** [w] pulled back to [(Γ × I)|Φ]. *)
  Definition pull_map : CpshMap U El (pull A) (pull B)
    := cpshmap_pre U El (elements_on_nattrans incl_int)
         (cpshmap_pre U El (elements_on_nattrans pr1) w).

  Example pull_map_value (c : cart_cube) (z : Restr (ctx_int Γ) (int_cof Γ) c)
    (u : El (cpsh_ob A (c; fst z.1)))
    : pull_map.1 (c; z) u = w.1 (c; fst z.1) u := idpath.

  (** The map on the side [b]: [w] on [0], the identity on [1]. *)
  Definition sides_map_side (b : Bool)
    : CpshMap U El (side_ty U El (pull A) (pull B) b) (pull B)
    := match b with false => pull_map | true => cpshmap_id (pull B) end.

  (** [f'], a partial map from [C] to [B] over [Γ × I]. *)
  Definition sides_map : CpshMap U El C (pull B)
    := case_map U El side side_mor (pull A) (pull B) (pull B) sides_map_side.

  Example sides_map_partial : PshPartialMap U El cofc El_cofc (int_cof Γ) C (sub pr1 B)
    := sides_map.

  Example sides_map_end (c : cart_cube) (ρ : Γ c) (u : El (cpsh_ob A (c; ρ)))
    (v : El (cpsh_ob B (c; ρ)))
    : (sides_map.1 (c; ctx_end_restr U El cofc El_cofc Γ false c ρ) u = w.1 (c; ρ) u)
      * (sides_map.1 (c; ctx_end_restr U El cofc El_cofc Γ true c ρ) v = v)
    := (idpath, idpath).

  (** * 2. The equivalence structure *)

  Definition sides_eqv_side (b : Bool) : EquivStr (sides_map_side b)
    := match b with
       | false => eqv_subst incl_int (eqv_subst pr1 E)
       | true => id_equivstr (kan_subst incl_int (sub pr1 B) (kan_subst pr1 B β))
       end.

  (** [eq']: [f'] is an equivalence at every point of [(Γ × I)|Φ]. *)
  Definition sides_equivstr : EquivStr sides_map
    := case_equivstr U El side side_mor (pull A) (pull B) (pull B) sides_map_side
         sides_eqv_side.

  Example sides_equivstr_el {n : nat} (x : GenEl (cube n)) (xn : IsNaturalEl x)
    (ψ : DSieve (cube n)) (y : PFam (pull B) x (ds_top (cube n))) (a : PFam C x ψ)
    (ω : Tube (pull B) (genel_restrict (cube_wk n) x) ψ) (e : IsFibrePath sides_map y a ω)
    : eqv_el sides_equivstr x xn ψ y a ω e
      = case_eqv_el U El side side_mor (pull A) (pull B) (pull B) sides_map_side
          sides_eqv_side x xn ψ y a ω e
    := idpath.

End IntervalSidesMap.
