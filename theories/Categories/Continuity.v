(** Continuous functors. A functor maps a cone over a diagram to a cone
    over the mapped diagram; it preserves the limits of a diagram when
    it sends every limit cone over it to a limit cone, and it is
    continuous when it does so for every diagram. A right adjoint is
    continuous: a cone over [G ∘ D] from [x] transposes along the
    adjunction to a cone over [D] from [F x], the limit factors it, and
    the factorisations correspond.

    Original, following Leinster, Basic Category Theory, arXiv:1612.09375v2
    (Cambridge Studies in Advanced Mathematics 143), Theorem 6.3.1, printed
    p. 158, which argues through representables; here the factorisations
    are matched directly through the hom-set equivalence and its
    naturality (AdjunctionMate's [adj_left_post] and [adj_right_post]).

    Contents:
    1. Cones mapped by a functor
    2. Preserving limits
    3. Right adjoints are continuous

    Layer: Categories.
    Dependencies: Category, Functor, NaturalTransformation, Adjunction,
    AdjunctionMate, Diagram, Chain; Combinatorics Graph; Hierarchy
    Operations, Notations; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Functor NaturalTransformation Adjunction
  AdjunctionMate Diagram Chain.

(** * 1. Cones mapped by a functor *)

Definition map_cone {J : PreGraph} {C D : PreCategory} (F : Functor C D) {Dg : Diagram J C}
  {c : C} (K : Cone Dg c) : Cone (map_diagram F Dg) (F c).
Proof.
  snapply (Build_Cone J D (map_diagram F Dg) (F c) (fun v => fmor F (cone_mor K v))).
  intros u v e. exact ((fmor_comp F _ _)^ @ ap (fmor F) (cone_comm K e)).
Defined. (* data: its legs are computed with *)

Example map_cone_mor {J : PreGraph} {C D : PreCategory} (F : Functor C D) {Dg : Diagram J C}
  {c : C} (K : Cone Dg c) (v : vertex J)
  : cone_mor (map_cone F K) v = fmor F (cone_mor K v)
  := idpath.

(** * 2. Preserving limits *)

Definition PreservesLimit {J : PreGraph} {C D : PreCategory} (F : Functor C D) (Dg : Diagram J C)
  : Type
  := forall (c : C) (K : Cone Dg c), IsLimCone K -> IsLimCone (map_cone F K).

(** Continuity: preserving the limits of every diagram whose shape is
    no larger than [C]'s hom-types. *)
Definition PreservesLimits@{uo uh vo vh +} {C : PreCategory@{uo uh}} {D : PreCategory@{vo vh}}
  (F : Functor C D) : Type
  := forall (J : PreGraph@{uh uh}) (Dg : Diagram J C), PreservesLimit F Dg.

(** Completeness: a limit of every such diagram. *)
Definition HasLimits@{uo uh +} (C : PreCategory@{uo uh}) : Type
  := forall (J : PreGraph@{uh uh}) (Dg : Diagram J C), Limit Dg.

(** The identity functor is continuous. *)
Example preserveslimits_identity (C : PreCategory) : PreservesLimits (functor_identity C)
  := fun J Dg c K h => h.

(** * 3. Right adjoints are continuous *)

Section RightAdjoint.

  Context `{Funext} {C D : PreCategory} {F : Functor C D} {G : Functor D C} (A : Adjunction F G).

  (** A cone over [G ∘ Dg] from [x], transposed to a cone over [Dg] from [F x]. *)
  Definition adj_left_cone {J : PreGraph} {Dg : Diagram J D} {x : C}
    (K : Cone (map_diagram G Dg) x) : Cone Dg (F x).
  Proof.
    snapply (Build_Cone J D Dg (F x) (fun v => adj_left A (cone_mor K v))).
    intros u v e. exact ((adj_left_post A _ _)^ @ ap (adj_left A) (cone_comm K e)).
  Defined. (* data: its legs are computed with *)

  Example adj_left_cone_mor {J : PreGraph} {Dg : Diagram J D} {x : C}
    (K : Cone (map_diagram G Dg) x) (v : vertex J)
    : cone_mor (adj_left_cone K) v = adj_left A (cone_mor K v)
    := idpath.

  Theorem right_adjoint_preserves_limit {J : PreGraph} (Dg : Diagram J D) : PreservesLimit G Dg.
  Proof.
    intros c K h x K'.
    refine (contr_equiv' _ (equiv_functor_sigma' (adj_hom_equiv A x c)
      (P := fun w => forall v, cat_comp w (cone_mor K v) = cone_mor (adj_left_cone K') v) _)).
    - intro w. apply equiv_functor_forall_id. intro v.
      refine (equiv_concat_l (adj_right_post A w (cone_mor K v))^ _ oE _).
      refine (equiv_concat_r (adj_right_left A (cone_mor K' v)) _ oE _).
      exact (equiv_ap' (adj_hom_equiv A x (dob Dg v)) _ _).
    - exact (h (F x) (adj_left_cone K')).
  Qed.

  Corollary right_adjoint_preserveslimits : PreservesLimits G.
  Proof. intros J Dg. exact (right_adjoint_preserves_limit Dg). Qed.

End RightAdjoint.
