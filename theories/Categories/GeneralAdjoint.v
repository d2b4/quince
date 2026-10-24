(** Freyd's general adjoint functor theorem. A solution set at [d] for
    a functor [G : C -> D] is a family of morphisms [d -> G cᵢ], indexed
    by a type no larger than [C]'s hom-types, through which every
    [d -> G c] factors, merely, by the image of a morphism [cᵢ -> c].
    When [C] is complete and [G] continuous, a solution set is a weakly
    initial family in the category under [d], which is complete; the
    initial-object lemma gives an initial object there, a reflection of
    [d]; and reflections at every [d] form a left adjoint. Conversely,
    a right adjoint is continuous, and its units are one-element
    solution sets. So, in the presence of solution sets, [G] has a left
    adjoint exactly when it is continuous.

    Original, following Leinster, Basic Category Theory, arXiv:1612.09375v2
    (Cambridge Studies in Advanced Mathematics 143), Theorem 6.3.10,
    printed p. 162, with its weakly initial sets of the categories
    [(d ⇒ G)] given as solution sets, and its proof in Appendix A,
    printed pp. 171-172. The solution set is mere, so the reflection is
    built without choice.

    Contents:
    1. Solution sets
    2. The general adjoint functor theorem
    3. The converse

    Layer: Categories.
    Dependencies: Category, Functor, Adjunction, Diagram, Chain,
    Continuity, WeaklyInitial, Terminal, Reflection, Under; Combinatorics
    Graph; Hierarchy Operations, Notations; HoTT Basics, Types,
    Truncations.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Category Functor Adjunction Diagram Chain Continuity
  WeaklyInitial Terminal Reflection Under.

Section GAFT.

  Universes uo uh vo.

  Context {C : PreCategory@{uo uh}} {D : PreCategory@{vo uh}} (G : Functor C D).

  (** * 1. Solution sets *)

  Record SolutionSet (d : D) := {
    sol_index : Type@{uh} ;
    sol_ob : sol_index -> C ;
    sol_arrow : forall i, hom d (G (sol_ob i)) ;
    sol_weak : forall (c : C) (f : hom d (G c)),
      merely {i : sol_index & {k : hom (sol_ob i) c & cat_comp (sol_arrow i) (fmor G k) = f}} }.

  Arguments sol_index {d} _.
  Arguments sol_ob {d} _ _.
  Arguments sol_arrow {d} _ _.
  Arguments sol_weak {d} _ _ _.

  (** The family under [d] of a solution set. *)
  Definition solution_family {d : D} (S : SolutionSet d) : sol_index S -> under G d
    := fun i => under_ob G (sol_arrow S i).

  Example solution_family_pr {d : D} (S : SolutionSet d) (i : sol_index S)
    : (solution_family S i).2.1 = sol_ob S i := idpath.

  Lemma isweaklyinitial_solution {d : D} (S : SolutionSet d)
    : IsWeaklyInitialFamily (solution_family S).
  Proof.
    intros [u [c f]].
    refine (Trunc_functor (-1) _ (sol_weak S c f)).
    intros [i [k e]]. exact (i; under_mor G (solution_family S i) (u; (c; f)) k e).
  Qed.

  (** * 2. The general adjoint functor theorem *)

  Context `{Funext} (lim : HasLimits C) (cont : PreservesLimits G).

  (** The limit under [d] of a solution set's family, an initial object. *)
  Definition solution_limit {d : D} (S : SolutionSet d) : Limit (family_diagram (solution_family S))
    := haslimits_under G lim cont d _ (family_diagram (solution_family S)).

  Example solution_limit_pr {d : D} (S : SolutionSet d)
    : (lim_ob (solution_limit S)).2.1
      = lim_ob (lim _ (map_diagram (under_pr G d) (family_diagram (solution_family S))))
    := idpath.

  Lemma isinitial_solution_limit {d : D} (S : SolutionSet d)
    : IsInitial (lim_ob (solution_limit S)).
  Proof.
    apply (isinitial_limit_family _ (isweaklyinitial_solution S)).
    intros c f g.
    exact (equalizer_of_limit (haslimits_under G lim cont d _ (parallel_diagram f g))).
  Qed.

  Definition gaft_reflection (sol : forall d, SolutionSet d) (d : D) : Reflection G d
    := reflection_of_initial G (isinitial_solution_limit (sol d)).

  Example gaft_reflection_ob (sol : forall d, SolutionSet d) (d : D)
    : refl_ob (gaft_reflection sol d) = (lim_ob (solution_limit (sol d))).2.1
    := idpath.

  (** Leinster's Theorem 6.3.10, the forward direction. *)
  Theorem general_adjoint_functor (sol : forall d, SolutionSet d)
    : Adjunction (reflections_functor (gaft_reflection sol)) G.
  Proof.
    exact (reflections_adjunction (gaft_reflection sol)).
  Defined. (* data: its unit and counit are computed with *)

End GAFT.

Arguments sol_index {C D G d} _.
Arguments sol_ob {C D G d} _ _.
Arguments sol_arrow {C D G d} _ _.
Arguments sol_weak {C D G d} _ _ _.

(** * 3. The converse *)

(** The unit of an adjunction is a one-element solution set. *)
Definition solution_set_of_adjunction {C : PreCategory} {D : PreCategory} {G : Functor C D}
  {F : Functor D C} (A : Adjunction F G) (d : D) : SolutionSet G d
  := let R := reflection_of_adjunction A d in
     Build_SolutionSet G d Unit (fun _ => refl_ob R) (fun _ => refl_arrow R)
       (fun c f => tr (tt; (refl_map R f; refl_beta R f))).

Example solution_set_of_adjunction_ob {C D : PreCategory} {G : Functor C D}
  {F : Functor D C} (A : Adjunction F G) (d : D) (i : Unit)
  : sol_ob (solution_set_of_adjunction A d) i = F d := idpath.

(** Leinster's Theorem 6.3.10: given solution sets, [G] has a left
    adjoint exactly when it is continuous. *)
Theorem general_adjoint_functor_iff `{Funext} {C D : PreCategory} (G : Functor C D)
  (lim : HasLimits C) (sol : forall d, SolutionSet G d)
  : {F : Functor D C & Adjunction F G} <-> PreservesLimits G.
Proof.
  split.
  - intros [F A]. exact (right_adjoint_preserveslimits A).
  - intro cont. exact (_; general_adjoint_functor G lim cont sol).
Qed.
