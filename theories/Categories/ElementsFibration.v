(** The fibration of elements of a presheaf. For [X : C^op -> Set],
    the opposite of the category of elements of [X] has the pairs
    [(Γ, A)] with [A : X Γ] as objects and as morphisms
    [(Δ, B) -> (Γ, A)] the [s : Δ -> Γ] with [X s A = B]; its projection
    to [C] is a fibration: every morphism is cartesian, and the cleaving
    lifts [s : Δ -> Γ] at [(Γ, A)] to [s] itself out of [(Δ, X s A)].
    The uniqueness of lifts that makes it discrete, UniMath's
    [is_discrete_fibration], is in [ElementsDiscrete].

    Translated from UniMath CategoryTheory.DisplayedCats.Fibrations
    ([is_discrete_fibration], [fibration_from_discrete_fibration],
    [disc_fib_from_preshv], cited for the construction only) into the
    Coq-HoTT foundation, for the
    projection out of the opposite of [Categories/Elements] rather than
    a displayed category; reproved.

    Contents:
    1. The total precategory and its projection
    2. Every morphism is cartesian
    3. The cleaving

    Layer: Categories.

    Provenance: UniMath; module
    UniMath.CategoryTheory.DisplayedCats.Fibrations (is_discrete_fibration,
    fibration_from_discrete_fibration, disc_fib_from_preshv; for the
    construction, unique lifts not stated); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 3053 upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.Categories Require Import Category Functor Elements CartesianMorphism Fibration.

Section ElementsFibration.

  Context `{Funext} {C : PreCategory} (X : Functor (opposite C) hset_precategory).

  (** * 1. The total precategory and its projection *)

  Definition elements_total : PreCategory := opposite (elements X).

  (** The morphism [s : Δ -> Γ] from [(Δ, X s A)] to [(Γ, A)]. *)
  Definition elements_total_mor {Γ Δ : C} (s : hom Δ Γ) (A : X Γ)
    : @hom elements_total _ (Δ; fmor X s A) (Γ; A)
    := (s; idpath).

  Definition elements_proj : Functor elements_total C
    := Build_Functor elements_total C pr1 (fun a b m => m.1) (fun _ => idpath)
         (fun _ _ _ _ _ => idpath).

  Example elements_proj_fmor {Γ Δ : C} (s : hom Δ Γ) (A : X Γ)
    : fmor elements_proj (elements_total_mor s A) = s := idpath.

  (** * 2. Every morphism is cartesian *)

  Lemma iscartesian_elements_proj {a b : elements_total} (m : hom a b)
    : IsCartesian elements_proj m.
  Proof.
    apply build_iscartesian.
    - intros z g h q. cbn in h, q.
      simple refine ((h; _); (idpath, _)).
      + refine (ap (fmor X h) m.2^ @ _).
        refine ((ap10 (fmor_comp X m.1 h) b.2)^ @ _).
        exact (ap (fun s => fmor X s b.2) q^ @ g.2).
      + apply path_elem_mor. exact q^.
    - intros z k k' ep _. exact (path_elem_mor X k k' ep).
  Qed.

  (** * 3. The cleaving *)

  Definition cleaving_elements_proj : Cleaving elements_proj
    := fun a Δ s => Build_CartesianLift _ _ elements_proj a Δ s (Δ; fmor X s a.2) idpath
         (elements_total_mor s a.2) (id_left s)^ (iscartesian_elements_proj _).

  Example cleaving_elements_proj_ob (Γ Δ : C) (A : X Γ) (s : hom Δ Γ)
    : cl_ob (cleaving_elements_proj (Γ; A) Δ s) = (Δ; fmor X s A) := idpath.

End ElementsFibration.
