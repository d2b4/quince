(** Cubical sets. A cubical set is a presheaf on the Cartesian cube
    category; its value at [n] is the set of its [n]-cubes, and faces,
    degeneracies and diagonals act on them contravariantly. The
    representable presheaf on [n] is the standard [n]-cube, and the one
    on [1] is the interval: its [m]-cubes are the dimension terms in [m]
    names. Its two endpoints are the constant terms [0] and [1], two
    distinct points of it, and restricting the generic point of the
    interval along the face [x := e] gives the endpoint [e]. Any theory
    presented as a relative monad on [Fin] gives a cube category in the
    same way, the opposite of its Kleisli category, and the Cartesian
    cubes are the one of dimension terms.

    Original, following Buchholtz and Morehouse, "Varieties of cubical
    sets", RAMiCS 2017, arXiv 1701.08189v2, Definition 2 (page 6): a
    cube category is the syntactic category of a theory; and page 1,
    Contributions: cubical sets are presheaves on a cube category;
    Bezem, Coquand and Huber, "A model of type theory in cubical sets",
    TYPES 2013, LIPIcs 26 (2014), page 109: the representable [y I] a
    formal [[0, 1]^I], and section 6.1, page 114: the interval, [I(J) = J ∪ {0, 1}], is [y{x}] for a name
    [x], over their cube category, which has no diagonals.

    Contents:
    1. Cube categories of theories
    2. Cubical sets and standard cubes
    3. The interval and its endpoints

    Layer: TypeTheory.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor NaturalTransformation RelativeMonad
  RelativeKleisli Presheaf Yoneda.
From Quince.TypeTheory Require Import SyntaxMonad CartesianCube.

Section CubicalSets.

  Context `{Funext}.

  (** * 1. Cube categories of theories *)

  (** The cube category of a theory whose terms in [n] names form a
      relative monad on [Fin]: the opposite of its Kleisli category. *)
  Definition cube_cat_of (T : RelMonad fin_functor) : PreCategory := opposite (rel_kleisli T).

  Example cart_cube_of : cart_cube = cube_cat_of cube_relmonad := idpath.

  (** * 2. Cubical sets and standard cubes *)

  Definition cubical_set : PreCategory := presheaf_precategory cart_cube.

  (** The standard [n]-cube, represented by [n]. *)
  Definition std_cube (n : nat) : cubical_set := yoneda_obj cart_cube (cube n).

  (** Its [m]-cubes are the maps from [m] to [n]. *)
  Example std_cube_ob (m n : nat) : (std_cube n : Functor _ _) (cube m) = hom_set _ (cube m) (cube n)
    := idpath.

  (** * 3. The interval and its endpoints *)

  Definition cube_interval : cubical_set := std_cube 1.

  (** Its [m]-cubes are the dimension terms in [m] names. *)
  Example cube_interval_ob (m : nat)
    : ((cube_interval : Functor _ _) (cube m) : Type) = (Fin 1 -> Fin m + Bool)
    := idpath.

  (** The endpoint [e], the constant term [e] in every number of names. *)
  Definition interval_end (e : Bool) : hom (terminal_presheaf cart_cube) cube_interval.
  Proof.
    snapply (Build_NatTrans _ _ (terminal_presheaf cart_cube) (cube_interval : Functor _ _)
               (fun x _ _ => inr e)).
    intros x y f. reflexivity.
  Defined. (* data: its components compute, as the Examples below use *)

  Example interval_end_component (e : Bool) (m : nat) (i : Fin 1)
    : nt_component (interval_end e) (cube m) tt i = inr e
    := idpath.

  (** The generic point of the interval, restricted along the face
      [x := e], is the endpoint [e]. *)
  Example interval_face_end (e : Bool)
    : @fmor _ _ (cube_interval : Functor _ _) (cube 1) (cube 0) (cube_face 0 (inr tt) e)
        (cat_id (cube 1))
      = nt_component (interval_end e) (cube 0) tt
    := idpath.

  Lemma interval_end_ne : interval_end false <> interval_end true.
  Proof.
    intro p.
    exact (false_ne_true
             (path_sum_inr _ (ap (fun s : NatTrans (terminal_presheaf cart_cube)
                                            (cube_interval : Functor _ _)
                                    => nt_component s (cube 0) tt (inr tt)) p))).
  Qed.

End CubicalSets.
