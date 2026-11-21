(** Base change of a presentation of commutative rings along a ring
    homomorphism [φ : k -> k']. The presentation [rpres_base φ ξ] over
    [k'] has the generators of [ξ] and its relations with coefficients
    mapped by [φ]. Its solutions along [f : k' -> B] are the solutions of
    [ξ] along [f ∘ φ] ([rpres_base_sol], [rpres_base_sol_inv], and under
    [Funext] [rpres_base_sol_equiv]). Its ring receives a ring
    homomorphism [rpres_base_map] from that of [ξ], over [φ], and is the
    pushout of [rpres_const ξ] and [φ]: a ring homomorphism [f] out of
    [k'] and one [g] out of [rpres_cring ξ] that agree on [k] give a
    ring homomorphism [rpres_base_rec] out of the base change, extending
    both ([rpres_base_rec_const], [rpres_base_rec_map]), and it is the
    only one ([rpres_base_rec_unique]).

    Original. Kock, Synthetic Differential Geometry, 2nd ed. (2006),
    I.16, p. 62: for a Weil algebra [W = (kⁿ, μ)] and a [k]-algebra [R],
    [R ⊗ W := (Rⁿ, μ_R)], the same structure constants read in [R].
    Mathlib at 56a00585, Mathlib/RingTheory/FiniteStability.lean,
    [Algebra.FinitePresentation.baseChange] (line 56), for the statement
    shape. The route follows docs/hints/09-algebra.md, "Finitely
    presented algebras".

    Contents:
    1. The base change and its solutions
    2. The map from the presented ring
    3. The pushout

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures Fin.
From Quince.Algebra Require Import RingHom MPoly MPolyMap RingPresentation.

Local Open Scope hierarchy_scope.

(** * 1. The base change and its solutions *)

Definition rpres_base {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  (xi : RingPresentation k) : RingPresentation k'
  := {| rpres_gens := rpres_gens xi ;
        rpres_rels := rpres_rels xi ;
        rpres_rel := fun j => mpoly_map phi (rpres_gens xi) (rpres_rel xi j) |}.

Example rpres_base_rel {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  (xi : RingPresentation k) (j : Fin (rpres_rels xi))
  : rpres_rel (rpres_base phi xi) j = mpoly_map phi (rpres_gens xi) (rpres_rel xi j)
  := idpath.

Section Base.
  Context {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi} (xi : RingPresentation k).

  Local Notation X := (rpres_base phi xi).

  Definition rpres_base_sol {B : Type} `{IsCommutativeRing B} (f : k' -> B) `{!IsRingHom f}
    (b : rpres_sol xi (f o phi)) : rpres_sol X f
    := (b.1; fun j => mpoly_eval_map phi f b.1 (rpres_rel xi j) @ b.2 j).

  Definition rpres_base_sol_inv {B : Type} `{IsCommutativeRing B} (f : k' -> B)
    `{!IsRingHom f} (b : rpres_sol X f) : rpres_sol xi (f o phi)
    := (b.1; fun j => (mpoly_eval_map phi f b.1 (rpres_rel xi j))^ @ b.2 j).

  Example rpres_base_sol_point {B : Type} `{IsCommutativeRing B} (f : k' -> B)
    `{!IsRingHom f} (b : rpres_sol xi (f o phi)) : (rpres_base_sol f b).1 = b.1 := idpath.

  (** The solutions of the base change along [f] are those of [ξ] along
      [f ∘ φ]. *)
  Definition rpres_base_sol_equiv `{Funext} {B : Type} `{IsCommutativeRing B} (f : k' -> B)
    `{!IsRingHom f} : rpres_sol xi (f o phi) <~> rpres_sol X f.
  Proof.
    srapply equiv_adjointify.
    - exact (rpres_base_sol f).
    - exact (rpres_base_sol_inv f).
    - intros [b hb]. apply path_sigma_hprop. reflexivity.
    - intros [b hb]. apply path_sigma_hprop. reflexivity.
  Defined. (* computes: the maps are rpres_base_sol and rpres_base_sol_inv *)

  (** * 2. The map from the presented ring *)

  (** The generators of the base change solve [ξ] along its constants
      after [φ]. *)
  Definition rpres_base_gen_sol : rpres_sol xi (B := rpres_cring X) (rpres_const X o phi)
    := rpres_base_sol_inv (rpres_const X)
         (rpres_sol_of_hom X (rpres_const X) idmap (fun _ => idpath)).

  Definition rpres_base_map : rpres_cring xi -> rpres_cring X
    := rpres_rec xi (rpres_const X o phi) rpres_base_gen_sol.

  Global Instance isringhom_rpres_base_map : IsRingHom rpres_base_map := _.

  Example rpres_base_map_class (p : mpoly k (rpres_gens xi))
    : rpres_base_map (rpres_class xi p)
      = mpoly_eval k (rpres_const X o phi) (rpres_gen X) p := idpath.

  Theorem rpres_base_map_const (a : k)
    : rpres_base_map (rpres_const xi a) = rpres_const X (phi a).
  Proof. exact (rpres_rec_const xi _ _ a). Qed.

  Theorem rpres_base_map_gen (i : Fin (rpres_gens xi))
    : rpres_base_map (rpres_gen xi i) = rpres_gen X i.
  Proof. exact (rpres_rec_gen xi _ _ i). Qed.

  (** * 3. The pushout *)

  Context {B : Type} `{IsCommutativeRing B} (f : k' -> B) `{!IsRingHom f}
    (g : rpres_cring xi -> B) `{!IsRingHom g}
    (hg : forall a, g (rpres_const xi a) = f (phi a)).

  Definition rpres_base_rec_sol : rpres_sol X f
    := rpres_base_sol f (rpres_sol_of_hom xi (f o phi) g hg).

  Definition rpres_base_rec : rpres_cring X -> B := rpres_rec X f rpres_base_rec_sol.

  Global Instance isringhom_rpres_base_rec : IsRingHom rpres_base_rec := _.

  Example rpres_base_rec_class (p : mpoly k' (rpres_gens xi))
    : rpres_base_rec (rpres_class X p) = mpoly_eval k' f (fun i => g (rpres_gen xi i)) p
    := idpath.

  Theorem rpres_base_rec_const (a' : k') : rpres_base_rec (rpres_const X a') = f a'.
  Proof. exact (rpres_rec_const X f _ a'). Qed.

  Theorem rpres_base_rec_map (x : rpres_cring xi) : rpres_base_rec (rpres_base_map x) = g x.
  Proof.
    refine (rpres_hom_ext xi (rpres_base_rec o rpres_base_map) g _ _ x).
    - intros a. refine (ap rpres_base_rec (rpres_base_map_const a) @ _).
      exact (rpres_base_rec_const (phi a) @ (hg a)^).
    - intros i. refine (ap rpres_base_rec (rpres_base_map_gen i) @ _).
      exact (rpres_rec_gen X f rpres_base_rec_sol i).
  Qed.

  Theorem rpres_base_rec_unique (h : rpres_cring X -> B) `{!IsRingHom h}
    (hc : forall a', h (rpres_const X a') = f a')
    (hm : forall x, h (rpres_base_map x) = g x) (y : rpres_cring X)
    : h y = rpres_base_rec y.
  Proof.
    refine (rpres_rec_unique X f rpres_base_rec_sol h hc _ y).
    intros i. exact ((ap h (rpres_base_map_gen i))^ @ hm (rpres_gen xi i)).
  Qed.

End Base.
