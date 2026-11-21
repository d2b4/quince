(** Finitely presented rings under a commutative ring [k]. The sum of
    two presentations is the base change of the second along the
    constants of the first: [rpres_cring (rpres_sum ξ η)] is isomorphic
    to [rpres_cring (rpres_base (rpres_const ξ) η)], under [rpres_inl]
    and [rpres_inr] on one side and the constants and [rpres_base_map] on
    the other ([rpres_sum_base_equiv]). A commutative ring [A] under [k]
    by [ι] is finitely presented when it is merely isomorphic under [k]
    to a presented ring ([IsFinitelyPresented]); presented rings are
    ([isfinitelypresented_rpres]), so are their base changes
    ([isfinitelypresented_base]) and [k] itself
    ([isfinitelypresented_self]), and the property passes along a ring
    isomorphism under [k] ([isfinitelypresented_equiv]). A ring under
    [k] by a ring homomorphism [ι] is a [k]-algebra for the action
    [r • x = ι r * x] ([isalgebra_ringhom]), and a ring homomorphism
    under [k] is linear for these actions ([ismodulehom_ringhom_under]).

    Original. Cherubini, Coquand and Hutzler, A Foundation for Synthetic
    Algebraic Geometry, arXiv 2307.00073v2, Definition 1.3.2, p. 5: an
    [R]-algebra is finitely presented when there merely are [n], [m],
    [f₁, …, f_m : R[X₁, …, Xₙ]] and an equivalence of [R]-algebras with
    [R[X₁, …, Xₙ]/(f₁, …, f_m)]. Kock, Synthetic Differential Geometry,
    2nd ed. (2006), III.1, p. 133: the finitely presented [k]-algebras
    are closed under [⊗_k], used in the proof of Corollary 1.3. Mathlib
    at 56a00585, Mathlib/RingTheory/FinitePresentation.lean,
    [Algebra.FinitePresentation] (line 44), [equiv] (line 77) and [self]
    (line 195), for the statement shapes. The route follows
    docs/hints/09-algebra.md, "Finitely presented algebras".

    Contents:
    1. The sum as a base change
    2. Finitely presented rings under [k]
    3. Rings under [k] as [k]-algebras

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures Fin.
From Quince.Algebra Require Import RingHom Module ModuleHom AlgebraOver MPoly MPolyMap
  RingPresentation RingPresentationFree RingPresentationSum RingPresentationBase.

Local Open Scope hierarchy_scope.

(** * 1. The sum as a base change *)

Section SumBase.
  Context {k : CommutativeRing} (xi eta : RingPresentation k).

  Local Notation S := (rpres_sum xi eta).
  Local Notation Y := (rpres_base (rpres_const xi) eta).

  Definition rpres_sum_to_base : rpres_cring S -> rpres_cring Y
    := rpres_copair xi eta (rpres_const Y o rpres_const xi)
         (rpres_sol_of_hom xi _ (rpres_const Y) (fun _ => idpath))
         (rpres_base_gen_sol (rpres_const xi) eta).

  Global Instance isringhom_rpres_sum_to_base : IsRingHom rpres_sum_to_base := _.

  Definition rpres_base_to_sum : rpres_cring Y -> rpres_cring S
    := rpres_base_rec (rpres_const xi) eta (rpres_inl xi eta) (rpres_inr xi eta)
         (fun a => rpres_inr_const xi eta a @ (rpres_inl_const xi eta a)^).

  Global Instance isringhom_rpres_base_to_sum : IsRingHom rpres_base_to_sum := _.

  Lemma rpres_sum_to_base_inl (x : rpres_cring xi)
    : rpres_sum_to_base (rpres_inl xi eta x) = rpres_const Y x.
  Proof.
    exact (rpres_copair_inl xi eta _ _ _ x @ rpres_rec_sol_of_hom xi _ (rpres_const Y) _ x).
  Qed.

  Lemma rpres_sum_to_base_inr (y : rpres_cring eta)
    : rpres_sum_to_base (rpres_inr xi eta y) = rpres_base_map (rpres_const xi) eta y.
  Proof. exact (rpres_copair_inr xi eta _ _ _ y). Qed.

  Example rpres_sum_to_base_class (p : mpoly k (rpres_gens S))
    : rpres_sum_to_base (rpres_class S p)
      = mpoly_eval k (rpres_const Y o rpres_const xi)
          (rpres_sum_sol xi eta _ (rpres_sol_of_hom xi _ (rpres_const Y) (fun _ => idpath))
             (rpres_base_gen_sol (rpres_const xi) eta)).1 p := idpath.

  Lemma rpres_base_to_sum_to_base (w : rpres_cring Y)
    : rpres_sum_to_base (rpres_base_to_sum w) = w.
  Proof.
    refine (rpres_hom_ext Y (rpres_sum_to_base o rpres_base_to_sum) idmap _ _ w).
    - intros a. refine (ap rpres_sum_to_base (rpres_base_rec_const _ _ _ _ _ a) @ _).
      exact (rpres_sum_to_base_inl a).
    - intros i. refine (ap (rpres_sum_to_base o rpres_base_to_sum)
                          (rpres_base_map_gen _ eta i)^ @ _).
      refine (ap rpres_sum_to_base (rpres_base_rec_map _ _ _ _ _ _) @ _).
      exact (rpres_sum_to_base_inr _ @ rpres_base_map_gen _ eta i).
  Qed.

  Lemma rpres_sum_to_base_to_sum (z : rpres_cring S)
    : rpres_base_to_sum (rpres_sum_to_base z) = z.
  Proof.
    refine (rpres_sum_hom_ext xi eta (rpres_base_to_sum o rpres_sum_to_base) idmap _ _ z).
    - intros x. refine (ap rpres_base_to_sum (rpres_sum_to_base_inl x) @ _).
      exact (rpres_base_rec_const _ _ _ _ _ x).
    - intros y. refine (ap rpres_base_to_sum (rpres_sum_to_base_inr y) @ _).
      exact (rpres_base_rec_map _ _ _ _ _ y).
  Qed.

End SumBase.

(** The sum of [ξ] and [η] is the base change of [η] along the constants
    of [ξ]. *)
Theorem rpres_sum_base_equiv {k : CommutativeRing} (xi eta : RingPresentation k)
  : {e : rpres_cring (rpres_sum xi eta) <~> rpres_cring (rpres_base (rpres_const xi) eta)
     & (IsRingHom e * (forall x, e (rpres_inl xi eta x) = rpres_const _ x)
        * (forall y, e (rpres_inr xi eta y) = rpres_base_map (rpres_const xi) eta y))%type}.
Proof.
  refine (Build_Equiv _ _ (rpres_sum_to_base xi eta)
            (isequiv_adjointify _ (rpres_base_to_sum xi eta)
               (rpres_base_to_sum_to_base xi eta) (rpres_sum_to_base_to_sum xi eta)); _).
  exact (_, rpres_sum_to_base_inl xi eta, rpres_sum_to_base_inr xi eta).
Defined. (* data: the isomorphism *)

(** * 2. Finitely presented rings under [k] *)

(** [A], under [k] by [ι], is merely isomorphic under [k] to a presented
    ring. *)
Definition IsFinitelyPresented (k : CommutativeRing) {A : Type} `{IsCommutativeRing A}
  (iota : k -> A) : Type
  := merely {xi : RingPresentation k & {e : rpres_cring xi <~> A
       & (IsRingHom e * (forall a, e (rpres_const xi a) = iota a))%type}}.

Lemma isfinitelypresented_rpres {k : CommutativeRing} (xi : RingPresentation k)
  : IsFinitelyPresented k (rpres_const xi).
Proof. exact (tr (xi; (equiv_idmap; (_, fun _ => idpath)))). Qed.

Example isfinitelypresented_free (k : CommutativeRing) (n : nat)
  : IsFinitelyPresented k (rpres_const (rpres_free k n))
  := isfinitelypresented_rpres (rpres_free k n).

Lemma isfinitelypresented_base {k k' : CommutativeRing} (phi : k -> k') `{!IsRingHom phi}
  (xi : RingPresentation k)
  : IsFinitelyPresented k' (rpres_const (rpres_base phi xi)).
Proof. exact (isfinitelypresented_rpres (rpres_base phi xi)). Qed.

(** The property passes along a ring isomorphism under [k]. *)
Lemma isfinitelypresented_equiv {k : CommutativeRing} {A A' : Type} `{IsCommutativeRing A}
  `{IsCommutativeRing A'} (iota : k -> A) (iota' : k -> A') (h : A <~> A') `{!IsRingHom h}
  (hh : forall a, h (iota a) = iota' a)
  : IsFinitelyPresented k iota -> IsFinitelyPresented k iota'.
Proof.
  apply Trunc_functor. intros [xi [e [he hc]]].
  exact (xi; (h oE e; (_, fun a => ap h (hc a) @ hh a))).
Qed.

(** [k] over itself, presented with no generators and no relations. *)
Lemma isfinitelypresented_self (k : CommutativeRing) : IsFinitelyPresented k idmap.
Proof.
  pose (e := Build_Equiv _ _ _ (rpres_free_equiv k 0)).
  refine (tr (rpres_free k 0; (equiv_inverse e; (_, fun a => eissect e a)))).
Qed.

(** * 3. Rings under [k] as [k]-algebras *)

(** The action of [R] on a ring under it by [ι]; a definition, not an
    instance, since a ring under [R] can carry several. *)
Definition scalar_ringhom {R A : Type} `{Mult A} (iota : R -> A) : Scalar R A
  := fun r x => iota r * x.

Example scalar_ringhom_self {R : Type} `{Mult R} (r x : R)
  : scalar_ringhom (A := R) idmap r x = r * x := idpath.

Lemma isalgebra_ringhom {R A : Type} `{IsCommutativeRing R} `{IsCommutativeRing A}
  (iota : R -> A) `{!IsRingHom iota}
  : @IsAlgebra R A _ _ _ _ _ _ _ _ (scalar_ringhom iota).
Proof.
  constructor; [exact _ | |  |].
  - snrefine (Build_IsLeftModule _ _ _ _ _ _ _ _ _ _ _ _ _ _); [exact _ | | | |];
      unfold scalar, scalar_ringhom.
    + intros r s m. exact (ap (fun z => z * m) (ringhom_plus iota r s) @ ring_distr_r _ _ _).
    + intros r m n. exact (ring_distr_l _ _ _).
    + intros r s m.
      exact (ap (fun z => z * m) (ringhom_mult iota r s) @ (sg_assoc (op := mult) _ _ _)^).
    + intros m. exact (ap (fun z => z * m) (ringhom_one iota) @ monoid_unit_l (op := mult) m).
  - intros r x y. exact (sg_assoc (op := mult) (iota r) x y).
  - intros r x y. change (iota r * (x * y) = x * (iota r * y)).
    exact (@commonoid_left_comm _ _ _ iscommutativemonoid_mult_iscommutativering (iota r) x y).
Qed.

(** A ring homomorphism under [R] is linear for these actions. *)
Lemma ismodulehom_ringhom_under {R A B : Type} `{IsCommutativeRing A} `{IsCommutativeRing B}
  (iota : R -> A) (iota' : R -> B) (g : A -> B) `{!IsRingHom g}
  (h : forall r, g (iota r) = iota' r)
  : @IsModuleHom R A B _ (scalar_ringhom iota) _ (scalar_ringhom iota') g.
Proof.
  constructor.
  - exact (ringhom_plus g).
  - intros r m. unfold scalar, scalar_ringhom.
    exact (ringhom_mult g _ _ @ ap (fun z => z * g m) (h r)).
Qed.
