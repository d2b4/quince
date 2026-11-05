(** The pullback of a differential form on [R]ᵐ along a map
    [φ : Rⁿ → Rᵐ], given with a matrix field [J], its Jacobian where it
    has one: [(φ* w) x v = w (φ x) (J x · v)], each vector of the family
    carried by [J x]. A form on [V] pulls back to a form on [U] when [φ]
    maps [U] into [V], since [J x] is linear. The pullback is linear in
    [w], multiplicative, [φ* (a ∧ b) = φ* a ∧ φ* b], and natural,
    [φ* (ψ* w) = (ψ ∘ φ)* w] with the product of the two matrices, as
    the chain rule gives for Jacobians. The pullback of a coordinate
    form [dyᵢ] is [d] of the [i]-th coordinate of [φ] on [U] when [J]'s
    rows are its partials: [φ* (dyᵢ) = dφᵢ], which is Sjamaar's
    definition of the pullback on the [dy_I].

    Original, over [Differential/ExtDeriv] and [Algebra/MatrixRing].
    Sjamaar, *Manifolds and Differential Forms*, revised edition (2017),
    section 3.2, p. 39 (the pullback, [φ* (dyᵢ) = dφᵢ]) and
    Proposition 3.10, p. 40, read in the rendered pages.

    Contents:
    1. The pullback
    2. Forms pull back to forms
    3. Linear, multiplicative and natural
    4. The pullback of [dyᵢ]
    5. Examples

    Layer: Differential.
    Dependencies: Forms, FormPartials, ExtDeriv; Tensor Multilinear,
    Alternating, Wedge, IteratedPartialsOpen; Analysis OpenVec,
    PartialIncrement; Algebra Module, ModuleHom, FreeModule, Matrix,
    MatrixRing; Combinatorics ListSum; Reals Axioms, Ring; Hierarchy
    List, FinSets, Operations, Notations, Update; HoTT Basics, Types,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Update.
From Quince.Reals Require Import Axioms Ring.
From Quince.Combinatorics Require Import ListSum.
From Quince.Algebra Require Import Module ModuleHom FreeModule Matrix MatrixRing.
From Quince.Analysis Require Import OpenVec PartialIncrement.
From Quince.Tensor Require Import Multilinear Alternating Wedge IteratedPartialsOpen.
From Quince.Differential Require Import Forms FormPartials ExtDeriv.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. The pullback *)

(** Each vector of the family is carried by [J x]. *)
Definition pullback {n m k : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
  (J : fvec (R := R) n -> matrix (R := R) m n) (w : form m k) : form n k
  := fun x v => w (phi x) (fun i => matrix_apply (J x) (v i)).

(** * 2. Forms pull back to forms *)

Section Forms.

  Context `{Funext}.

  (** Updating a family, then applying [g] to each entry, updates the
      image family. *)
  Lemma update_map {X Y : Type} {k : nat} (g : X -> Y) (v : Fin k -> X) (a : Fin k) (p : X)
    : (fun i => g (update (X := fun _ => X) v a p i))
      = update (X := fun _ => Y) (fun i => g (v i)) a (g p).
  Proof.
    apply path_forall. intro i.
    destruct (dec_paths a i) as [q | nq].
    - destruct q. rewrite !update_same. reflexivity.
    - rewrite !update_other; [reflexivity | exact nq | exact nq].
  Qed.

  (** A multilinear map read through a linear map in every place is
      multilinear. *)
  Lemma ismultilinear_map_hom {k p q : nat} (f : (Fin k -> fvec (R := R) q) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => fvec (R := R) q) f}
    (g : fvec (R := R) p -> fvec (R := R) q) `{!IsModuleHom (R := R) g}
    : IsMultilinear (R := R) (M := fun _ => fvec (R := R) p) (fun v => f (fun i => g (v i))).
  Proof.
    constructor.
    - intros v a x y. rewrite !update_map, (modulehom_plus g).
      exact (@multilinear_plus R k (fun _ => fvec q) _ _ R _ _ f _ _ a (g x) (g y)).
    - intros v a r x. rewrite !update_map, (modulehom_scalar g).
      exact (@multilinear_scalar R k (fun _ => fvec q) _ _ R _ _ f _ _ a r (g x)).
  Qed.

  Theorem isformon_pullback {n m k : nat} (U : fvec (R := R) n -> HProp)
    (V : fvec (R := R) m -> HProp) (phi : fvec (R := R) n -> fvec (R := R) m)
    (J : fvec (R := R) n -> matrix (R := R) m n) (hphi : forall x, U x -> V (phi x))
    (w : form m k) (hw : IsFormOn V w)
    : IsFormOn U (pullback phi J w).
  Proof.
    intros x u. destruct (hw (phi x) (hphi x u)) as [mw aw]. split.
    - exact (ismultilinear_map_hom (w (phi x)) (matrix_apply (J x))).
    - intros v a b nab e. exact (aw _ a b nab (ap (matrix_apply (J x)) e)).
  Qed.

  (** * 3. Linear, multiplicative and natural *)

  (** Sjamaar's Proposition 3.10(i). *)
  Lemma pullback_plus {n m k : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
    (J : fvec (R := R) n -> matrix (R := R) m n) (a b : form m k)
    : pullback phi J (fun y v => a y v + b y v)
      = fun x v => pullback phi J a x v + pullback phi J b x v.
  Proof. reflexivity. Qed.

  Lemma pullback_scalar {n m k : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
    (J : fvec (R := R) n -> matrix (R := R) m n) (r : R) (a : form m k)
    : pullback phi J (fun y v => r * a y v) = fun x v => r * pullback phi J a x v.
  Proof. reflexivity. Qed.

  (** Proposition 3.10(ii): [φ* (a ∧ b) = φ* a ∧ φ* b]. *)
  Theorem pullback_wedge {n m k l : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
    (J : fvec (R := R) n -> matrix (R := R) m n) (a : form m k) (b : form m l)
    : pullback phi J (wedge a b) = wedge (pullback phi J a) (pullback phi J b).
  Proof. reflexivity. Qed.

  (** Proposition 3.10(iii): [φ* (ψ* w) = (ψ ∘ φ)* w], the matrices
      multiplied as the chain rule multiplies Jacobians. *)
  Theorem pullback_compose {n m p k : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
    (J : fvec (R := R) n -> matrix (R := R) m n) (psi : fvec (R := R) m -> fvec (R := R) p)
    (L : fvec (R := R) m -> matrix (R := R) p m) (w : form p k)
    : pullback phi J (pullback psi L w)
      = pullback (fun x => psi (phi x)) (fun x => matrix_mult (L (phi x)) (J x)) w.
  Proof.
    apply path_forall. intro x. apply path_forall. intro v. unfold pullback.
    apply ap. apply path_forall. intro i. exact (matrix_apply_mult _ _ _)^.
  Qed.

  (** * 4. The pullback of [dyᵢ] *)

  (** [φ* (dyᵢ)] is [d] of the [0]-forms [x ↦ J x i j]. *)
  Lemma pullback_dx {n m : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
    (J : fvec (R := R) n -> matrix (R := R) m n) (i : Fin m)
    : pullback phi J (dx i) = ext_deriv (fun j x _ => J x i j).
  Proof.
    apply path_forall. intro x. apply path_forall. intro v.
    refine (_ @ (ext_deriv_zero_form _ x v)^).
    unfold pullback, dx, matrix_apply. apply sum_fin_ext. intro j. ring_paths.
  Qed.

  (** When [J]'s rows are [φ]'s partials on [U], [φ* (dyᵢ) = dφᵢ] on [U],
      for any family [P] of partials of the [0]-form [φᵢ]. *)
  Theorem pullback_dx_on {n m : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (phi : fvec (R := R) n -> fvec (R := R) m) (J : fvec (R := R) n -> matrix (R := R) m n)
    (i : Fin m)
    (hJ : forall y, U y -> forall j, rpartial (fun z => phi z i) y j (J y i j))
    (P : list (Fin n) -> form n 0) (hP : IsFormPartialsOn U 1 (fun z _ => phi z i) P)
    (x : fvec (R := R) n) (u : U x)
    : pullback phi J (dx i) x = ext_deriv (fun j => P [j]) x.
  Proof.
    rewrite pullback_dx. apply ext_deriv_at. intro j. apply path_forall. intro e.
    exact (rpartial_unique_on U oU _ (fun z => P nil z e) x u j _ _
             (fun z uz => (fst (fst (hP e)) z uz)^) (hJ x u j)
             (snd (fst (hP e)) nil (leq_refl _) x u j)).
  Qed.

End Forms.

(** * 5. Examples *)

Section Examples.

  Context `{Funext}.

  (** Along the identity, with the identity matrix, nothing changes. *)
  Example pullback_id {n k : nat} (w : form n k)
    : pullback (fun x => x) (fun _ => identity_matrix n) w = w.
  Proof.
    apply path_forall. intro x. apply path_forall. intro v. unfold pullback.
    apply ap. apply path_forall. intro i. exact (matrix_apply_identity _).
  Qed.

  (** A [0]-form pulls back to its composite with [φ]. *)
  Example pullback_zero_form {n m : nat} (phi : fvec (R := R) n -> fvec (R := R) m)
    (J : fvec (R := R) n -> matrix (R := R) m n) (f : form m 0) (x : fvec (R := R) n)
    (v : Fin 0 -> fvec (R := R) n)
    : pullback phi J f x v = f (phi x) (fun i => Empty_rec i).
  Proof. unfold pullback. apply ap. apply path_forall. intros []. Qed.

End Examples.
