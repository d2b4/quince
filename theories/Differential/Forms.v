(** Differential forms on [R]ⁿ as fields of alternating maps. A [k]-form
    is a map assigning to each point [x] a real function of families of
    [k] vectors; it is a form on an open set [U] when, at each point of
    [U], that function is multilinear and alternating. Its coefficients
    along a family [v] are the real functions [y ↦ w y v], and a family
    [P] of iterated partials for all of them at once, continuous up to
    order [K], makes [w] of class [C^K] on [U]. The wedge of a [k]-form
    and an [l]-form is the pointwise wedge of [Tensor/Wedge]; it is again
    a form on [U]; it is associative, and graded commutativity holds at
    every point. The
    coordinate [1]-forms [dx j] read the [j]-th coordinate of the one
    vector.

    Original, over [Tensor/Wedge], [WedgeComm], [WedgeAssoc] and
    [Tensor/IteratedPartialsOpen].
    Sjamaar, *Manifolds and Differential Forms*, revised edition (2017),
    Definition 7.16 (p. 99): a [k]-form on [M] is a choice, at each point,
    of an alternating [k]-multilinear map on the tangent space, which
    depends smoothly on the point; here on [R]ⁿ itself, and [IsFormOn]
    asks no regularity, which [IsFormPartialsOn] adds to order [K].
    Proposition 2.1 (p. 19) for graded commutativity, there for chapter
    2's product of forms [Σ f_I dx_I], here for the pointwise wedge.

    Contents:
    1. Forms
    2. The coordinate 1-forms
    3. The wedge of two forms, graded commutative and associative
    4. Examples

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Pow.
From Quince.Algebra Require Import Module FreeModule.
From Quince.Tensor Require Import Multilinear Alternating IteratedPartialsOpen Wedge
  WedgeComm WedgeAssoc.

Local Open Scope hierarchy_scope.

(** * 1. Forms *)

Definition form (n k : nat) : Type
  := fvec (R := R) n -> (Fin k -> fvec (R := R) n) -> R.

(** At each point of [U], a multilinear alternating map. *)
Definition IsFormOn {n k : nat} (U : fvec (R := R) n -> HProp) (w : form n k) : Type
  := forall x, U x
     -> prod (IsMultilinear (R := R) (M := fun _ => fvec (R := R) n) (w x))
             (IsAlternating (w x)).

(** One family [P] of iterated partials, up to order [K] and continuous
    on [U], serves the coefficient [y ↦ w y v] along every family [v]. *)
Definition IsFormPartialsOn `{lem : ExcludedMiddle} `{ua : Univalence}
    {n k : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (w : form n k) (P : list (Fin n) -> form n k) : Type
  := forall v, prod (IsIteratedPartialsOn U K (fun y => w y v) (fun u y => P u y v))
                    (PartialsContinuousOn U K (fun u y => P u y v)).

(** * 2. The coordinate 1-forms *)

Definition dx {n : nat} (j : Fin n) : form n 1 := fun _ v => v fin_zero j.

Lemma isformon_dx {n : nat} (U : fvec (R := R) n -> HProp) (j : Fin n)
  : IsFormOn U (dx j).
Proof.
  intros x _. split.
  - constructor.
    + intros v [[] | []] y z. unfold dx. rewrite !update_fin_one. reflexivity.
    + intros v [[] | []] r y. unfold dx. rewrite !update_fin_one. reflexivity.
  - intros v [[] | []] [[] | []] nab. destruct (nab idpath).
Qed.

(** * 3. The wedge of two forms *)

Section Wedge.

  Definition wedge `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k l : nat} (a : form n k) (b : form n l) : form n (l + k)%nat
    := fun x => wedge_alt (a x) (b x).

  Lemma isformon_wedge `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k l : nat} (U : fvec (R := R) n -> HProp) (a : form n k)
    (b : form n l) (ha : IsFormOn U a) (hb : IsFormOn U b)
    : IsFormOn U (wedge a b).
  Proof.
    intros x u. destruct (ha x u) as [ma _], (hb x u) as [mb _]. split.
    - exact (ismultilinear_wedge_alt (a x) (b x)).
    - exact (isalternating_wedge_alt (a x) (b x)).
  Qed.

  (** Graded commutativity at each point, Sjamaar's Proposition 2.1. *)
  Theorem wedge_comm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k l : nat} (a : form n k) (b : form n l) (x : fvec (R := R) n)
    (v : Fin (l + k)%nat -> fvec (R := R) n)
    : wedge b a x (fun i => v (transport Fin (nat_add_comm k l) i))
      = pow (- 1) (k * l)%nat * wedge a b x v.
  Proof. exact (wedge_alt_comm (a x) (b x) v). Qed.

  (** The wedge is associative at each point. *)
  Theorem wedge_assoc `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n k l m : nat} (a : form n k) (b : form n l) (c : form n m)
    (x : fvec (R := R) n) (v : Fin (m + (l + k))%nat -> fvec (R := R) n)
    : wedge a (wedge b c) x (fun i => v (transport Fin (nat_add_assoc m l k)^ i))
      = wedge (wedge a b) c x v.
  Proof. exact (wedge_alt_assoc (a x) (b x) (c x) v). Qed.

End Wedge.

(** * 4. Examples *)

Section Examples.

  (** [dx j] reads the [j]-th coordinate of its one vector. *)
  Example dx_apply (x : fvec (R := R) 2) (v : Fin 1 -> fvec (R := R) 2)
    : dx fin_last x v = v fin_zero fin_last := idpath.

  (** Every form is its own family of partials of order [0]. *)
  Example isformpartialson_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      {n k : nat} (U : fvec (R := R) n -> HProp) (w : form n k)
    : IsFormPartialsOn U 0 w (fun _ => w).
  Proof.
    intro v. split; [split |].
    - intros y _. reflexivity.
    - intros u lu. destruct (not_lt_zero_r _ lu).
    - intros u lu. destruct (not_lt_zero_r _ lu).
  Qed.

  (** The wedge of two [0]-forms is their product. *)
  Example wedge_zero_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (f g : form n 0) (x : fvec (R := R) n)
    (v : Fin 0 -> fvec (R := R) n)
    : wedge f g x v = f x v * g x v.
  Proof.
    assert (e : forall h : form n 0, h x = fun _ => h x v)
      by (intro h; apply path_forall; intro u; apply ap; apply path_forall; intros []).
    unfold wedge.
    refine (ap (fun a' : (Fin 0 -> fvec (R := R) n) -> R => wedge_alt a' (g x) v) (e f)
            @ ap (fun b' : (Fin 0 -> fvec (R := R) n) -> R => wedge_alt (fun _ => f x v) b' v) (e g)
            @ _).
    exact (wedge_alt_zero_zero _ _ v).
  Qed.

  (** [dx 0 ∧ dx 1 = - (dx 1 ∧ dx 0)] after reordering the two vectors. *)
  Example wedge_dx_anticomm `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (x : fvec (R := R) 2) (v : Fin 2 -> fvec (R := R) 2)
    : wedge (dx fin_last) (dx fin_zero) x (fun i => v (transport Fin (nat_add_comm 1 1) i))
      = - wedge (dx fin_zero) (dx fin_last) x v.
  Proof. rewrite wedge_comm. cbn. cring_paths. Qed.

End Examples.
