(** Presented commutative rings. A presentation over a commutative ring
    [k] is a number [n] of generators, a number [m] of relations and the
    relations [q : Fin m -> mpoly k n] ([RingPresentation]). The ring it
    presents, [rpres_cring], is the polynomial ring [mpoly k n] divided
    by the ideal the relations generate, with constants [rpres_const]
    (a ring homomorphism from [k]) and generators [rpres_gen], at which
    every relation is zero ([rpres_rel_zero]). For a commutative ring
    [B] under [k] by a ring homomorphism [f], a solution is a point
    [b : Fin n -> B] at which every relation evaluates to zero along [f]
    ([rpres_sol]). A solution gives a ring homomorphism [rpres_rec] over
    [f] taking the generators to [b] ([rpres_rec_const], [rpres_rec_gen]),
    the only one ([rpres_rec_unique]); so two ring homomorphisms out of
    the presented ring that agree on constants and generators agree
    ([rpres_hom_ext]), and, under [Funext], the ring homomorphisms over
    [f] are equivalent to the solutions ([rpres_hom_equiv]). At [f] the
    identity of [k] this says that the spectrum of the presented ring,
    its homomorphisms to [k] over [k], is the type of solutions in [k].

    The statements are over a ring under [k] given by a ring
    homomorphism, not over a [k]-algebra with a scalar action. Elements
    of a presented ring have no normal form here, and without
    [Univalence] nothing says that a polynomial zero in the presented ring
    lies in the ideal; presented rings are compared through [rpres_rec]
    and [rpres_hom_ext].

    Original. Kock, Synthetic Differential Geometry, 2nd ed. (2006),
    I.12, p. 43: a finitely presented [k]-algebra is
    [k[X₁, …, Xₙ]/(f₁, …, f_m)] (12.1), carving out of [Cⁿ] the solutions
    of the [f_i]. Cherubini, Coquand and Hutzler, A Foundation for
    Synthetic Algebraic Geometry, arXiv 2307.00073v2, 8.1.2, p. 31: a
    presentation [ξ = (n, m, q₁, …, q_m)], the extension
    [ι : L → L_ξ] with its solution [s_ξ], and the unique map [i(f, s)]
    with [i(f, s) s_ξ = s] and [i(f, s) ∘ ι = f]; Definition 1.3.9, p. 6,
    the spectrum [Hom_{R-Alg}(A, R)]. The route follows
    docs/hints/09-algebra.md, "Presented commutative rings".

    Contents:
    1. Presentations and the presented ring
    2. Solutions and the recursor
    3. Uniqueness
    4. Homomorphisms and solutions

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures Fin.
From Quince.Algebra Require Import RingHom KernelImage Ideal IdealGenerated QuotientRing
  Polynomial PolyRing PolyEval MPoly MPolyMap.

Local Open Scope hierarchy_scope.

(** * 1. Presentations and the presented ring *)

(** [n] generators and [m] relations, polynomials in the generators. *)
Record RingPresentation (k : CommutativeRing) := {
  rpres_gens : nat ;
  rpres_rels : nat ;
  rpres_rel : Fin rpres_rels -> mpoly k rpres_gens }.

Arguments rpres_gens {k} _.
Arguments rpres_rels {k} _.
Arguments rpres_rel {k} _ _.

Section Presented.
  Context {k : CommutativeRing} (xi : RingPresentation k).

  Local Notation n := (rpres_gens xi).
  Local Notation P := (mpoly k (rpres_gens xi)).

  (** The relations, as a predicate on the polynomials. *)
  Definition rpres_relators (p : P) : Type
    := {j : Fin (rpres_rels xi) & rpres_rel xi j = p}.

  Definition rpres_ideal : P -> Type := ideal_generated rpres_relators.

  Global Instance isideal_rpres_ideal : IsIdeal rpres_ideal := isideal_generated _.

  Definition rpres_carrier : Type := qr_carrier rpres_ideal.

  (** The presented ring [k[X₁, …, Xₙ]/(q₁, …, q_m)]. *)
  Definition rpres_cring : CommutativeRing
    := Build_CommutativeRing rpres_carrier _ _ _ _ _ (iscommutativering_qr rpres_ideal).

  Definition rpres_class : P -> rpres_cring := qr_class rpres_ideal.

  Global Instance isringhom_rpres_class : IsRingHom rpres_class
    := isringhom_qr_class rpres_ideal.

  Definition rpres_const (a : k) : rpres_cring := rpres_class (mpoly_const k n a).

  Global Instance isringhom_rpres_const : IsRingHom rpres_const
    := isringhom_compose (mpoly_const k n) rpres_class.

  Definition rpres_gen (i : Fin n) : rpres_cring := rpres_class (mpoly_var k n i).

  Example rpres_gen_class (i : Fin n) : rpres_gen i = rpres_class (mpoly_var k n i)
    := idpath.

  (** Every relation is zero in the presented ring. *)
  Lemma rpres_rel_zero (j : Fin (rpres_rels xi)) : rpres_class (rpres_rel xi j) = 0.
  Proof.
    exact (qr_class_ideal rpres_ideal _ (ideal_generated_in rpres_relators _ (j; idpath))).
  Qed.

  (** * 2. Solutions and the recursor *)

  Context {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}.

  (** A solution of the relations in [B], along [f]. *)
  Definition rpres_sol : Type
    := {b : Fin n -> B & forall j, mpoly_eval k f b (rpres_rel xi j) = 0}.

  (** Evaluation at a solution vanishes on the ideal of the relations. *)
  Lemma rpres_vanish (b : rpres_sol) (p : P) : rpres_ideal p -> mpoly_eval k f b.1 p = 0.
  Proof.
    refine (ideal_generated_rec rpres_relators (kernel (eB := 0) (mpoly_eval k f b.1))
              (IsIdeal0 := isideal_kernel (mpoly_eval k f b.1)) _ p).
    intros x [j r]. destruct r. exact (b.2 j).
  Qed.

  (** CCH's [i(f, s)]. *)
  Definition rpres_rec (b : rpres_sol) : rpres_cring -> B
    := qr_rec rpres_ideal (mpoly_eval k f b.1) (rpres_vanish b).

  Global Instance isringhom_rpres_rec (b : rpres_sol) : IsRingHom (rpres_rec b)
    := isringhom_qr_rec rpres_ideal _ _.

  Example rpres_rec_class (b : rpres_sol) (p : P)
    : rpres_rec b (rpres_class p) = mpoly_eval k f b.1 p := idpath.

  Theorem rpres_rec_const (b : rpres_sol) (a : k) : rpres_rec b (rpres_const a) = f a.
  Proof. exact (mpoly_eval_const k f b.1 a). Qed.

  Theorem rpres_rec_gen (b : rpres_sol) (i : Fin n) : rpres_rec b (rpres_gen i) = b.1 i.
  Proof. exact (mpoly_eval_var k f b.1 i). Qed.

  (** * 3. Uniqueness *)

  Theorem rpres_rec_unique (b : rpres_sol) (g : rpres_cring -> B) `{!IsRingHom g}
    (hc : forall a, g (rpres_const a) = f a) (hv : forall i, g (rpres_gen i) = b.1 i)
    (x : rpres_cring) : g x = rpres_rec b x.
  Proof.
    refine (qr_rec_unique rpres_ideal (mpoly_eval k f b.1) (rpres_vanish b) g _ x).
    exact (mpoly_eval_unique k f b.1 (g o rpres_class) hc hv).
  Qed.

  (** A homomorphism over [f] gives a solution: its values at the
      generators. *)
  Definition rpres_sol_of_hom (g : rpres_cring -> B) `{!IsRingHom g}
    (hc : forall a, g (rpres_const a) = f a) : rpres_sol.
  Proof.
    refine (fun i => g (rpres_gen i); _).
    intros j.
    refine ((mpoly_eval_unique k f _ (g o rpres_class) hc (fun _ => idpath) _)^ @ _).
    exact (ap g (rpres_rel_zero j) @ ringhom_zero g).
  Defined. (* data: the point, read by rpres_rec and rpres_hom_equiv *)

End Presented.

(** Two ring homomorphisms out of a presented ring that agree on constants
    and on generators agree. *)
Theorem rpres_hom_ext {k : CommutativeRing} (xi : RingPresentation k) {B : Type}
  `{IsCommutativeRing B} (g g' : rpres_cring xi -> B) `{!IsRingHom g} `{!IsRingHom g'}
  (hc : forall a, g (rpres_const xi a) = g' (rpres_const xi a))
  (hv : forall i, g (rpres_gen xi i) = g' (rpres_gen xi i)) (x : rpres_cring xi)
  : g x = g' x.
Proof.
  revert x. srapply Quotient_ind_hprop. intros p.
  exact (mpoly_hom_ext k (g o rpres_class xi) (g' o rpres_class xi) hc hv p).
Qed.

(** * 4. Homomorphisms and solutions *)

(** A homomorphism over [f] is the recursor at the solution it gives. *)
Lemma rpres_rec_sol_of_hom {k : CommutativeRing} (xi : RingPresentation k) {B : Type}
  `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f} (g : rpres_cring xi -> B)
  `{!IsRingHom g} (hc : forall a, g (rpres_const xi a) = f a) (x : rpres_cring xi)
  : rpres_rec xi f (rpres_sol_of_hom xi f g hc) x = g x.
Proof.
  exact (rpres_rec_unique xi f (rpres_sol_of_hom xi f g hc) g hc (fun _ => idpath) x)^.
Qed.

(** The ring homomorphisms over [f] out of the presented ring are its
    solutions in [B]. At [f] the identity of [k], the spectrum is the type
    of solutions in [k] (CCH, Definition 1.3.9 and 8.1.2). *)
Theorem rpres_hom_equiv `{Funext} {k : CommutativeRing} (xi : RingPresentation k)
  {B : Type} `{IsCommutativeRing B} (f : k -> B) `{!IsRingHom f}
  : {g : rpres_cring xi -> B & (IsRingHom g * (forall a, g (rpres_const xi a) = f a))%type}
    <~> rpres_sol xi f.
Proof.
  srapply equiv_adjointify.
  - intros [g [hg hc]]. exact (rpres_sol_of_hom xi f g hc).
  - intros b. exact (rpres_rec xi f b; (_, rpres_rec_const xi f b)).
  - intros b. apply path_sigma_hprop. funext i. exact (rpres_rec_gen xi f b i).
  - intros [g [hg hc]]. apply path_sigma_hprop. funext x.
    exact (rpres_rec_sol_of_hom xi f g hc x).
Defined. (* computes: the maps are rpres_sol_of_hom and rpres_rec *)
