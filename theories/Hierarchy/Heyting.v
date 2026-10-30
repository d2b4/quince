(** Heyting algebras: bounded lattices with an exponential, with the
    implication as a derived operation. Bool is one, and every Boolean
    algebra is one through ¬x ⊔ y.

    Translated from UniMath.OrderTheory.Lattice.Heyting (Langston
    Barrett) into the Coq-HoTT foundation; refounded on 2026-10-17 as
    an [IsX] class over an explicit carrier per
    docs/standards/hierarchy.md. Upstream only defines the exponential
    structure (Exponential.v); the class and the two instances are
    added here, and the Boolean one is the lemma upstream's Boolean
    module leaves aborted. Disjunction elimination
    ([heyting_join_elim]) and Peirce's law in a Boolean algebra
    ([boolean_peirce_le], [boolean_peirce]) are original, moved here
    from [Logic/HeytingSemantics] on 2026-10-30.

    Contents:
    1. The class [IsHeytingAlgebra], a proposition
    2. The implication [himp], its adjunction and disjunction
       elimination
    3. Bool is a Heyting algebra
    4. Every Boolean algebra is a Heyting algebra, with Peirce's law

    Layer: Hierarchy.
    Dependencies: Lattice, LatticeOrder, BoundedLattice, Complement,
    DistributiveLattice, BooleanAlgebra, Exponential, Operations,
    Notations, HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import
  Operations Notations Lattice LatticeOrder BoundedLattice Complement
  DistributiveLattice BooleanAlgebra Exponential.
Local Open Scope hierarchy_scope.

(** * 1. The class *)

Class IsHeytingAlgebra (A : Type) `{Meet A, Join A, Top A, Bot A} := {
  heyting_algebra_bounded_lattice :: IsBoundedLattice A ;
  heyting_algebra_exponential : Exponential A }.

Global Instance ishprop_isheytingalgebra `{Funext} {A : Type}
  `{Meet A, Join A, Top A, Bot A}
  : IsHProp (IsHeytingAlgebra A).
Proof.
  apply hprop_allpath. intros [b1 e1] [b2 e2].
  destruct (path_ishprop b1 b2).
  apply ap. apply path_ishprop.
Qed.

(** * 2. The implication *)

Section HeytingOperations.

  Context {A : Type} `{IsHeytingAlgebra A}.

  Definition himp (x y : A) : A := heyting_algebra_exponential x y.

  Definition himp_adjoint_l {x y z : A} : z ≤ himp x y -> z ⊓ x ≤ y :=
    exponential_adjoint_l heyting_algebra_exponential.

  Definition himp_adjoint_r {x y z : A} : z ⊓ x ≤ y -> z ≤ himp x y :=
    exponential_adjoint_r heyting_algebra_exponential.

  Lemma himp_eval (x y : A) : himp x y ⊓ x ≤ y.
  Proof.
    exact (exponential_eval heyting_algebra_exponential x y).
  Qed.

  (** Disjunction elimination: from [z ≤ x ⊔ y], [z ⊓ x ≤ c] and
      [z ⊓ y ≤ c], [z ≤ c]. *)
  Lemma heyting_join_elim {z x y c : A} (h : z ≤ x ⊔ y) (hx : z ⊓ x ≤ c) (hy : z ⊓ y ≤ c)
    : z ≤ c.
  Proof.
    assert (k : z ≤ himp z c).
    { refine (transitivity h (join_le_case _ _ _ _ _)); apply himp_adjoint_r.
      - exact (transport (fun w => w ≤ c) (meet_comm z x) hx).
      - exact (transport (fun w => w ≤ c) (meet_comm z y) hy). }
    exact (transport (fun w => w ≤ c) (meet_idem z) (himp_adjoint_l k)).
  Qed.

End HeytingOperations.

(** * 3. Bool is a Heyting algebra *)

Definition bool_imp (a b : Bool) : Bool := orb (negb a) b.

Lemma bool_is_exponential : is_exponential bool_imp.
Proof.
  intros x y z; destruct x, y, z; split; intro h;
    first [ reflexivity | exact h ].
Qed.

Global Instance isheytingalgebra_bool : IsHeytingAlgebra Bool :=
  {| heyting_algebra_bounded_lattice := isboundedlattice_bool ;
     heyting_algebra_exponential :=
       Build_Exponential bool_imp bool_is_exponential |}.

Example bool_himp_true_false : himp true false = false := idpath.

(** * 4. Every Boolean algebra is a Heyting algebra *)

Section BooleanExponential.

  Context {A : Type} `{IsBooleanAlgebra A}.

  (** Meeting on the right is monotone. *)
  Lemma meet_mono_r {a b : A} (c : A) : a ≤ b -> a ⊓ c ≤ b ⊓ c.
  Proof.
    intro h. apply meet_le_case.
    - exact (transitivity (meet_le_l a c) h).
    - exact (meet_le_r a c).
  Qed.

  Definition boolean_imp (x y : A) : A := compl x ⊔ y.

  Lemma boolean_is_exponential : is_exponential boolean_imp.
  Proof.
    intros x y z; unfold boolean_imp; split.
    - intro h.
      refine (transitivity (meet_mono_r x h) _).
      refine (transport (fun w => w ≤ y) _ (meet_le_r x y)).
      exact ((join_bot_l (x ⊓ y))^
             @ ap (fun w => w ⊔ (x ⊓ y)) (meet_compl x)^
             @ (meet_join_distr_l x (compl x) y)^
             @ meet_comm x (compl x ⊔ y)).
    - intro h.
      assert (p : (z ⊓ x) ⊔ (z ⊓ compl x) = z).
      { exact ((meet_join_distr_l z x (compl x))^
               @ ap (meet z) (join_compl x)
               @ meet_top_r z). }
      refine (transport (fun w => w ≤ compl x ⊔ y) p _).
      apply join_le_case.
      + exact (transitivity h (join_le_r (compl x) y)).
      + exact (transitivity (meet_le_r z (compl x))
                 (join_le_l (compl x) y)).
  Qed.

  (** A named instance: Bool already has its own exponential, and the
      two compute differently. *)
  Definition isheytingalgebra_of_boolean : IsHeytingAlgebra A :=
    {| heyting_algebra_bounded_lattice := boolean_algebra_bounded_lattice ;
       heyting_algebra_exponential :=
         Build_Exponential boolean_imp boolean_is_exponential |}.

  Local Notation bimp := (@himp _ _ _ _ _ isheytingalgebra_of_boolean).

  (** Peirce's law: [(x → y) → x ≤ x]. *)
  Lemma boolean_peirce_le (x y : A) : bimp (bimp x y) x ≤ x.
  Proof.
    set (w := bimp (bimp x y) x).
    assert (k : w ⊓ compl x ≤ ⊥).
    { refine (transport (fun u => _ ≤ u) (meet_compl x) (meet_le_case _ _ _ _ (meet_le_r _ _))).
      refine (transitivity (meet_le_case _ _ _ (meet_le_l _ _) _) (himp_eval (bimp x y) x)).
      exact (transitivity (meet_le_r _ _) (join_le_l (compl x) y)). }
    assert (p : (w ⊓ x) ⊔ (w ⊓ compl x) = w).
    { exact ((meet_join_distr_l w x (compl x))^ @ ap (meet w) (join_compl x) @ meet_top_r w). }
    refine (transport (fun u => u ≤ x) p (join_le_case _ _ _ (meet_le_r _ _) _)).
    exact (transitivity k (bot_le x)).
  Qed.

  Lemma boolean_peirce (x y z : A) : z ≤ bimp (bimp (bimp x y) x) x.
  Proof.
    apply himp_adjoint_r.
    exact (transitivity (meet_le_r _ _) (boolean_peirce_le x y)).
  Qed.

End BooleanExponential.

Example boolean_himp_bool
  : @himp Bool _ _ _ _ isheytingalgebra_of_boolean true false = false
  := idpath.
