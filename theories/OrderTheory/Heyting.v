(** Exponentials in a lattice: a binary operation [x ⇒ y] right
    adjoint to meeting with x, the structure that makes a bounded
    lattice a Heyting algebra.  Also: exponentials are unique, Bool has
    one, and every Boolean algebra has one given by ¬x ⊔ y.

    Translated from UniMath.OrderTheory.Lattice.Heyting (Langston
    Barrett) into the Coq-HoTT foundation.  Upstream only defines the
    structure; the uniqueness lemma and the two examples are added
    here.  The Boolean example is the lemma upstream's Boolean module
    leaves aborted.

    Contents:
    1. Exponentials [is_exponential], [exponential]
    2. Evaluation and uniqueness
    3. Bool has an exponential
    4. Every Boolean algebra has an exponential

    Layer: OrderTheory.
    Dependencies: Lattice, BoundedLattice, Complement,
    DistributiveLattice, BooleanAlgebra, HoTT Basics, Types.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.OrderTheory Require Import
  Lattice BoundedLattice Complement DistributiveLattice BooleanAlgebra.

Local Open Scope lattice_scope.

(** * 1. Exponentials *)

Section Exponential.

  Context (L : Lattice).

  Definition is_exponential (imp : L -> L -> L) : Type :=
    forall x y z : L, lattice_le z (imp x y) <-> lattice_le (z ⊓ x) y.

  Global Instance ishprop_is_exponential `{Funext} (imp : L -> L -> L)
    : IsHProp (is_exponential imp).
  Proof.
    unfold is_exponential, iff. exact _.
  Qed.

  Record exponential := {
    exponential_map :> L -> L -> L ;
    exponential_is_exponential : is_exponential exponential_map
  }.

  (** * 2. Evaluation and uniqueness *)

  Definition exponential_adjoint_l (e : exponential) {x y z : L}
    : lattice_le z (e x y) -> lattice_le (z ⊓ x) y :=
    fst (exponential_is_exponential e x y z).

  Definition exponential_adjoint_r (e : exponential) {x y z : L}
    : lattice_le (z ⊓ x) y -> lattice_le z (e x y) :=
    snd (exponential_is_exponential e x y z).

  Lemma exponential_eval (e : exponential) (x y : L)
    : lattice_le (e x y ⊓ x) y.
  Proof.
    exact (exponential_adjoint_l e (reflexivity (e x y))).
  Qed.

  Lemma path_exponential_map `{Funext} (e e' : exponential)
    : exponential_map e = exponential_map e'.
  Proof.
    apply path_forall; intro x; apply path_forall; intro y.
    apply (antisymm_lattice_le L).
    - exact (exponential_adjoint_r e' (exponential_eval e x y)).
    - exact (exponential_adjoint_r e (exponential_eval e' x y)).
  Qed.

  Lemma path_exponential `{Funext} (e e' : exponential) : e = e'.
  Proof.
    destruct e as [e He], e' as [e' He'].
    pose proof (p := path_exponential_map
                       (Build_exponential e He) (Build_exponential e' He')).
    cbn in p. destruct p.
    apply ap. apply path_ishprop.
  Qed.

End Exponential.

Arguments exponential_map {L} e x y.
Arguments exponential_is_exponential {L} e x y z.
Arguments Build_exponential {L} _ _.

(** * 3. Bool has an exponential *)

Definition bool_imp (a b : Bool) : Bool := orb (negb a) b.

Lemma bool_is_exponential : is_exponential bool_lattice bool_imp.
Proof.
  intros x y z; destruct x, y, z; split; intro h;
    first [ reflexivity | exact h ].
Qed.

Definition bool_exponential : exponential bool_lattice :=
  Build_exponential (L := bool_lattice) bool_imp bool_is_exponential.

Example bool_imp_true_false : bool_exponential true false = false := idpath.

(** * 4. Every Boolean algebra has an exponential *)

Section BooleanExponential.

  Context (B : BooleanAlgebra).

  (** Meeting on the right is monotone. *)
  Lemma meet_mono_r {a b : B} (c : B)
    : lattice_le a b -> lattice_le (a ⊓ c) (b ⊓ c).
  Proof.
    intro h. apply meet_le_case.
    - exact (transitivity (meet_le_l B a c) h).
    - exact (meet_le_r B a c).
  Qed.

  Definition ba_imp (x y : B) : B := ba_not B x ⊔ y.

  Lemma ba_is_exponential : is_exponential B ba_imp.
  Proof.
    intros x y z; unfold ba_imp; split.
    - intro h.
      refine (transitivity (meet_mono_r x h) _).
      refine (transport (fun w => lattice_le w y) _ (meet_le_r B x y)).
      exact ((join_bot_l B (x ⊓ y))^
             @ ap (fun w => w ⊔ (x ⊓ y)) (ba_meet_not B x)^
             @ (ba_distributive B x (ba_not B x) y)^
             @ meet_comm B x (ba_not B x ⊔ y)).
    - intro h.
      assert (p : (z ⊓ x) ⊔ (z ⊓ ba_not B x) = z).
      { exact ((ba_distributive B z x (ba_not B x))^
               @ ap (lattice_meet z) (ba_join_not B x)
               @ meet_top_r B z). }
      refine (transport (fun w => lattice_le w (ba_not B x ⊔ y)) p _).
      apply join_le_case.
      + exact (transitivity h (join_le_r B (ba_not B x) y)).
      + exact (transitivity (meet_le_r B z (ba_not B x))
                 (join_le_l B (ba_not B x) y)).
  Qed.

  Definition ba_exponential : exponential B :=
    Build_exponential ba_imp ba_is_exponential.

End BooleanExponential.
