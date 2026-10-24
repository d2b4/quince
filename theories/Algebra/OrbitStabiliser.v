(** The orbit-stabiliser theorem. For an action of a group on a set,
    [y] lies in the orbit of [x] when merely [g · x = y] for some [g];
    this is an equivalence relation. The stabiliser of [x], the [g]
    with [g · x = x], is a subgroup. The map sending the coset [g S] of
    the stabiliser [S] to [g · x] is well defined, since
    [g⁻¹ h ∈ S] gives [g · x = h · x], and is an equivalence onto the
    orbit: surjective by definition of the orbit, and injective because
    [g · x = h · x] puts [g⁻¹ h] in [S]. For a finite group with a
    finite stabiliser, Lagrange's theorem then gives
    [|G| = |orbit x| · |stab x|].

    Original. The statement shapes are Mathlib's
    [MulAction.orbitEquivQuotientStabilizer] and
    [MulAction.card_orbit_mul_card_stabilizer_eq_card_group]; nothing is
    copied.

    Contents:
    1. Orbits
    2. Stabilisers
    3. The orbit-stabiliser equivalence
    4. Counting

    Layer: Algebra.
    Dependencies: Subgroup, NormalSubgroup, LeftCoset, Lagrange,
    GroupAction; Hierarchy Operations, Notations, Monoid,
    AlgebraStructures; Combinatorics FiniteTypes; HoTT Basics, Types,
    Truncations, Universes, Colimits.Quotient, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet
  Colimits.Quotient Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Combinatorics Require Import FiniteTypes.
From Quince.Algebra Require Import Subgroup NormalSubgroup LeftCoset Lagrange GroupAction.

Local Open Scope nat_scope.

Section OrbitStabiliser.

  Context {A X : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (act : A -> X -> X) `{!IsAction op e act}.

  (** * 1. Orbits *)

  Definition orbit (x y : X) : Type := merely {g : A & act g x = y}.

  Global Instance reflexive_orbit : Reflexive orbit := fun x => tr (e; action_unit act x).

  Global Instance symmetric_orbit : Symmetric orbit.
  Proof.
    intros x y r. strip_truncations. destruct r as [g p].
    exact (tr (inv g; ap (act (inv g)) p^ @ action_inv_l act g x)).
  Qed.

  Global Instance transitive_orbit : Transitive orbit.
  Proof.
    intros x y z r r'. strip_truncations. destruct r as [g p], r' as [h q].
    exact (tr (op h g; action_op act h g x @ ap (act h) p @ q)).
  Qed.

  Example orbit_act (g : A) (x : X) : orbit x (act g x) := tr (g; idpath).

  (** * 2. Stabilisers *)

  Definition stabiliser (x : X) (g : A) : Type := act g x = x.

  Global Instance issubgroup_stabiliser (x : X) : IsSubgroup op e inv (stabiliser x).
  Proof.
    srefine (Build_IsSubgroup A op e inv (stabiliser x) _ (action_unit act x) _ _).
    - intros g h pg ph. exact (action_op act g h x @ ap (act g) ph @ pg).
    - intros g pg. exact (ap (act (inv g)) pg^ @ action_inv_l act g x).
  Qed.

  Example stabiliser_unit (x : X) : stabiliser x e := action_unit act x.

  (** * 3. The orbit-stabiliser equivalence *)

  Context (x : X).

  Local Notation S := (stabiliser x).
  Local Notation C := (left_cosets (op := op) (inv := inv) S).
  Local Notation cls := (lcoset (op := op) (inv := inv) S).

  Definition orbit_carrier : Type := {y : X & orbit x y}.

  Definition orbit_map : C -> orbit_carrier.
  Proof.
    srapply Quotient_rec.
    - intro g. exact (act g x; orbit_act g x).
    - intros g h r. apply path_sigma_hprop. cbn. change (act (op (inv g) h) x = x) in r.
      refine (ap (act g) r^ @ (action_op act _ _ x)^ @ _). apply (ap (fun w => act w x)).
      group_paths op e inv.
  Defined. (* data: its value is computed with *)

  Example orbit_map_class (g : A) : (orbit_map (cls g)).1 = act g x := idpath.

  Theorem orbit_stabiliser `{Funext} : IsEquiv orbit_map.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intros [y r]. strip_truncations. destruct r as [g p].
      exact (tr (cls g; path_sigma_hprop (orbit_map (cls g)) (_; _) p)).
    - apply isembedding_isinj_hset. hnf. srapply Quotient_ind2_hprop.
      intros g h p. apply lcoset_path. change (act (op (inv g) h) x = x).
      exact (action_op act _ _ x @ ap (act (inv g)) (ap pr1 p)^ @ action_inv_l act g x).
  Qed.

  Definition orbit_stabiliser_equiv `{Funext} : C <~> orbit_carrier
    := Build_Equiv _ _ orbit_map orbit_stabiliser.

  (** * 4. Counting *)

  Context `{Univalence} `{!Finite A} `{!Finite (subgroup_carrier S)}.

  Global Instance finite_orbit : Finite orbit_carrier
    := finite_equiv' _ orbit_stabiliser_equiv _.

  Theorem orbit_stabiliser_card : fcard A = fcard orbit_carrier * fcard (subgroup_carrier S).
  Proof.
    refine (lagrange S @ _). apply (ap (fun n => n * _)).
    exact (fcard_equiv' orbit_stabiliser_equiv).
  Qed.

End OrbitStabiliser.
