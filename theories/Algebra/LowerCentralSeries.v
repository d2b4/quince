(** The lower central series. The [n]-th term [γₙ] of a group is the
    whole group at [0] and the commutator subgroup [[γₙ, G]] at
    [n + 1]. Each is a normal subgroup, a proposition at each element,
    and each term lies in the one before. It lies above the derived series, term
    by term. A homomorphism maps the lower central series into the
    lower central series, onto it when surjective.

    Original. The series and its properties are Mathlib's
    [lowerCentralSeries], [lowerCentralSeries_normal],
    the successor step of [lowerCentralSeries_antitone],
    [Subgroup.derived_le_lower_central], [lowerCentralSeries.map]
    (deprecated at this commit for [map_lowerCentralSeries] with
    [lowerCentralSeries_mono]) and [map_lowerCentralSeries]
    (GroupTheory.Nilpotent), the last, an equality for any
    homomorphism, here only its reverse inclusion for a surjection;
    nothing is copied. Mathlib defines the series below a subgroup [S]; here it is
    the series of the whole group, Mathlib's [lowerCentralSeries ⊤].

    Contents:
    1. The lower central series
    2. The lower central series under homomorphisms

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import Commutator GroupHom Subgroup NormalSubgroup CommutatorSubgroup
  DerivedSeries.

Local Open Scope type_scope.

(** * 1. The lower central series *)

Section LowerCentralSeries.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Fixpoint lower_central_series (n : nat) : A -> Type
    := match n with
       | O => fun _ => Unit
       | S n => commutator_subgroup (op := op) (e := e) (inv := inv)
                  (lower_central_series n) (fun _ => Unit)
       end.

  Example lower_central_series_one
    : lower_central_series 1 = derived_subgroup (op := op) (e := e) (inv := inv)
    := idpath.

  Global Instance isnormal_lower_central_series (n : nat)
    : IsNormalSubgroup op e inv (lower_central_series n).
  Proof. induction n as [|n IH]; exact _. Qed.

  Global Instance ishprop_lower_central_series (n : nat) (x : A)
    : IsHProp (lower_central_series n x).
  Proof. destruct n; exact _. Qed.

  (** The series decreases: [[x, y] = x (y x⁻¹ y⁻¹)], a product of [x]
      and a conjugate of [x⁻¹]. *)
  Lemma lower_central_series_succ (n : nat) (x : A)
    : lower_central_series (S n) x -> lower_central_series n x.
  Proof.
    apply (commutator_subgroup_rec (lower_central_series n)). intros y z hy _.
    refine (transport (lower_central_series n) _
              (subgroup_op _ _ _ hy (normal_conj _ z _ (subgroup_inv _ _ hy)))).
    unfold commutator. group_paths op e inv.
  Qed.

  (** The derived series lies inside it. *)
  Theorem derived_series_lower_central (n : nat) (x : A)
    : derived_series op e inv n x -> lower_central_series n x.
  Proof.
    revert x. induction n as [|n IH]; intros x h; [exact tt |].
    exact (commutator_subgroup_mono IH (fun _ _ => tt) x h).
  Qed.
End LowerCentralSeries.

Arguments lower_central_series {A} op e inv n _.

(** * 2. The lower central series under homomorphisms *)

Section Images.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}
    (f : A -> B) `{!IsGroupHom op opB f}.

  Theorem lower_central_series_image (n : nat) (x : A)
    : lower_central_series op e inv n x -> lower_central_series opB eB invB n (f x).
  Proof.
    revert x. induction n as [|n IH]; intros x h; [exact tt |].
    refine (commutator_subgroup_mono _ (fun _ _ => tt) (f x)
              (commutator_subgroup_image f _ _ x h)).
    intros y q; strip_truncations; destruct q as [z [hz []]]; exact (IH z hz).
  Qed.

  (** A surjection's image of the whole group is the whole group. *)
  Lemma subgroup_image_whole `{!IsSurjection f} (y : B) : subgroup_image f (fun _ => Unit) y.
  Proof.
    pose proof (center (merely (hfiber f y))) as c. strip_truncations.
    exact (tr (c.1; (tt, c.2))).
  Qed.

  Theorem lower_central_series_surjection `{!IsSurjection f} (n : nat) (y : B)
    : lower_central_series opB eB invB n y -> subgroup_image f (lower_central_series op e inv n) y.
  Proof.
    revert y. induction n as [|n IH]; intros y h.
    - exact (subgroup_image_whole y).
    - exact (commutator_subgroup_in_image f _ _ _ _ IH (fun z _ => subgroup_image_whole z) y h).
  Qed.
End Images.
