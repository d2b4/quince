(** Nilpotent groups. A group is nilpotent when its lower central
    series reaches the trivial subgroup, merely at some [n]. Abelian
    groups are nilpotent, at [1], and a group whose series is trivial
    at [1] is abelian. A nilpotent group is solvable, the derived
    series lying inside the lower central series. A group with an
    injective homomorphism into a nilpotent group, in particular a
    subgroup of one, is nilpotent; the image of a nilpotent group under
    a surjective homomorphism, in particular a quotient of one, is
    nilpotent. A group with a homomorphism to a nilpotent group whose
    kernel is central is nilpotent: if [G''] is trivial at [n], [γₙ]
    lies in the kernel, so in the centre, and [γₙ₊₁ = [γₙ, G]] is
    trivial. So, under Univalence, a group with a central normal
    subgroup [N] and nilpotent quotient by [N], such as the quotient by
    the centre, is nilpotent.

    Original. The definition and the closure properties are Mathlib's
    [Group.IsNilpotent] (by [nilpotent_iff_lowerCentralSeries]),
    [CommGroup.isNilpotent], [Subgroup.lowerCentralSeries_one_eq_bot_iff],
    [IsNilpotent.to_isSolvable], [Subgroup.isNilpotent],
    [nilpotent_of_surjective], [nilpotent_quotient_of_nilpotent],
    [isNilpotent_of_ker_le_center] and [of_quotient_center_nilpotent]
    (GroupTheory.Nilpotent), with the proof plan of
    [isNilpotent_of_ker_le_center]; nothing is copied. Mathlib defines
    nilpotence by the upper central series and proves it equivalent;
    here the lower central series is the definition, and the central
    quotient is by any central normal subgroup.

    Contents:
    1. Nilpotent groups
    2. Subgroups, images and quotients
    3. Central kernels and central quotients

    Layer: Algebra.
    Dependencies: Commutator, GroupHom, Subgroup, NormalSubgroup,
    QuotientGroup, CommutatorSubgroup, DerivedSeries, Solvable,
    LowerCentralSeries; Hierarchy Operations, Notations, Monoid,
    AlgebraStructures; HoTT Basics, Types, Truncations, Universes,
    Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import Commutator GroupHom Subgroup NormalSubgroup QuotientGroup
  CommutatorSubgroup DerivedSeries Solvable LowerCentralSeries.

Local Open Scope type_scope.

(** * 1. Nilpotent groups *)

(** Some term of the lower central series is trivial. *)
Definition IsNilpotent {A : Type} (op : A -> A -> A) (e : A) (inv : A -> A) : Type
  := merely {n : nat & forall x, lower_central_series op e inv n x -> x = e}.

Global Instance ishprop_isnilpotent {A : Type} (op : A -> A -> A) (e : A) (inv : A -> A)
  : IsHProp (IsNilpotent op e inv)
  := _.

Lemma isnilpotent_abgroup {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsAbGroup op e inv}
  : IsNilpotent op e inv.
Proof.
  apply tr. exists 1%nat. intros x h.
  exact (commutator_subgroup_abgroup (op := op) (e := e) (inv := inv) (fun _ => Unit)
           (fun _ => Unit) x h).
Qed.

Example isnilpotent_xorb : IsNilpotent xorb false idmap
  := isnilpotent_abgroup (IsAbGroup0 := isabgroup_xorb).

Section Nilpotent.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  (** Trivial at [1], the group is abelian. *)
  Lemma commutative_of_lower_central_one
    (h : forall x, lower_central_series op e inv 1 x -> x = e) (x y : A)
    : op x y = op y x.
  Proof.
    rewrite (op_commutator_swap (op := op) (e := e) (inv := inv) x y).
    rewrite (h _ (commutator_subgroup_in tt tt)). group_paths op e inv.
  Qed.

  Theorem issolvable_isnilpotent (s : IsNilpotent op e inv) : IsSolvable op e inv.
  Proof.
    strip_truncations. destruct s as [n hn]. refine (tr (n; _)). intros x h.
    exact (hn x (derived_series_lower_central n x h)).
  Qed.
End Nilpotent.

(** * 2. Subgroups, images and quotients *)

Section Closure.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}.

  Theorem isnilpotent_of_injective (f : A -> B) `{!IsGroupHom op opB f} (i : IsInjective f)
    (s : IsNilpotent opB eB invB)
    : IsNilpotent op e inv.
  Proof.
    strip_truncations. destruct s as [n hn]. refine (tr (n; _)). intros x h.
    apply i. exact (hn _ (lower_central_series_image f n x h) @ (grouphom_unit f)^).
  Qed.

  Theorem isnilpotent_of_surjective (f : A -> B) `{!IsGroupHom op opB f} `{!IsSurjection f}
    (s : IsNilpotent op e inv)
    : IsNilpotent opB eB invB.
  Proof.
    strip_truncations. destruct s as [n hn]. refine (tr (n; _)). intros y h.
    pose proof (lower_central_series_surjection f n y h) as i. strip_truncations.
    destruct i as [x [hx []]]. exact (ap f (hn x hx) @ grouphom_unit f).
  Qed.
End Closure.

Corollary isnilpotent_subgroup {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (P : A -> Type) `{!IsSubgroup op e inv P} (s : IsNilpotent op e inv)
  : IsNilpotent (subgroup_mul P) (subgroup_one P) (subgroup_neg P).
Proof.
  refine (isnilpotent_of_injective (pr1 : subgroup_carrier P -> A) _ s).
  intros u v p. exact (path_sigma_hprop u v p).
Qed.

Corollary isnilpotent_quotient {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (N : A -> Type) `{!IsNormalSubgroup op e inv N} (s : IsNilpotent op e inv)
  : IsNilpotent (qmul (op := op) (inv := inv) N) (qone (op := op) (e := e) (inv := inv) N)
      (qinv (op := op) (inv := inv) N).
Proof. exact (isnilpotent_of_surjective (qclass N) s). Qed.

(** * 3. Central kernels and central quotients *)

Section Central.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}.

  Theorem isnilpotent_of_central_kernel
    {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}
    (g : A -> B) `{!IsGroupHom op opB g}
    (hc : forall x, g x = eB -> forall h, op h x = op x h) (s : IsNilpotent opB eB invB)
    : IsNilpotent op e inv.
  Proof.
    pose proof (@issubgroup_trivial A op e inv _).
    strip_truncations. destruct s as [n hn]. refine (tr (S n; _)).
    apply (commutator_subgroup_rec (fun z => z = e)). intros y z hy _.
    apply commutator_commutes.
    exact (hc y (hn _ (lower_central_series_image g n y hy)) z)^.
  Qed.

  (** A central normal subgroup with a nilpotent quotient. *)
  Theorem isnilpotent_central_extension `{Univalence}
    (N : A -> Type) `{!IsNormalSubgroup op e inv N} (hN : forall x, N x -> forall h, op h x = op x h)
    (sQ : IsNilpotent (qmul (op := op) (inv := inv) N) (qone (op := op) (e := e) (inv := inv) N)
            (qinv (op := op) (inv := inv) N))
    : IsNilpotent op e inv.
  Proof.
    refine (isnilpotent_of_central_kernel (qclass N) _ sQ).
    intros x p. exact (hN x (fst (kernel_qclass N x) p)).
  Qed.
End Central.
