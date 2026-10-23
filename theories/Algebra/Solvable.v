(** Solvable groups. A group is solvable when its derived series
    reaches the trivial subgroup, merely at some [n]. Abelian groups are
    solvable, at [1]. A group with a homomorphism [g] to a solvable
    group whose kernel lies in the image of a homomorphism [f] from a
    solvable group is solvable: if [G''⁽ⁿ⁾] and [G'⁽ᵐ⁾] are trivial,
    [G⁽ᵐ⁺ⁿ⁾] lies in the image of [G'⁽ᵐ⁾], by induction on [m] from
    [G⁽ⁿ⁾ ⊆ ker g ⊆ im f]. So a group with an injective homomorphism
    into a solvable group, in particular a subgroup of one, is
    solvable; the image of a solvable group under a surjective
    homomorphism, in particular a quotient of one, is solvable; and a
    group with a solvable normal subgroup [N] and solvable quotient by
    [N] is solvable, under Univalence, by which the kernel of the
    quotient map is [N].

    Original. The definition and the closure properties are Mathlib's
    [Group.IsSolvable], [isSolvable_of_comm], [isSolvable_of_ker_le_range],
    [isSolvable_of_isSolvable_injective], [isSolvable_of_surjective] and
    [isSolvable_of_subgroup_quotient] (GroupTheory.Solvable), with the
    proof plan of [isSolvable_of_ker_le_range]; nothing is copied.

    Contents:
    1. Solvable groups
    2. Kernels inside images
    3. Subgroups, images, quotients and extensions

    Layer: Algebra.
    Dependencies: Commutator, GroupHom, Subgroup, KernelImage,
    NormalSubgroup, QuotientGroup, CommutatorSubgroup, DerivedSeries;
    Hierarchy Operations, Notations, Monoid, AlgebraStructures; HoTT
    Basics, Types, Truncations, Universes, Colimits.Quotient,
    Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.HSet Colimits.Quotient
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid AlgebraStructures.
From Quince.Algebra Require Import Commutator GroupHom Subgroup KernelImage NormalSubgroup
  QuotientGroup CommutatorSubgroup DerivedSeries.

Local Open Scope type_scope.

(** * 1. Solvable groups *)

(** Some term of the derived series is trivial. *)
Definition IsSolvable {A : Type} (op : A -> A -> A) (e : A) (inv : A -> A) : Type
  := merely {n : nat & forall x, derived_series op e inv n x -> x = e}.

Global Instance ishprop_issolvable {A : Type} (op : A -> A -> A) (e : A) (inv : A -> A)
  : IsHProp (IsSolvable op e inv)
  := _.

Lemma issolvable_abgroup {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsAbGroup op e inv}
  : IsSolvable op e inv.
Proof.
  apply tr. exists 1%nat. intros x h.
  exact (commutator_subgroup_abgroup (op := op) (e := e) (inv := inv) (fun _ => Unit) (fun _ => Unit) x h).
Qed.

Example issolvable_xorb : IsSolvable xorb false idmap := issolvable_abgroup (IsAbGroup0 := isabgroup_xorb).

(** * 2. Kernels inside images *)

Section KernelImage.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    {A' : Type} {op' : A' -> A' -> A'} {e' : A'} {inv' : A' -> A'} `{!IsGroup op' e' inv'}
    {A'' : Type} {op'' : A'' -> A'' -> A''} {e'' : A''} {inv'' : A'' -> A''}
    `{!IsGroup op'' e'' inv''}
    (f : A' -> A) `{!IsGroupHom op' op f} (g : A -> A'') `{!IsGroupHom op op'' g}
    (hfg : forall x, g x = e'' -> image f x).

  Lemma derived_series_in_image (n : nat) (hn : forall z, derived_series op'' e'' inv'' n z -> z = e'')
    (m : nat) (x : A)
    : derived_series op e inv (m + n)%nat x -> subgroup_image f (derived_series op' e' inv' m) x.
  Proof.
    revert x. induction m as [|m IH]; intros x h.
    - pose proof (hfg x (hn (g x) (derived_series_image g n x h))) as i. strip_truncations.
      exact (tr (i.1; (tt, i.2))).
    - exact (commutator_subgroup_in_image f _ _ _ _ IH IH x h).
  Qed.

  Theorem issolvable_of_kernel_image (s' : IsSolvable op' e' inv') (s'' : IsSolvable op'' e'' inv'')
    : IsSolvable op e inv.
  Proof.
    strip_truncations. destruct s' as [m hm], s'' as [n hn].
    refine (tr ((m + n)%nat; _)). intros x h.
    pose proof (derived_series_in_image n hn m x h) as i. strip_truncations.
    destruct i as [z [hz []]]. exact (ap f (hm z hz) @ grouphom_unit f).
  Qed.
End KernelImage.

(** * 3. Subgroups, images, quotients and extensions *)

Section Closure.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    {B : Type} {opB : B -> B -> B} {eB : B} {invB : B -> B} `{!IsGroup opB eB invB}.

  Theorem issolvable_of_injective (f : A -> B) `{!IsGroupHom op opB f} (i : IsInjective f)
    (s : IsSolvable opB eB invB)
    : IsSolvable op e inv.
  Proof.
    strip_truncations. destruct s as [n hn]. refine (tr (n; _)). intros x h.
    apply i. exact (hn _ (derived_series_image f n x h) @ (grouphom_unit f)^).
  Qed.

  Theorem issolvable_of_surjective (f : A -> B) `{!IsGroupHom op opB f} `{!IsSurjection f}
    (s : IsSolvable op e inv)
    : IsSolvable opB eB invB.
  Proof.
    strip_truncations. destruct s as [n hn]. refine (tr (n; _)). intros y h.
    pose proof (derived_series_surjection f n y h) as i. strip_truncations.
    destruct i as [x [hx []]]. exact (ap f (hn x hx) @ grouphom_unit f).
  Qed.
End Closure.

Corollary issolvable_subgroup {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
  `{!IsGroup op e inv} (P : A -> Type) `{!IsSubgroup op e inv P} (s : IsSolvable op e inv)
  : IsSolvable (subgroup_mul P) (subgroup_one P) (subgroup_neg P).
Proof.
  refine (issolvable_of_injective (pr1 : subgroup_carrier P -> A) _ s).
  intros u v p. exact (path_sigma_hprop u v p).
Qed.


Section Quotients.
  Context {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} `{!IsGroup op e inv}
    (N : A -> Type) `{!IsNormalSubgroup op e inv N}.

  Corollary issolvable_quotient (s : IsSolvable op e inv)
    : IsSolvable (qmul (op := op) (inv := inv) N) (qone (op := op) (e := e) (inv := inv) N)
        (qinv (op := op) (inv := inv) N).
  Proof. exact (issolvable_of_surjective (qclass N) s). Qed.

  (** A solvable normal subgroup with a solvable quotient. *)
  Theorem issolvable_extension `{Univalence}
    (sN : IsSolvable (subgroup_mul N) (subgroup_one N) (subgroup_neg N))
    (sQ : IsSolvable (qmul (op := op) (inv := inv) N) (qone (op := op) (e := e) (inv := inv) N)
            (qinv (op := op) (inv := inv) N))
    : IsSolvable op e inv.
  Proof.
    refine (issolvable_of_kernel_image (pr1 : subgroup_carrier N -> A) (qclass N) _ sN sQ).
    intros x p. exact (tr ((x; fst (kernel_qclass N x) p); idpath)).
  Qed.
End Quotients.
