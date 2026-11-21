(** Automorphisms of the universe and excluded middle. Under excluded
    middle, two inequivalent types [A] and [B] with [BAut A <~> BAut B]
    can be swapped by an automorphism of [Type] that fixes every other
    component; so any two inequivalent rigid types can, such as [Empty]
    and [Unit], and so can [X * A] and [X * B] for [(n+1)]-connected
    rigid [A], [B] and an [(n+1)]-type [X]. A. B. Booij,
    M. H. Escardó, P. L. Lumsdaine and M. Shulman, "Parametricity,
    automorphisms of the universe, and excluded middle",
    arXiv:1701.05617v2, Section 3.1: [equiv_swap_types] with
    [equiv_swap_types_swaps] is Theorem 11 and [equiv_swap_rigid] with
    [equiv_swap_rigid_swaps] Theorem 12 (p. 10), the latter under
    [Univalence], which makes this library's [IsRigid] the paper's
    contractible [BAut]. [equiv_swap_prod_rigid] is the automorphism of
    Theorem 13 (p. 11); the theorem's conclusion, that it merely takes
    [X * A] to [X * B], is not stated separately: it is
    [equiv_swap_types_swaps] at [X * A] and [X * B], as the definition
    unfolds. The converse is
    Hierarchy/UniverseAutomorphismsLEM.

    Re-proved from Coq-HoTT (commit fd312335), module
    Universes.Automorphisms, lines 1–131; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md).

    Contents:
    1. Swapping types with equivalent automorphism groups
    2. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Universes.Automorphisms (lines 1–131);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 113 upstream lines;
    mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  ExcludedMiddle.
From Quince.Hierarchy Require Import BAut Rigid.

Local Open Scope trunc_scope.
Local Open Scope path_scope.

(** * 1. Swapping types with equivalent automorphism groups *)

(** If two inequivalent types have equivalent automorphism oo-groups, then assuming LEM we can swap them and leave the rest of the universe untouched. *)
Section SwapTypes.
  (** Amusingly, this does not actually require univalence!  But of course, to verify [BAut A <~> BAut B] in any particular example does require univalence. *)
  Context `{Funext} `{ExcludedMiddle}.
  Context (A B : Type) (ne : ~(A <~> B)) (e : BAut A <~> BAut B).

  Definition equiv_swap_types : Type <~> Type.
  Proof.
    refine (((equiv_decidable_sum (fun X:Type => merely (X=A)))^-1)
              oE _ oE
              (equiv_decidable_sum (fun X:Type => merely (X=A)))).
    refine ((equiv_functor_sum_l
               (equiv_decidable_sum (fun X => merely (X.1=B)))^-1)
              oE _ oE
              (equiv_functor_sum_l
                 (equiv_decidable_sum (fun X => merely (X.1=B))))).
    refine ((equiv_sum_assoc _ _ _)
              oE _ oE
              (equiv_sum_assoc _ _ _)^-1).
    apply equiv_functor_sum_r.
    assert (q : BAut B <~> {x : {x : Type & ~ merely (x = A)} &
                                merely (x.1 = B)}).
    { refine (equiv_sigma_assoc _ _ oE _).
      apply equiv_functor_sigma_id; intros X.
      apply equiv_iff_hprop.
      - intros p.
        refine (fun q => _ ; p).
        strip_truncations.
        destruct q.
        exact (ne (equiv_path X B p)).
      - exact pr2. }
    refine (_ oE equiv_sum_symm _ _).
    apply equiv_functor_sum'.
    - exact (e^-1 oE q^-1).
    - exact (q oE e).
  Defined. (* data: an automorphism of the universe *)

  Definition equiv_swap_types_swaps : merely (equiv_swap_types A = B).
  Proof.
    assert (ea := (e (point _)).2). cbn in ea.
    strip_truncations; apply tr.
    unfold equiv_swap_types.
    apply moveR_equiv_V.
    rewrite (equiv_decidable_sum_l
               (fun X => merely (X=A)) A (tr 1)).
    assert (ne' : ~ merely (B=A))
      by (intros p; strip_truncations; exact (ne (equiv_path A B p^))).
    rewrite (equiv_decidable_sum_r
               (fun X => merely (X=A)) B ne').
    cbn.
    apply ap, path_sigma_hprop; cbn.
    exact ea.
  Qed.

  Definition equiv_swap_types_not_id
    : equiv_swap_types <> equiv_idmap.
  Proof.
    intros p.
    assert (q := equiv_swap_types_swaps).
    strip_truncations.
    apply ne.
    apply equiv_path.
    rewrite p in q; exact q.
  Qed.

End SwapTypes.

(** In particular, we can swap any two distinct rigid types. *)

Definition equiv_swap_rigid `{Univalence} `{ExcludedMiddle}
           (A B : Type) `{IsRigid A} `{IsRigid B} (ne : ~(A <~> B))
  : Type <~> Type.
Proof.
  refine (equiv_swap_types A B ne _).
  exact equiv_contr_contr.
Defined. (* data: an automorphism of the universe *)

(** Such as [Empty] and [Unit]. *)

Definition equiv_swap_empty_unit `{Univalence} `{ExcludedMiddle}
  : Type <~> Type
  := equiv_swap_rigid Empty Unit (fun e => e^-1 tt).

(** In this case we get an untruncated witness of the swapping. *)

Definition equiv_swap_rigid_swaps `{Univalence} `{ExcludedMiddle}
           (A B : Type) `{IsRigid A} `{IsRigid B} (ne : ~(A <~> B))
  : equiv_swap_rigid A B ne A = B.
Proof.
  unfold equiv_swap_rigid, equiv_swap_types.
  apply moveR_equiv_V.
  rewrite (equiv_decidable_sum_l
             (fun X => merely (X=A)) A (tr 1)).
  assert (ne' : ~ merely (B=A))
    by (intros p; strip_truncations; exact (ne (equiv_path A B p^))).
  rewrite (equiv_decidable_sum_r
             (fun X => merely (X=A)) B ne').
  cbn.
  apply ap, path_sigma_hprop; cbn.
  exact ((path_contr (center (BAut B)) (point (BAut B)))..1).
Qed.

(** We can also swap the products of two rigid types with another type [X], under a connectedness/truncatedness assumption. *)

Definition equiv_swap_prod_rigid  `{Univalence} `{ExcludedMiddle}
           (X A B : Type) (n : trunc_index) (ne : ~(X*A <~> X*B))
           `{IsRigid A} `{IsConnected n.+1 A}
           `{IsRigid B} `{IsConnected n.+1 B}
           `{IsTrunc n.+1 X}
  : Type <~> Type.
Proof.
  refine (equiv_swap_types (X*A) (X*B) ne _).
  transitivity (BAut X).
  - symmetry; exact (baut_prod_rigid_equiv X A n).
  - exact (baut_prod_rigid_equiv X B n).
Defined. (* data: an automorphism of the universe *)

(** * 2. Examples *)

(** Under excluded middle, the swap of [Empty] and [Unit] takes [Empty]
    to [Unit]. *)
Example equiv_swap_empty_unit_empty `{Univalence} `{ExcludedMiddle}
  : equiv_swap_empty_unit Empty = Unit
  := equiv_swap_rigid_swaps Empty Unit (fun e => e^-1 tt).
