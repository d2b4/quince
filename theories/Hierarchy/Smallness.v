(** Small and locally small types. A type [X] in [Type@{j}] is small
    when it is equivalent to a type in [Type@{i}] (the kernel's
    [IsSmall], with [smalltype X] and [equiv_smalltype X]); under
    univalence that is a proposition. Small types are closed under
    equivalence and dependent sums, a map with small codomain and fibres
    has a small domain, and a type small when inhabited is small (under
    propositional resizing). [X] is [0]-locally small when small, and
    [(n+1)]-locally small when its identity types are [n]-locally small;
    under propositional resizing every [(n+1)]-truncated type is
    [(n+2)]-locally small (the index [trunc_index_to_nat n] is [n+2]). J. D. Christensen, "Non-accessible
    localizations", arXiv:2109.06670v3, Section 2: Lemma 2.3 (p. 4) is
    [islocallysmall_trunc], Remark 2.9 (p. 5) is
    [issmall_inhabited_issmall].

    Re-proved from Coq-HoTT (commit fd312335), module
    Universes.Smallness; the Coq-HoTT contributors. The module is
    outside the closed core of Coq-HoTT (docs/standards/kernel.md).

    Universe variables: [i] is for the small types, [j] for the large
    ones, [k] is max(i+1, j) and [u] an ambient universe for
    univalence; most results require [i < k < u] and [j <= k].

    Contents:
    1. Small types
    2. Locally small types
    3. Examples

    Layer: Hierarchy.

    Provenance: Coq-HoTT; module HoTT.Universes.Smallness; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 172 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.Overture Basics.Equivalences Basics.Trunc
  Basics.Tactics Basics.Nat Types.Unit Types.Sigma Types.Universe
  Types.Equiv HFiber.

Set Universe Minimization ToSet.

(** * 1. Small types *)

Instance ishprop_issmall@{i j k | i < k, j <= k}
  `{Univalence} (X : Type@{j})
  : IsHProp (IsSmall@{i j} X).
Proof.
  apply hprop_inhabited_contr.
  intros [Z e].
  (* [IsSmall X] is equivalent to [IsSmall Z], which is contractible since it is a based path space. *)
  rapply (istrunc_equiv_istrunc { Y : Type@{i} & Y <~> Z } _).
  equiv_via (sig@{k k} (fun Y : Type@{i} => Y <~> X)).
  2: issig.
  apply equiv_functor_sigma_id.
  intro Y.
  exact (equiv_functor_postcompose_equiv Y e).
Qed.

(** A type in [Type@{i}] is clearly small. *)
Instance issmall_in@{i j | i <= j} (X : Type@{i}) : IsSmall@{i j} X | 10
  := Build_IsSmall X X equiv_idmap.

(** The small types are closed under equivalence. *)
Definition issmall_equiv_issmall@{i1 j1 i2 j2 | i1 <= i2} {A : Type@{j1}} {B : Type@{j2}}
  (e : A <~> B) (sA : IsSmall@{i1 j1} A)
  : IsSmall@{i2 j2} B.
Proof.
  exists (smalltype A).
  exact (e oE (equiv_smalltype A)).
Defined. (* data: a small copy and its equivalence *)

(** The small types are closed under dependent sums. *)
Definition sigma_closed_issmall@{i j | } {A : Type@{j}}
  (B : A -> Type@{j}) (sA : IsSmall@{i j} A)
  (sB : forall a, IsSmall@{i j} (B a))
  : IsSmall@{i j} { a : A & B a }.
Proof.
  exists { a : (smalltype A) & (smalltype (B (equiv_smalltype A a))) }.
  snapply equiv_functor_sigma'; intros; apply equiv_smalltype.
Defined. (* data: a small copy and its equivalence *)

(** If a map has small codomain and fibers, then the domain is small. *)
Definition issmall_issmall_codomain_fibers@{i j | } {X Y : Type@{j}}
  (f : X -> Y)
  (sY : IsSmall@{i j} Y)
  (sF : forall y : Y, IsSmall@{i j} (hfiber f y))
  : IsSmall@{i j} X.
Proof.
  napply issmall_equiv_issmall.
  - exact (equiv_fibration_replacement f)^-1%equiv.
  - apply sigma_closed_issmall; assumption.
Defined. (* data: a small copy and its equivalence *)

(** Every contractible type is small. *)
Definition issmall_contr@{i j| } (X : Type@{j}) (T : Contr X)
  : IsSmall@{i j} X
  := issmall_equiv_issmall (equiv_contr_unit)^-1 _.

(** If we can show that [X] is small when it is inhabited, then it is in fact small. This is Remark 2.9 in the paper. It lets us simplify the statement of Proposition 2.8. Note that this implies propositional resizing, so the [PropResizing] assumption is necessary. *)
Definition issmall_inhabited_issmall@{i j k | i < k, j <= k} `{PropResizing} `{Univalence}
  (X : Type@{j})
  (isX : X -> IsSmall@{i j} X)
  : IsSmall@{i j} X.
Proof.
  (* Since [IsSmall] is cumulative in the universe [j], it suffices to prove [IsSmall@{i k} X] for [k] the universe that [IsSmall@{i j}] lives in.  We think of [k] as max(i+1,j). *)
  rapply (issmall_issmall_codomain_fibers@{i k} isX).
  intro sX.
  rapply sigma_closed_issmall.
Defined. (* data: a small copy and its equivalence *)

(** If a type [X] is truncated, then so is [smalltype X]. *)
Instance istrunc_smalltype@{i j | } (X : Type@{j}) (n : trunc_index)
  `{IsSmall@{i j} X, IsTrunc n X}
  : IsTrunc n (smalltype X)
  := istrunc_equiv_istrunc X (equiv_smalltype@{i j} X)^-1%equiv.

(** * 2. Locally small types *)

(** We say that a type [X] is 0-locally small if it is small, and (n+1)-locally small if its identity types are n-locally small. *)
(* TODO: Can we make this an inductive type and avoid the extra universe variable [k]? *)
Fixpoint IsLocallySmall@{i j k | i < k, j <= k} (n : nat) (X : Type@{j}) : Type@{k}
  := match n with
    | 0%nat => IsSmall@{i j} X
    | S m => forall x y : X, IsLocallySmall m (x = y)
    end.
Existing Class IsLocallySmall.
Hint Unfold IsLocallySmall : typeclass_instances.

Instance ishprop_islocallysmall@{i j k | i < k, j <= k} `{Univalence}
  (n : nat) (X : Type@{j})
  : IsHProp@{k} (IsLocallySmall@{i j k} n X).
Proof.
  (* Here and later we use [simple_induction] to control the universe variable. *)
  revert X; simple_induction n n IHn; exact _.
Qed.

(** A small type is n-locally small for all [n]. *)
Instance islocallysmall_in@{i j k | i <= j, j <= k, i < k}
  (n : nat) (X : Type@{i})
  : IsLocallySmall@{i j k} n X.
Proof.
  revert X.
  induction n; intro X.
  - apply issmall_in.
  - intros x y.
    exact (IHn (x = y)).
Defined. (* data: small copies of iterated identity types *)

(** The n-locally small types are closed under equivalence. *)
Definition islocallysmall_equiv_islocallysmall
  @{i j1 j2 k | i < k, j1 <= k, j2 <= k}
  (n : nat) {A : Type@{j1}} {B : Type@{j2}}
  (e : A <~> B) (lsA : IsLocallySmall@{i j1 k} n A)
  : IsLocallySmall@{i j2 k} n B.
Proof.
  revert A B e lsA.
  simple_induction n n IHn.
  - exact @issmall_equiv_issmall.
  - intros A B e lsA b b'.
    napply IHn.
    * exact (equiv_ap' (e^-1%equiv) b b')^-1%equiv.
    * apply lsA.
Defined. (* data: small copies of iterated identity types *)

(** A small type is n-locally small for all n. *)
Instance islocallysmall_issmall@{i j k | i < k, j <= k} (n : nat)
  (X : Type@{j}) (sX : IsSmall@{i j} X)
  : IsLocallySmall@{i j k} n X
  := islocallysmall_equiv_islocallysmall n (equiv_smalltype X) _.

(** If a type is n-locally small, then it is (n+1)-locally small. *)
Instance islocallysmall_succ@{i j k | i < k, j <= k} (n : nat)
  (X : Type@{j}) (lsX : IsLocallySmall@{i j k} n X)
  : IsLocallySmall@{i j k} n.+1 X.
Proof.
  revert X lsX; simple_induction n n IHn; intros X.
  - apply islocallysmall_issmall.
  - intro lsX.
    intros x y.
    apply IHn, lsX.
Defined. (* data: small copies of iterated identity types *)

(** The n-locally small types are closed under dependent sums. *)
Instance sigma_closed_islocallysmall@{i j k | i < k, j <= k}
  (n : nat) {A : Type@{j}} (B : A -> Type@{j})
  (lsA : IsLocallySmall@{i j k} n A)
  (lsB : forall a, IsLocallySmall@{i j k} n (B a))
  : IsLocallySmall@{i j k} n { a : A & B a }.
Proof.
  revert A B lsA lsB.
  simple_induction n n IHn.
  - exact @sigma_closed_issmall.
  - intros A B lsA lsB x y.
    apply (islocallysmall_equiv_islocallysmall n (equiv_path_sigma _ x y)).
    apply IHn.
    * apply lsA.
    * intro p.
      apply lsB.
Defined. (* data: small copies of iterated identity types *)

(** If a map has n-locally small codomain and fibers, then the domain is n-locally small. *)
Definition islocallysmall_islocallysmall_codomain_fibers@{i j k | i < k, j <= k}
  (n : nat) {X Y : Type@{j}} (f : X -> Y)
  (sY : IsLocallySmall@{i j k} n Y)
  (sF : forall y : Y, IsLocallySmall@{i j k} n (hfiber f y))
  : IsLocallySmall@{i j k} n X.
Proof.
  napply islocallysmall_equiv_islocallysmall.
  - exact (equiv_fibration_replacement f)^-1%equiv.
  - apply sigma_closed_islocallysmall; assumption.
Defined. (* data: small copies of iterated identity types *)

(** Under propositional resizing, every (n+1)-truncated type is (n+2)-locally small. This is Lemma 2.3 in the paper. *)
Instance islocallysmall_trunc@{i j k | i < k, j <= k} `{PropResizing}
  (n : trunc_index) (X : Type@{j}) (T : IsTrunc n.+1 X)
  : IsLocallySmall@{i j k} (trunc_index_to_nat n) X.
Proof.
  revert n X T.
  simple_induction n n IHn; cbn.
  - exact issmall_hprop@{i j}.
  - intros X T x y.
    rapply IHn.
Defined. (* data: small copies of iterated identity types *)

(** * 3. Examples *)

(** [Unit] is small in any universe, and its small copy is itself. *)
Example smalltype_unit : smalltype Unit = Unit := idpath.

(** The small copy of a pair type built by [sigma_closed_issmall]
    is the pair of small copies. *)
Example smalltype_sigma_unit
  : smalltype (IsSmall := sigma_closed_issmall (fun _ : Unit => Unit) _ (fun _ => _))
      { _ : Unit & Unit }
    = { _ : Unit & Unit }
  := idpath.

(** A contractible type is small; its small copy is [Unit]. *)
Example smalltype_contr (X : Type) (T : Contr X)
  : smalltype (IsSmall := issmall_contr X T) X = Unit
  := idpath.

(** Every type is [n]-locally small in its own universe; at [0] that
    is its smallness. *)
Example islocallysmall_zero (X : Type) : IsLocallySmall 0 X
  := issmall_in X.

(** Locally small at [1]: identity types are small. *)
Example islocallysmall_one_unit : IsLocallySmall 1 Unit
  := fun x y => issmall_in (x = y).
