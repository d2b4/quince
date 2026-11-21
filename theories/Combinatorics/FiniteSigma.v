(** Finite types are closed under sigma types, so a family of natural
    numbers over a finite type has a sum [finadd], the cardinality of
    the sigma of the canonical finite sets; the cardinality of a sigma
    is the sum of the fibres' cardinalities, and a constant family sums
    to a product. Fibres and images of maps between finite types are
    finite, and the cardinality of the domain is the sum of those of
    the fibres. Dependent function types give the product [finmult],
    which uses funext.

    Re-proved from Coq-HoTT (commit fd312335), module
    Spaces.Finite.Finite, lines 392–493; the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md); the proofs are upstream's, over the
    kernel's Basics, Types, Truncations, HFiber, Factorization and
    Spaces.Nat.Core and Quince's Hierarchy/Fin and Combinatorics/
    FiniteType, FiniteDecidable, FiniteClosure.

    Contents:
    1. Sigma types and finite sums of natural numbers
    2. Fibres and images
    3. Finite products of natural numbers
    4. Examples

    Layer: Combinatorics.

    Provenance: Coq-HoTT; module HoTT.Spaces.Finite.Finite (lines 392–493:
    finite_sigma to finmult_const); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 86 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core HFiber Factorization
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin.
From Quince.Combinatorics Require Import FiniteType FiniteDecidable
  FiniteClosure.

Local Open Scope path_scope.
Local Open Scope nat_scope.

(** * 1. Sigma types and finite sums of natural numbers *)

Instance finite_sigma {X} (Y : X -> Type)
  `{Finite X} `{forall x, Finite (Y x)}
  : Finite { x:X & Y x }.
Proof.
  assert (e := merely_equiv_fin X).
  strip_truncations.
  refine (finite_equiv' _
    (equiv_functor_sigma (equiv_inverse e)
      (fun x (y:Y (e^-1 x)) => y)) _).
  (** [set (Y' := Y o e^-1)] would not change the goal, [compose]
      being beta-expanded. *)
  set (Y' := fun x => Y (e^-1 x)).
  assert (forall x, Finite (Y' x)) by exact _; clearbody Y'; clear e.
  generalize dependent (fcard X); intros n Y' ?.
  induction n as [|n IH].
  - exact (finite_equiv Empty pr1^-1 _).
  - refine (finite_equiv _ (equiv_sigma_sum (Fin n) Unit Y')^-1 _).
    apply finite_sum.
    + apply IH; exact _.
    + exact (finite_equiv _ (equiv_contr_sigma _)^-1 _).
Defined. (* data: a finite structure, whose cardinality Examples compute *)

(** The sum of a family of natural numbers over a finite type. *)
Definition finadd {X} `{Finite X} (f : X -> nat) : nat
  := fcard { x:X & Fin (f x) }.

(** Every type is modal for the identity modality [purely] that
    [HasChoice] is over, its [In] being [Unit]. *)
Definition fcard_sigma {X} (Y : X -> Type)
  `{Finite X} `{forall x, Finite (Y x)}
  : fcard { x:X & Y x } = finadd (fun x => fcard (Y x)).
Proof.
  set (f := fun x => fcard (Y x)).
  set (g := fun x => merely_equiv_fin (Y x) : merely (Y x <~> Fin (f x))).
  apply finite_choice in g; [| intros; exact tt].
  strip_truncations.
  unfold finadd.
  exact (fcard_equiv' (equiv_functor_sigma_id g)).
Qed.

Definition finadd_const X `{Finite X} n
  : finadd (fun x:X => n) = fcard X * n.
Proof.
  transitivity (fcard (X * Fin n)).
  - exact (fcard_equiv' (equiv_sigma_prod0 X (Fin n))).
  - exact (fcard_prod X (Fin n)).
Qed.

(** * 2. Fibres and images *)

Definition finite_hfiber {X Y} (f : X -> Y) (y : Y)
  `{Finite X} `{Finite Y}
  : Finite (hfiber f y).
Proof.
  exact _.
Defined. (* data: a finite structure, whose cardinality Examples compute *)

Definition fcard_domain {X Y} (f : X -> Y) `{Finite X} `{Finite Y}
  : fcard X = finadd (fun y => fcard (hfiber f y)).
Proof.
  refine (_ @ fcard_sigma (hfiber f)).
  exact (fcard_equiv' (equiv_fibration_replacement f)).
Qed.

Definition finite_image
  {X Y} `{Finite X} `{Finite Y} (f : X -> Y)
  : Finite (himage f).
Proof.
  exact _.
Defined. (* data: a finite structure, whose cardinality Examples compute *)

(** * 3. Finite products of natural numbers *)

(** Defined through function types, so with funext; a direct
    definition would not need it. *)
Definition finmult `{Funext} {X} `{Finite X} (f : X -> nat) : nat
  := fcard (forall x:X, Fin (f x)).

Definition fcard_forall `{Funext} {X} (Y : X -> Type)
  `{Finite X} `{forall x, Finite (Y x)}
  : fcard (forall x:X, Y x) = finmult (fun x => fcard (Y x)).
Proof.
  set (f := fun x => fcard (Y x)).
  set (g := fun x => merely_equiv_fin (Y x) : merely (Y x <~> Fin (f x))).
  apply finite_choice in g; [| intros; exact tt].
  strip_truncations.
  unfold finmult.
  exact (fcard_equiv' (equiv_functor_forall' (equiv_idmap X) g)).
Qed.

Definition finmult_const `{Funext} X `{Finite X} n
  : finmult (fun x:X => n) = nat_pow n (fcard X).
Proof.
  exact (fcard_arrow X (Fin n)).
Qed.

(** * 4. Examples *)

Example fcard_sigma_example
  : fcard { x : Fin 2 & Fin 3 } = 6.
Proof. reflexivity. Qed.

Example finadd_example
  : finadd (fun x : Fin 3 => fin_to_nat x) = 3.
Proof. reflexivity. Qed.

Example finmult_example `{Funext}
  : finmult (fun x : Fin 3 => (fin_to_nat x).+1) = 6.
Proof. reflexivity. Qed.

Example fcard_hfiber_example
  : @fcard _ (finite_hfiber (fun _ : Fin 3 => tt) tt) = 3.
Proof. reflexivity. Qed.
