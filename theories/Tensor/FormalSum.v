(** Formal sums for the free module on a type. A formal sum over a ring
    [R] on a type [S] is a list of terms [(r, s)], read as
    [r₁ s₁ + ... + rₙ sₙ]; scaling by [r] multiplies every coefficient
    on the left. One step rewrites a formal sum inside a context
    [u ++ _ ++ v] by one of the identities the free module must satisfy:
    two adjacent terms swap, two adjacent terms on the same generator
    merge into one with the sum of their coefficients, and a term with
    coefficient 0 is dropped. Steps are compatible with concatenation on
    either side. No decidable equality on [S] is needed, so the free
    module on [M × N] of the tensor product is an instance.

    Original; Mathlib [LinearAlgebra.Finsupp] read for the statement
    shapes, where the free module is the finitely supported functions.

    Contents:
    1. Formal sums and scaling
    2. Steps
    3. Examples

    Layer: Tensor.
    Dependencies: Hierarchy Operations, Notations; HoTT Basics, Types,
    Spaces.List.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.List.Core Spaces.List.Theory.
From Quince.Hierarchy Require Import Operations Notations.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

(** * 1. Formal sums and scaling *)

Section FormalSum.

  Context {R S : Type} `{Plus R, Mult R, Zero R}.

  Definition formal_sum : Type := list (R * S).

  (** Every coefficient multiplied on the left by [r]. *)
  Fixpoint fs_scale (r : R) (w : formal_sum) : formal_sum
    := match w with
       | nil => nil
       | (a, s) :: w => (r * a, s) :: fs_scale r w
       end.

  Lemma fs_scale_app (r : R) (u v : formal_sum) : fs_scale r (u ++ v) = fs_scale r u ++ fs_scale r v.
  Proof.
    induction u as [| [a s] u IH]; [reflexivity |]. cbn. exact (ap (cons _) IH).
  Defined.

  (** * 2. Steps *)

  Inductive fs_step : formal_sum -> formal_sum -> Type :=
    | fs_swap (u : formal_sum) (x y : R * S) (v : formal_sum) : fs_step (u ++ x :: y :: v) (u ++ y :: x :: v)
    | fs_merge (u : formal_sum) (a b : R) (s : S) (v : formal_sum)
      : fs_step (u ++ (a, s) :: (b, s) :: v) (u ++ (a + b, s) :: v)
    | fs_drop (u : formal_sum) (s : S) (v : formal_sum) : fs_step (u ++ (0, s) :: v) (u ++ v).

  Definition fs_step_transport {w1 w2 w1' w2' : formal_sum} (p : w1 = w2) (q : w1' = w2')
    : fs_step w1 w1' -> fs_step w2 w2'
    := match p, q with idpath, idpath => idmap end.

  Lemma fs_step_app_l (z : formal_sum) {w w' : formal_sum} : fs_step w w' -> fs_step (z ++ w) (z ++ w').
  Proof.
    intros [u x y v | u a b s v | u s v].
    - exact (fs_step_transport (app_assoc z u _)^ (app_assoc z u _)^ (fs_swap (z ++ u) x y v)).
    - exact (fs_step_transport (app_assoc z u _)^ (app_assoc z u _)^ (fs_merge (z ++ u) a b s v)).
    - exact (fs_step_transport (app_assoc z u _)^ (app_assoc z u v)^ (fs_drop (z ++ u) s v)).
  Defined.

  Lemma fs_step_app_r (z : formal_sum) {w w' : formal_sum} : fs_step w w' -> fs_step (w ++ z) (w' ++ z).
  Proof.
    intros [u x y v | u a b s v | u s v].
    - exact (fs_step_transport (app_assoc u (x :: y :: v) z) (app_assoc u (y :: x :: v) z)
               (fs_swap u x y (v ++ z))).
    - exact (fs_step_transport (app_assoc u ((a, s) :: (b, s) :: v) z) (app_assoc u ((a + b, s) :: v) z)
               (fs_merge u a b s (v ++ z))).
    - exact (fs_step_transport (app_assoc u ((0, s) :: v) z) (app_assoc u v z) (fs_drop u s (v ++ z))).
  Defined.
End FormalSum.

Arguments formal_sum R S : clear implicits.

(** * 3. Examples *)

Section Examples.

  Context {R S : Type} `{Plus R, Mult R, Zero R}.

  Example fs_scale_pair (r a b : R) (s t : S)
    : fs_scale r [(a, s), (b, t)] = [(r * a, s), (r * b, t)]
    := idpath.

  (** [a s + b s] steps to [(a + b) s]. *)
  Example fs_merge_pair (a b : R) (s : S) : fs_step [(a, s), (b, s)] [(a + b, s)]
    := fs_merge nil a b s nil.
End Examples.
