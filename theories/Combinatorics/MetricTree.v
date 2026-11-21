(** Metric trees: a type with a distance into the naturals that is
    zero exactly on the diagonal, symmetric and subadditive, and a step
    operation giving, for distinct x and z, a neighbour of z one step
    nearer to x. A metric tree has decidable paths, so it is a set, and
    it has an induction principle from any base point along steps.

    Translated from UniMath.Combinatorics.MetricTree (Daniel R. Grayson)
    into the Coq-HoTT foundation. Differences: upstream's [Tree] is a
    nested sigma type with the step as an existence field; here the
    distance and the step are explicit arguments of the property class
    [IsMetricTree], the step's two laws are its fields, and the record
    [MetricTree] bundles them; the naturals as a metric tree, upstream's
    [nat_tree], are Numbers/NatTree.v, since this layer may not import
    Numbers/Nat's distance.

    Contents:
    1. The class [IsMetricTree] and the record [MetricTree]
    2. Decidable paths and set-ness; the class is a proposition
    3. Tree induction
    4. Examples

    Layer: Combinatorics.

    Provenance: UniMath; module UniMath.Combinatorics.MetricTree (Tree,
    tree_deceq, tree_isaset, tree_induction); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 102 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
Local Open Scope nat_scope.

(** * 1. Metric trees *)

Class IsMetricTree {T : Type} (d : T -> T -> nat) (step : forall x z : T, x <> z -> T) := {
  mt_refl : forall x : T, d x x = 0 ;
  mt_anti : forall x y : T, d x y = 0 -> x = y ;
  mt_symm : forall x y : T, d x y = d y x ;
  mt_trans : forall x y z : T, d x z <= d x y + d y z ;
  mt_step_dist : forall (x z : T) (ne : x <> z), S (d x (step x z ne)) = d x z ;
  mt_step_adjacent : forall (x z : T) (ne : x <> z), d (step x z ne) z = 1 }.

Record MetricTree := Build_MetricTree {
  mt_carrier :> Type ;
  mt_dist : mt_carrier -> mt_carrier -> nat ;
  mt_step : forall x z : mt_carrier, x <> z -> mt_carrier ;
  mt_is_tree :: IsMetricTree mt_dist mt_step }.

(** * 2. Decidable paths *)

Section Basics.

  Context {T : Type} {d : T -> T -> nat} {step : forall x z : T, x <> z -> T}
    `{!IsMetricTree d step}.

  Definition mt_path_refl (x y : T) (e : x = y) : d x y = 0
    := match e with idpath => mt_refl x end.

  Definition tree_decidable_paths : DecidablePaths T
    := fun x y => match dec (d x y = 0) with
                  | inl e => inl (mt_anti x y e)
                  | inr n => inr (fun e => n (mt_path_refl x y e))
                  end.

  Definition tree_ishset : IsHSet T := @hset_decpaths T tree_decidable_paths.

  (** * 3. Tree induction *)

  (** A property of the base point that passes from each step to the
      point it was taken towards holds everywhere: induction on the
      distance from the base point. *)
  Definition tree_induction (x : T) (P : T -> Type) (p0 : P x)
    (pn : forall (z : T) (ne : x <> z), P (step x z ne) -> P z)
    : forall z : T, P z.
  Proof.
    assert (k : forall (n : nat) (z : T), d x z = n -> P z).
    { intro n. induction n as [| n IH]; intros z e.
      - exact (transport P (mt_anti x z e) p0).
      - assert (ne : x <> z).
        { intro s. exact (neq_nat_zero_succ n ((mt_path_refl x z s)^ @ e)). }
        apply (pn z ne), IH.
        exact (path_nat_succ _ _ (mt_step_dist x z ne @ e)). }
    exact (fun z => k (d x z) z idpath).
  Defined. (* data: its value is computed with *)

End Basics.

Global Instance ishprop_ismetrictree `{Funext} {T : Type} (d : T -> T -> nat)
  (step : forall x z : T, x <> z -> T)
  : IsHProp (IsMetricTree d step).
Proof.
  apply hprop_allpath. intros a b.
  pose proof (@tree_ishset T d step a).
  destruct a as [a1 a2 a3 a4 a5 a6], b as [b1 b2 b3 b4 b5 b6].
  destruct (path_ishprop a1 b1), (path_ishprop a2 b2), (path_ishprop a3 b3),
    (path_ishprop a4 b4), (path_ishprop a5 b5), (path_ishprop a6 b6).
  reflexivity.
Qed.

(** * 4. Examples *)

(** The one-point tree: the distance is zero and no step is ever taken. *)
Definition unit_dist (x y : Unit) : nat := 0.

Definition unit_step (x z : Unit) (ne : x <> z) : Unit
  := Empty_rec (ne (match x, z with tt, tt => idpath end)).

Global Instance ismetrictree_unit : IsMetricTree unit_dist unit_step.
Proof.
  constructor.
  - reflexivity.
  - intros [] [] _. reflexivity.
  - reflexivity.
  - intros. exact (leq_refl 0).
  - intros [] [] ne. elim (ne idpath).
  - intros [] [] ne. elim (ne idpath).
Defined. (* data: an instance whose fields are computed with *)

Definition unit_tree : MetricTree := Build_MetricTree Unit unit_dist unit_step _.

Example tree_induction_unit (P : Unit -> Type) (p0 : P tt)
  (pn : forall z (ne : tt <> z), P (unit_step tt z ne) -> P z)
  : tree_induction (d := unit_dist) tt P p0 pn tt = p0 := idpath.
