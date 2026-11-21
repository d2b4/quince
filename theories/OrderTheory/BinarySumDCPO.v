(** Binary coproducts of DCPOs: the sum of the carriers with the sum
    order, whose suprema BinarySumDirected.v computes; the inclusions
    and the copairing of two Scott-continuous maps are
    Scott-continuous.

    Translated from UniMath.OrderTheory.DCPOs.Examples.BinarySums
    (Niels van der Weide), sections 2 to 4, into the Coq-HoTT
    foundation.  Split from BinarySumDirected.v for the file-size
    budget; the rewriting along suprema upstream is replaced by the
    cofinality lemma.

    Contents:
    1. The sum DCPO [sum_dcpo] and its suprema
    2. The inclusions are Scott-continuous [inl_scm], [inr_scm]
    3. Copairing [copair_scm]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Examples.BinarySums
    (sections 2-4); commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 755
    upstream lines; reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs ScottContinuous ScottContinuousMaps
  SumPreorder BinarySumDirected.

Local Open Scope dcpo_scope.

Section BinarySum.

  Context `{Funext} (X Y : DCPO).

  Let R : Relation (X + Y) := sum_rel (dcpo_rel X) (dcpo_rel Y).

  (** * 1. The sum DCPO and its suprema *)

  Definition antisymm_sum_dcpo_rel (a b : X + Y) : R a b -> R b a -> a = b :=
    antisymm_sum_rel (dcpo_antisymm X) (dcpo_antisymm Y) a b.

  Lemma is_dcpo_sum : is_dcpo R.
  Proof.
    intros I D HD. exact (sum_lub X Y (Build_DirectedSet I D HD)).
  Defined. (* data: the least upper bounds, which the lub examples reduce *)

  Definition sum_dcpo : DCPO :=
    make_dcpo (X + Y) R _ antisymm_sum_dcpo_rel _ is_dcpo_sum.

  Lemma sum_dcpo_lub_inl (D : DirectedSet (dcpo_rel sum_dcpo)) (HD : all_inl X Y D)
    : dcpo_lub D = inl (dcpo_lub (left_directed_set X Y D HD)).
  Proof.
    exact (eq_lub R antisymm_sum_dcpo_rel _ (dcpo_lub_is_least_ub D) (is_lub_left X Y D HD)).
  Qed.

  Lemma sum_dcpo_lub_inr (D : DirectedSet (dcpo_rel sum_dcpo)) (HD : all_inr X Y D)
    : dcpo_lub D = inr (dcpo_lub (right_directed_set X Y D HD)).
  Proof.
    exact (eq_lub R antisymm_sum_dcpo_rel _ (dcpo_lub_is_least_ub D) (is_lub_right X Y D HD)).
  Qed.

  (** * 2. The inclusions are Scott-continuous *)

  Lemma is_lub_inl_image (D : DirectedSet (dcpo_rel X))
    : is_least_upperbound R (fun i => inl (ds_map D i)) (inl (dcpo_lub D)).
  Proof.
    split.
    - intro i. exact (le_dcpo_lub D i).
    - intros [x | y] Hy.
      + exact (dcpo_lub_le D Hy).
      + refine (Trunc_rec _ (ds_inhabited D)). intro i. exact (Hy i).
  Qed.

  Lemma is_lub_inr_image (D : DirectedSet (dcpo_rel Y))
    : is_least_upperbound R (fun i => inr (ds_map D i)) (inr (dcpo_lub D)).
  Proof.
    split.
    - intro i. exact (le_dcpo_lub D i).
    - intros [x | y] Hy.
      + refine (Trunc_rec _ (ds_inhabited D)). intro i. exact (Hy i).
      + exact (dcpo_lub_le D Hy).
  Qed.

  Definition inl_is_monotone : is_monotone (inl : X -> sum_dcpo) := fun x x' p => p.
  Definition inr_is_monotone : is_monotone (inr : Y -> sum_dcpo) := fun y y' p => p.

  Definition inl_scm : ScottContinuousMap X sum_dcpo :=
    Build_ScottContinuousMap_lub (inl : X -> sum_dcpo) inl_is_monotone
      (fun D => eq_lub R antisymm_sum_dcpo_rel _ (is_lub_inl_image D)
                  (dcpo_lub_is_least_ub (directed_set_image inl_is_monotone D))).

  Definition inr_scm : ScottContinuousMap Y sum_dcpo :=
    Build_ScottContinuousMap_lub (inr : Y -> sum_dcpo) inr_is_monotone
      (fun D => eq_lub R antisymm_sum_dcpo_rel _ (is_lub_inr_image D)
                  (dcpo_lub_is_least_ub (directed_set_image inr_is_monotone D))).

  (** * 3. Copairing *)

  Section Copair.

    Context {Z : DCPO} (f : ScottContinuousMap X Z) (g : ScottContinuousMap Y Z).

    Definition copair_fun : sum_dcpo -> Z := copair (f : X -> Z) (g : Y -> Z).

    Definition copair_is_monotone : is_monotone copair_fun :=
      copair_monotone (fun x x' p => scm_monotone f p) (fun y y' p => scm_monotone g p).

    Lemma copair_lub (D : DirectedSet (dcpo_rel sum_dcpo))
      : copair_fun (dcpo_lub D) = dcpo_lub (directed_set_image copair_is_monotone D).
    Proof.
      destruct (all_inl_or_all_inr X Y D) as [HD | HD].
      - refine (ap copair_fun (sum_dcpo_lub_inl D HD) @ _).
        refine (scm_on_lub f (left_directed_set X Y D HD) @ _).
        apply dcpo_lub_eq_cofinal.
        + intro i. exists i. exact (eq_to_le_dcpo (ap copair_fun (left_map_eq X Y D HD i))^).
        + intro i. exists i. exact (eq_to_le_dcpo (ap copair_fun (left_map_eq X Y D HD i))).
      - refine (ap copair_fun (sum_dcpo_lub_inr D HD) @ _).
        refine (scm_on_lub g (right_directed_set X Y D HD) @ _).
        apply dcpo_lub_eq_cofinal.
        + intro i. exists i. exact (eq_to_le_dcpo (ap copair_fun (right_map_eq X Y D HD i))^).
        + intro i. exists i. exact (eq_to_le_dcpo (ap copair_fun (right_map_eq X Y D HD i))).
    Qed.

    Definition copair_scm : ScottContinuousMap sum_dcpo Z :=
      Build_ScottContinuousMap_lub copair_fun copair_is_monotone copair_lub.

    Example copair_scm_inl (x : X) : copair_scm (inl x) = f x := idpath.
    Example copair_scm_inr (y : Y) : copair_scm (inr y) = g y := idpath.

  End Copair.

End BinarySum.
