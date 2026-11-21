(** Exponentials of DCPOs: the Scott-continuous maps between two DCPOs
    form a DCPO under the pointwise order, with pointwise suprema;
    evaluation and abstraction are Scott-continuous, with the beta law
    [lam_eval].  Uniqueness of the transpose is not proved, here or in
    upstream's file, so cartesian closedness is not stated.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Exponentials
    (Niels van der Weide) into the Coq-HoTT foundation.  Upstream's
    calculation lemmas on constant directed sets are not needed: the
    abstraction law is proved from continuity of f in its second
    argument and the cofinality lemma.

    Contents:
    1. The pointwise order on Scott-continuous maps
    2. Pointwise suprema are Scott-continuous
    3. The function-space DCPO [funspace_dcpo] and its pointed version
    4. Evaluation [eval_scm]
    5. Abstraction [lam_scm]

    Layer: OrderTheory.

    Provenance: UniMath; module
    UniMath.OrderTheory.DCPOs.Examples.Exponentials; commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 356 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs ScottContinuous ScottContinuousMaps
  ProductDCPO CoordinateContinuity.

Local Open Scope dcpo_scope.

(** * 1. The pointwise order on Scott-continuous maps *)

Section FunspaceDCPO.

  Context `{Funext} (X Y : DCPO).

  Definition scm_rel : Relation (ScottContinuousMap X Y) :=
    fun f g => forall x, f x ⊑ g x.

  Global Instance preorder_scm_rel : PreOrder scm_rel.
  Proof.
    constructor.
    - intros f x. reflexivity.
    - intros f g h p q x. exact (transitivity (p x) (q x)).
  Qed.

  Global Instance ishprop_scm_rel (f g : ScottContinuousMap X Y)
    : IsHProp (scm_rel f g).
  Proof.
    unfold scm_rel. exact _.
  Qed.

  Lemma antisymm_scm_rel (f g : ScottContinuousMap X Y)
    : scm_rel f g -> scm_rel g f -> f = g.
  Proof.
    intros p q. apply path_scm. intro x.
    exact (dcpo_antisymm Y _ _ (p x) (q x)).
  Qed.

  (** * 2. Pointwise suprema are Scott-continuous *)

  Definition app_scm_directed_set (D : DirectedSet scm_rel) (x : X)
    : DirectedSet (dcpo_rel Y) :=
    Build_DirectedSet (ds_index D) (fun i => scm_map (ds_map D i) x)
      (is_directed_comp (fun f : ScottContinuousMap X Y => scm_map f x)
         (fun f g p => p x) (ds_is_directed D)).

  Definition pointwise_lub_scm (D : DirectedSet scm_rel) (x : X) : Y :=
    dcpo_lub (app_scm_directed_set D x).

  Lemma is_monotone_pointwise_lub_scm (D : DirectedSet scm_rel)
    : is_monotone (pointwise_lub_scm D).
  Proof.
    intros x1 x2 p. apply dcpo_lub_le_cofinal. intro i. exists i.
    exact (scm_monotone (ds_map D i) p).
  Qed.

  Lemma is_scott_continuous_pointwise_lub_scm (D : DirectedSet scm_rel)
    : is_scott_continuous (pointwise_lub_scm D).
  Proof.
    apply (is_scott_continuous_chosen_lub _ (is_monotone_pointwise_lub_scm D)).
    intro D'. apply (dcpo_antisymm Y).
    - refine (dcpo_lub_le (app_scm_directed_set D (dcpo_lub D')) (fun i => _)).
      refine (transport (fun z => z ⊑ _) (scm_on_lub (ds_map D i) D')^ _).
      refine (dcpo_lub_le (scm_image (ds_map D i) D') (fun j => _)).
      refine (transitivity _ (le_dcpo_lub
                (directed_set_image (is_monotone_pointwise_lub_scm D) D') j)).
      exact (le_dcpo_lub (app_scm_directed_set D (ds_map D' j)) i).
    - refine (dcpo_lub_le
                (directed_set_image (is_monotone_pointwise_lub_scm D) D') (fun j => _)).
      refine (dcpo_lub_le (app_scm_directed_set D (ds_map D' j)) (fun i => _)).
      refine (transitivity _ (le_dcpo_lub (app_scm_directed_set D (dcpo_lub D')) i)).
      exact (scm_monotone (ds_map D i) (le_dcpo_lub D' j)).
  Qed.

  Definition lub_scm (D : DirectedSet scm_rel) : ScottContinuousMap X Y :=
    Build_ScottContinuousMap _ (is_scott_continuous_pointwise_lub_scm D).

  Lemma is_lub_lub_scm (D : DirectedSet scm_rel)
    : is_least_upperbound scm_rel (ds_map D) (lub_scm D).
  Proof.
    split.
    - intros i x. exact (le_dcpo_lub (app_scm_directed_set D x) i).
    - intros g Hg x. apply dcpo_lub_le. intro i. exact (Hg i x).
  Qed.

  (** * 3. The function-space DCPO *)

  Lemma is_dcpo_scm : is_dcpo scm_rel.
  Proof.
    intros I E HE.
    exists (lub_scm (Build_DirectedSet I E HE)).
    exact (is_lub_lub_scm (Build_DirectedSet I E HE)).
  Defined. (* data: the least upper bounds, which later proofs reduce *)

  Definition funspace_dcpo : DCPO :=
    make_dcpo (ScottContinuousMap X Y) scm_rel _ antisymm_scm_rel _ is_dcpo_scm.

End FunspaceDCPO.

Definition funspace_pdcpo `{Funext} (X : DCPO) (Y : PointedDCPO) : PointedDCPO :=
  Build_PointedDCPO (funspace_dcpo X Y) (const_scm X (pdcpo_bottom Y))
    (fun f x => pdcpo_is_bottom Y (f x)).

(** * 4. Evaluation *)

Section Eval.

  Context `{Funext} (X Y : DCPO).

  Definition eval_fun : X × funspace_dcpo X Y -> Y := fun xf => snd xf (fst xf).

  Lemma eval_is_scott_continuous_l (x : X)
    : is_scott_continuous (fun f : funspace_dcpo X Y => eval_fun (x, f)).
  Proof.
    apply (is_scott_continuous_chosen_lub
             (fun f : funspace_dcpo X Y => eval_fun (x, f))
             (fun f g p => (p : scm_rel X Y f g) x)).
    intro D. apply dcpo_lub_eq_cofinal.
    - intro i. exists i. reflexivity.
    - intro i. exists i. reflexivity.
  Qed.

  Lemma eval_is_scott_continuous_r (f : funspace_dcpo X Y)
    : is_scott_continuous (fun x : X => eval_fun (x, f)).
  Proof.
    exact (scm_is_scott_continuous f).
  Qed.

  Definition eval_scm : ScottContinuousMap (X × funspace_dcpo X Y) Y :=
    coordinates_scm eval_fun eval_is_scott_continuous_l eval_is_scott_continuous_r.

End Eval.

(** * 5. Abstraction *)

Section Lam.

  Context `{Funext} {X Y Z : DCPO} (f : ScottContinuousMap (X × Z) Y).

  Lemma lam_fun_is_scott_continuous (z : Z)
    : is_scott_continuous (fun x : X => f (x, z)).
  Proof.
    exact (comp_is_scott_continuous
             (pair_is_scott_continuous (id_is_scott_continuous X)
                (const_is_scott_continuous X z))
             (scm_is_scott_continuous f)).
  Qed.

  Definition lam_fun (z : Z) : funspace_dcpo X Y :=
    Build_ScottContinuousMap _ (lam_fun_is_scott_continuous z).

  Lemma lam_monotone : is_monotone lam_fun.
  Proof.
    intros z1 z2 p x.
    exact (scm_monotone f (x := (x, z1)) (y := (x, z2)) (reflexivity x, p)).
  Qed.

  (** f is Scott-continuous in its second argument. *)
  Lemma lam_arg_is_scott_continuous (x : X)
    : is_scott_continuous (fun z : Z => f (x, z)).
  Proof.
    exact (comp_is_scott_continuous
             (pair_is_scott_continuous (const_is_scott_continuous Z x)
                (id_is_scott_continuous Z))
             (scm_is_scott_continuous f)).
  Qed.

  Lemma lam_lub (D : DirectedSet (dcpo_rel Z))
    : lam_fun (dcpo_lub D) = dcpo_lub (directed_set_image lam_monotone D).
  Proof.
    apply path_scm. intro x.
    refine (is_scott_continuous_on_lub (lam_arg_is_scott_continuous x) D @ _).
    apply dcpo_lub_eq_cofinal.
    - intro i. exists i. reflexivity.
    - intro i. exists i. reflexivity.
  Qed.

  Definition lam_scm : ScottContinuousMap Z (funspace_dcpo X Y) :=
    Build_ScottContinuousMap_lub lam_fun lam_monotone lam_lub.

  Example lam_eval (z : Z) (x : X) : eval_scm X Y (x, lam_scm z) = f (x, z)
    := idpath.

End Lam.
