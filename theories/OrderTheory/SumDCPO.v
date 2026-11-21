(** Coproducts of a set-indexed family of DCPOs: the dependent sum of
    the carriers with the sum order.  A directed set in the sum lies
    over a single index, which gives its supremum; the inclusions and
    the copairing of a family of Scott-continuous maps are
    Scott-continuous.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Sums
    (Niels van der Weide) into the Coq-HoTT foundation.  Upstream
    rewrites with equations [D i = (x; y)]; here the common index of a
    directed set is a proposition [index_data], and the fibre family
    is obtained by transport along the index equations.

    Contents:
    1. Directed sets in the sum lie over one index
    2. The sum DCPO [sigma_dcpo]
    3. The inclusions are Scott-continuous [sigma_in_scm]
    4. Copairing [sigma_copair_scm]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Examples.Sums;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 442 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs ScottContinuous ScottContinuousMaps
  SumPreorder.

Local Open Scope dcpo_scope.

Section SigmaSum.

  Context `{Funext} {A : Type} `{IsHSet A} (Y : A -> DCPO).

  Let Yc : A -> Type := fun a => Y a.
  Let R : Relation { a : A & Yc a } := sigma_rel (fun a => dcpo_rel (Y a)).

  (** Transporting both sides along an index equation preserves the
      order, whatever the equations used. *)
  Lemma transport_le {a : A} {u v : { a : A & Yc a }} (pu : u.1 = a) (pv : v.1 = a)
      (q : R u v)
    : transport Yc pu u.2 ⊑ transport Yc pv v.2.
  Proof.
    destruct u as [b y], v as [b' y'], q as [p q]. cbn in *.
    destruct p, pu. cbn in *.
    assert (r : idpath = pv) by apply path_ishprop.
    destruct r. exact q.
  Qed.

  (** * 1. Directed sets in the sum lie over one index *)

  Section DirectedSetInSum.

    Context (D : DirectedSet R).

    Lemma same_index (i j : ds_index D) : (ds_map D i).1 = (ds_map D j).1.
    Proof.
      refine (Trunc_rec _ (ds_upper D i j)). intros [k [[p _] [q _]]].
      exact (p @ q^).
    Qed.

    Definition index_data_type : Type := { a : A & forall i, (ds_map D i).1 = a }.

    Local Instance ishprop_index_data_type : IsHProp index_data_type.
    Proof.
      apply hprop_allpath. intros [a Ha] [a' Ha'].
      apply path_sigma_hprop. cbn.
      refine (Trunc_rec _ (ds_inhabited D)). intro i. exact ((Ha i)^ @ Ha' i).
    Qed.

    Definition index_data : index_data_type.
    Proof.
      refine (Trunc_rec _ (ds_inhabited D)). intro i.
      exact ((ds_map D i).1; fun j => same_index j i).
    Defined. (* data: its value is computed with *)

    Section Fibre.

      Context (a : A) (Ha : forall i, (ds_map D i).1 = a).

      Definition fibre_map (i : ds_index D) : Y a := transport Yc (Ha i) (ds_map D i).2.

      Definition fibre_map_eq (i : ds_index D) : ds_map D i = (a; fibre_map i) :=
        path_sigma' Yc (Ha i) idpath.

      Lemma is_directed_fibre_map : is_directed (dcpo_rel (Y a)) fibre_map.
      Proof.
        split.
        - exact (ds_inhabited D).
        - intros i j. refine (Trunc_rec _ (ds_upper D i j)). intros [k [p1 p2]].
          exact (tr (k; (transport_le (Ha i) (Ha k) p1, transport_le (Ha j) (Ha k) p2))).
      Qed.

      Definition fibre_directed_set : DirectedSet (dcpo_rel (Y a)) :=
        Build_DirectedSet _ _ is_directed_fibre_map.

      Lemma is_lub_fibre
        : is_least_upperbound R (ds_map D) (a; dcpo_lub fibre_directed_set).
      Proof.
        split.
        - intro i. exact (Ha i; le_dcpo_lub fibre_directed_set i).
        - intros [b y'] Hy.
          refine (Trunc_rec _ (ds_inhabited D)). intro i.
          assert (p : a = b) by exact ((Ha i)^ @ (Hy i).1).
          destruct p. exists idpath. cbn.
          apply dcpo_lub_le. intro j.
          exact (transport (fun r => transport Yc r (ds_map D j).2 ⊑ y')
                   (path_ishprop _ _) (Hy j).2).
      Qed.

    End Fibre.

    Definition sigma_lub : Lub R (ds_map D) :=
      Build_Lub (index_data.1; dcpo_lub (fibre_directed_set index_data.1 index_data.2))
        (is_lub_fibre index_data.1 index_data.2).

  End DirectedSetInSum.

  (** * 2. The sum DCPO *)

  Definition antisymm_sigma_dcpo_rel (u v : { a : A & Yc a }) : R u v -> R v u -> u = v :=
    antisymm_sigma_rel _ (fun a => dcpo_antisymm (Y a)) u v.

  Lemma is_dcpo_sigma : is_dcpo R.
  Proof.
    intros I D HD. exact (sigma_lub (Build_DirectedSet I D HD)).
  Defined. (* data: the least upper bounds, which the lub examples reduce *)

  Definition sigma_dcpo : DCPO :=
    make_dcpo { a : A & Yc a } R _ antisymm_sigma_dcpo_rel _ is_dcpo_sigma.

  Lemma sigma_dcpo_lub (D : DirectedSet (dcpo_rel sigma_dcpo)) (a : A)
      (Ha : forall i, (ds_map D i).1 = a)
    : dcpo_lub D = (a; dcpo_lub (fibre_directed_set D a Ha)).
  Proof.
    exact (eq_lub R antisymm_sigma_dcpo_rel _ (dcpo_lub_is_least_ub D) (is_lub_fibre D a Ha)).
  Qed.

  (** * 3. The inclusions are Scott-continuous *)

  Lemma is_lub_in_image (a : A) (D : DirectedSet (dcpo_rel (Y a)))
    : is_least_upperbound R (fun i => (a; ds_map D i)) (a; dcpo_lub D).
  Proof.
    split.
    - intro i. exact (idpath; le_dcpo_lub D i).
    - intros [b y'] Hy.
      refine (Trunc_rec _ (ds_inhabited D)). intro i.
      assert (p : a = b) by exact (Hy i).1.
      destruct p. exists idpath. cbn.
      apply dcpo_lub_le. intro j.
      exact (transport (fun r => transport Yc r (ds_map D j) ⊑ y')
               (path_ishprop (Hy j).1 idpath) (Hy j).2).
  Qed.

  Definition sigma_in (a : A) : Y a -> sigma_dcpo := fun y => (a; y).

  Definition sigma_in_is_monotone (a : A) : is_monotone (sigma_in a) :=
    fun y y' p => sigma_in_monotone _ a p.

  Definition sigma_in_scm (a : A) : ScottContinuousMap (Y a) sigma_dcpo :=
    Build_ScottContinuousMap_lub (sigma_in a) (sigma_in_is_monotone a)
      (fun D => eq_lub R antisymm_sigma_dcpo_rel _ (is_lub_in_image a D)
                  (dcpo_lub_is_least_ub (directed_set_image (sigma_in_is_monotone a) D))).

  (** * 4. Copairing *)

  Section Copair.

    Context {Z : DCPO} (f : forall a, ScottContinuousMap (Y a) Z).

    Definition sigma_copair_fun : sigma_dcpo -> Z := fun u => f u.1 u.2.

    Definition sigma_copair_is_monotone : is_monotone sigma_copair_fun :=
      sigma_copair_monotone _ (fun a y y' p => scm_monotone (f a) p).

    Lemma sigma_copair_transport {b a : A} (p : b = a) (y : Y b)
      : f b y = f a (transport Yc p y).
    Proof.
      destruct p. reflexivity.
    Qed.

    Lemma sigma_copair_lub (D : DirectedSet (dcpo_rel sigma_dcpo))
      : sigma_copair_fun (dcpo_lub D)
        = dcpo_lub (directed_set_image sigma_copair_is_monotone D).
    Proof.
      destruct (index_data D) as [a Ha].
      refine (ap sigma_copair_fun (sigma_dcpo_lub D a Ha) @ _).
      refine (scm_on_lub (f a) (fibre_directed_set D a Ha) @ _).
      apply dcpo_lub_eq_cofinal.
      - intro i. exists i.
        exact (eq_to_le_dcpo (sigma_copair_transport (Ha i) (ds_map D i).2)^).
      - intro i. exists i.
        exact (eq_to_le_dcpo (sigma_copair_transport (Ha i) (ds_map D i).2)).
    Qed.

    Definition sigma_copair_scm : ScottContinuousMap sigma_dcpo Z :=
      Build_ScottContinuousMap_lub sigma_copair_fun sigma_copair_is_monotone
        sigma_copair_lub.

    Example sigma_copair_scm_in (a : A) (y : Y a) : sigma_copair_scm (a; y) = f a y := idpath.

  End Copair.

End SigmaSum.
