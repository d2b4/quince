(** Binary products of DCPOs: the componentwise order is directed
    complete, the projections and pairing are Scott-continuous, and
    suprema are computed componentwise.

    Translated from UniMath.OrderTheory.DCPOs.Examples.BinaryProducts
    (Niels van der Weide), sections 1 to 7, into the Coq-HoTT
    foundation.  Section 8 (a basis) is in ProductDCPOBasis.v, section
    9 (products of Scott opens) in ProductScottOpen.v, and section 10
    (strongly maximal elements) in ProductMaximal.v.

    Contents:
    1. Least upper bounds in the product
    2. The product DCPO [prod_dcpo] and pointed DCPO [prod_pdcpo]
    3. The projections [pr1_scm], [pr2_scm]
    4. Pairing, tensor, swap, and associativity maps
    5. Suprema in the product are componentwise

    Layer: OrderTheory.

    Provenance: UniMath; module
    UniMath.OrderTheory.DCPOs.Examples.BinaryProducts (sections 1-7); commit
    5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 939 upstream lines; adapted.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets LeastUpperBounds DCPOs ScottContinuous ScottContinuousMaps.

Local Open Scope dcpo_scope.

(** * 1. Least upper bounds in the product *)

Section ProductDCPO.

  Context `{Funext} (X Y : DCPO).

  Let R := prod_rel (dcpo_rel X) (dcpo_rel Y).

  Lemma is_least_upperbound_pair {I : Type} (D : I -> X * Y) {x : X} {y : Y}
      (Hx : is_least_upperbound (dcpo_rel X) (fun i => fst (D i)) x)
      (Hy : is_least_upperbound (dcpo_rel Y) (fun i => snd (D i)) y)
    : is_least_upperbound R D (x, y).
  Proof.
    split.
    - intro i. exact (lub_is_ub Hx i, lub_is_ub Hy i).
    - intros z Hz.
      exact (lub_is_least Hx (fun i => fst (Hz i)),
             lub_is_least Hy (fun i => snd (Hz i))).
  Qed.

  Lemma antisymm_prod_rel (a b : X * Y) : R a b -> R b a -> a = b.
  Proof.
    intros [p1 p2] [q1 q2].
    apply path_prod.
    - exact (dcpo_antisymm X _ _ p1 q1).
    - exact (dcpo_antisymm Y _ _ p2 q2).
  Qed.

  (** * 2. The product DCPO *)

  Lemma is_dcpo_prod : is_dcpo R.
  Proof.
    intros I D HD.
    pose (Dx := Build_DirectedSet I (fun i => fst (D i))
                  (is_directed_comp fst (fun a b p => fst p) HD)).
    pose (Dy := Build_DirectedSet I (fun i => snd (D i))
                  (is_directed_comp snd (fun a b p => snd p) HD)).
    exists (dcpo_lub Dx, dcpo_lub Dy).
    apply is_least_upperbound_pair.
    - exact (dcpo_lub_is_least_ub Dx).
    - exact (dcpo_lub_is_least_ub Dy).
  Defined. (* data: the least upper bounds, which the lub examples reduce *)

  Definition prod_dcpo : DCPO :=
    make_dcpo (X * Y) R _ antisymm_prod_rel _ is_dcpo_prod.

End ProductDCPO.

Notation "X × Y" := (prod_dcpo X Y) (at level 40, left associativity) : dcpo_scope.

Definition prod_pdcpo `{Funext} (X Y : PointedDCPO) : PointedDCPO :=
  Build_PointedDCPO (X × Y) (pdcpo_bottom X, pdcpo_bottom Y)
    (fun a => (pdcpo_is_bottom X (fst a), pdcpo_is_bottom Y (snd a))).

(** * 3. The projections *)

Section Projections.

  Context `{Funext} {X Y : DCPO}.

  Definition prod_dcpo_le {a b : X × Y} (p : fst a ⊑ fst b) (q : snd a ⊑ snd b)
    : a ⊑ b := (p, q).

  Lemma fst_is_scott_continuous : is_scott_continuous (fst : X × Y -> X).
  Proof.
    split.
    - intros a b p. exact (fst p).
    - intros I D HD z Hz. split.
      + intro i. exact (fst (lub_is_ub Hz i)).
      + intros x Hx.
        refine (fst (lub_is_least Hz (y := (x, snd z)) _)).
        intro i. exact (Hx i, snd (lub_is_ub Hz i)).
  Qed.

  Lemma snd_is_scott_continuous : is_scott_continuous (snd : X × Y -> Y).
  Proof.
    split.
    - intros a b p. exact (snd p).
    - intros I D HD z Hz. split.
      + intro i. exact (snd (lub_is_ub Hz i)).
      + intros y Hy.
        refine (snd (lub_is_least Hz (y := (fst z, y)) _)).
        intro i. exact (fst (lub_is_ub Hz i), Hy i).
  Qed.

  Definition pr1_scm : ScottContinuousMap (X × Y) X :=
    Build_ScottContinuousMap (fst : X × Y -> X) fst_is_scott_continuous.

  Definition pr2_scm : ScottContinuousMap (X × Y) Y :=
    Build_ScottContinuousMap (snd : X × Y -> Y) snd_is_scott_continuous.

  (** * 4. Pairing, tensor, swap, and associativity maps *)

  Lemma pair_is_scott_continuous {W : DCPO} {f : W -> X} {g : W -> Y}
      (Hf : is_scott_continuous f) (Hg : is_scott_continuous g)
    : is_scott_continuous (fun w => (f w, g w) : X × Y).
  Proof.
    split.
    - intros a b p.
      exact (is_scott_continuous_monotone Hf a b p,
             is_scott_continuous_monotone Hg a b p).
    - intros I D HD w Hw.
      pose (Lf := is_scott_continuous_lub Hf HD w Hw).
      pose (Lg := is_scott_continuous_lub Hg HD w Hw).
      split.
      + intro i. exact (lub_is_ub Lf i, lub_is_ub Lg i).
      + intros z Hz.
        exact (lub_is_least Lf (fun i => fst (Hz i)),
               lub_is_least Lg (fun i => snd (Hz i))).
  Qed.

  Definition pair_scm {W : DCPO}
      (f : ScottContinuousMap W X) (g : ScottContinuousMap W Y)
    : ScottContinuousMap W (X × Y) :=
    Build_ScottContinuousMap (fun w => (f w, g w) : X × Y)
      (pair_is_scott_continuous (scm_is_scott_continuous f)
         (scm_is_scott_continuous g)).

End Projections.

Notation "⟨ f , g ⟩" := (pair_scm f g) : dcpo_scope.

Definition swap_scm `{Funext} {X Y : DCPO}
  : ScottContinuousMap (X × Y) (Y × X) :=
  ⟨ pr2_scm , pr1_scm ⟩.

Definition tensor_scm `{Funext} {X1 X2 Y1 Y2 : DCPO}
    (f1 : ScottContinuousMap X1 Y1) (f2 : ScottContinuousMap X2 Y2)
  : ScottContinuousMap (X1 × X2) (Y1 × Y2) :=
  ⟨ pr1_scm · f1 , pr2_scm · f2 ⟩.

Definition assoc_scm `{Funext} (X Y Z : DCPO)
  : ScottContinuousMap (X × (Y × Z)) ((X × Y) × Z) :=
  ⟨ ⟨ pr1_scm , pr2_scm · pr1_scm ⟩ , pr2_scm · pr2_scm ⟩.

(** Strict versions for pointed DCPOs. *)
Section PointedProjections.

  Context `{Funext} {X Y : PointedDCPO}.

  Definition pr1_sscm : StrictScottContinuousMap (prod_pdcpo X Y) X :=
    Build_StrictScottContinuousMap (fst : prod_pdcpo X Y -> X)
      (fst_is_scott_continuous, idpath).

  Definition pr2_sscm : StrictScottContinuousMap (prod_pdcpo X Y) Y :=
    Build_StrictScottContinuousMap (snd : prod_pdcpo X Y -> Y)
      (snd_is_scott_continuous, idpath).

  Definition pair_sscm {W : PointedDCPO}
      (f : StrictScottContinuousMap W X) (g : StrictScottContinuousMap W Y)
    : StrictScottContinuousMap W (prod_pdcpo X Y) :=
    Build_StrictScottContinuousMap (fun w => (f w, g w) : prod_pdcpo X Y)
      (pair_is_scott_continuous (fst (sscm_is_strict_scott_continuous f))
         (fst (sscm_is_strict_scott_continuous g)),
       path_prod' (sscm_on_bot f) (sscm_on_bot g)).

End PointedProjections.

(** * 5. Suprema in the product are componentwise *)

Section ProductLub.

  Context `{Funext} {X Y : DCPO}.

  Lemma prod_dcpo_lub (D : DirectedSet (dcpo_rel (X × Y)))
    : dcpo_lub D = (dcpo_lub (scm_image pr1_scm D), dcpo_lub (scm_image pr2_scm D)).
  Proof.
    refine (eq_lub _ (dcpo_antisymm (X × Y)) _ (dcpo_lub_is_least_ub D) _).
    apply is_least_upperbound_pair.
    - exact (dcpo_lub_is_least_ub (scm_image pr1_scm D)).
    - exact (dcpo_lub_is_least_ub (scm_image pr2_scm D)).
  Qed.

  Lemma prod_dcpo_lub' (D1 : DirectedSet (dcpo_rel X)) (D2 : DirectedSet (dcpo_rel Y))
    : dcpo_lub (X := X × Y) (prod_directed_set D1 D2) = (dcpo_lub D1, dcpo_lub D2).
  Proof.
    apply (dcpo_antisymm (X × Y)).
    - apply dcpo_lub_le. intros [i j].
      exact (le_dcpo_lub D1 i, le_dcpo_lub D2 j).
    - refine (Trunc_rec _ (ds_inhabited D1)). intro i.
      refine (Trunc_rec _ (ds_inhabited D2)). intro j.
      pose (P := prod_directed_set D1 D2 : DirectedSet (dcpo_rel (X × Y))).
      split.
      + apply dcpo_lub_le. intro i'.
        exact (fst (le_dcpo_lub P (i', j))).
      + apply dcpo_lub_le. intro j'.
        exact (snd (le_dcpo_lub P (i, j'))).
  Qed.

End ProductLub.
