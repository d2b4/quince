(** A Fubini theorem for DCPOs: for a monotone map out of a product,
    the two iterated suprema over a pair of directed sets agree, and
    both equal the supremum over a directed set in the product.

    Translated from UniMath.OrderTheory.DCPOs.Core.FubiniTheorem
    (Niels van der Weide) into the Coq-HoTT foundation.  The swap
    theorem for a pair of directed sets is proved directly rather than
    through the product directed set, and monotone maps are a function
    with a proof rather than a bundled type.

    Contents:
    1. Partial applications of a monotone map on a product
    2. The inner suprema [fubini_l], [fubini_r] are monotone
    3. Fubini: the iterated suprema agree [fubini_swap]
    4. Suprema over a directed set in the product [fubini_pair_l],
       [fubini_pair_r]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Core.FubiniTheorem;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 240 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs ScottContinuous ScottContinuousMaps ProductDCPO.

Local Open Scope dcpo_scope.

Section Fubini.

  Context `{Funext} {X Y Z : DCPO} (f : X × Y -> Z) (Hf : is_monotone f).

  (** * 1. Partial applications *)

  Definition app_l (x : X) : Y -> Z := fun y => f (x, y).
  Definition app_r (y : Y) : X -> Z := fun x => f (x, y).

  Lemma is_monotone_app_l (x : X) : is_monotone (app_l x).
  Proof.
    intros y1 y2 p. exact (Hf (x, y1) (x, y2) (reflexivity x, p)).
  Qed.

  Lemma is_monotone_app_r (y : Y) : is_monotone (app_r y).
  Proof.
    intros x1 x2 p. exact (Hf (x1, y) (x2, y) (p, reflexivity y)).
  Qed.

  (** * 2. The inner suprema are monotone *)

  Definition fubini_l (D2 : DirectedSet (dcpo_rel Y)) (x : X) : Z :=
    dcpo_lub (directed_set_image (is_monotone_app_l x) D2).

  Definition fubini_r (D1 : DirectedSet (dcpo_rel X)) (y : Y) : Z :=
    dcpo_lub (directed_set_image (is_monotone_app_r y) D1).

  Lemma is_monotone_fubini_l (D2 : DirectedSet (dcpo_rel Y))
    : is_monotone (fubini_l D2).
  Proof.
    intros x1 x2 p. apply dcpo_lub_le_cofinal. intro j. exists j.
    exact (Hf (x1, ds_map D2 j) (x2, ds_map D2 j) (p, reflexivity _)).
  Qed.

  Lemma is_monotone_fubini_r (D1 : DirectedSet (dcpo_rel X))
    : is_monotone (fubini_r D1).
  Proof.
    intros y1 y2 p. apply dcpo_lub_le_cofinal. intro i. exists i.
    exact (Hf (ds_map D1 i, y1) (ds_map D1 i, y2) (reflexivity _, p)).
  Qed.

  (** * 3. Fubini: the iterated suprema agree *)

  Theorem fubini_swap (D1 : DirectedSet (dcpo_rel X)) (D2 : DirectedSet (dcpo_rel Y))
    : dcpo_lub (directed_set_image (is_monotone_fubini_l D2) D1)
      = dcpo_lub (directed_set_image (is_monotone_fubini_r D1) D2).
  Proof.
    apply (dcpo_antisymm Z).
    - refine (dcpo_lub_le (directed_set_image (is_monotone_fubini_l D2) D1)
                (fun i => dcpo_lub_le
                (directed_set_image (is_monotone_app_l (ds_map D1 i)) D2)
                (fun j => _))).
      exact (transitivity
               (le_dcpo_lub (directed_set_image (is_monotone_app_r (ds_map D2 j)) D1) i)
               (le_dcpo_lub (directed_set_image (is_monotone_fubini_r D1) D2) j)).
    - refine (dcpo_lub_le (directed_set_image (is_monotone_fubini_r D1) D2)
                (fun j => dcpo_lub_le
                (directed_set_image (is_monotone_app_r (ds_map D2 j)) D1)
                (fun i => _))).
      exact (transitivity
               (le_dcpo_lub (directed_set_image (is_monotone_app_l (ds_map D1 i)) D2) j)
               (le_dcpo_lub (directed_set_image (is_monotone_fubini_l D2) D1) i)).
  Qed.

  (** * 4. Suprema over a directed set in the product *)

  Theorem fubini_pair_l (D : DirectedSet (dcpo_rel (X × Y)))
    : dcpo_lub (directed_set_image Hf D)
      = dcpo_lub (directed_set_image
                    (is_monotone_fubini_l (scm_image pr2_scm D)) (scm_image pr1_scm D)).
  Proof.
    apply (dcpo_antisymm Z).
    - refine (dcpo_lub_le (directed_set_image Hf D) (fun i => _)).
      refine (transitivity _ (le_dcpo_lub (directed_set_image
                (is_monotone_fubini_l (scm_image pr2_scm D)) (scm_image pr1_scm D)) i)).
      refine (transitivity _ (le_dcpo_lub (directed_set_image
                (is_monotone_app_l (fst (ds_map D i))) (scm_image pr2_scm D)) i)).
      exact (eq_to_le_dcpo (ap f (eta_prod (ds_map D i))^)).
    - refine (dcpo_lub_le (directed_set_image
                (is_monotone_fubini_l (scm_image pr2_scm D)) (scm_image pr1_scm D))
                (fun i => dcpo_lub_le (directed_set_image
                (is_monotone_app_l (fst (ds_map D i))) (scm_image pr2_scm D))
                (fun j => _))).
      refine (Trunc_rec _ (ds_upper D i j)). intros [k [p q]].
      refine (transitivity _ (le_dcpo_lub (directed_set_image Hf D) k)).
      refine (transitivity (Hf (fst (ds_map D i), snd (ds_map D j))
                              (fst (ds_map D k), snd (ds_map D k)) (fst p, snd q)) _).
      exact (eq_to_le_dcpo (ap f (eta_prod (ds_map D k)))).
  Qed.

  Theorem fubini_pair_r (D : DirectedSet (dcpo_rel (X × Y)))
    : dcpo_lub (directed_set_image Hf D)
      = dcpo_lub (directed_set_image
                    (is_monotone_fubini_r (scm_image pr1_scm D)) (scm_image pr2_scm D)).
  Proof.
    apply (dcpo_antisymm Z).
    - refine (dcpo_lub_le (directed_set_image Hf D) (fun j => _)).
      refine (transitivity _ (le_dcpo_lub (directed_set_image
                (is_monotone_fubini_r (scm_image pr1_scm D)) (scm_image pr2_scm D)) j)).
      refine (transitivity _ (le_dcpo_lub (directed_set_image
                (is_monotone_app_r (snd (ds_map D j))) (scm_image pr1_scm D)) j)).
      exact (eq_to_le_dcpo (ap f (eta_prod (ds_map D j))^)).
    - refine (dcpo_lub_le (directed_set_image
                (is_monotone_fubini_r (scm_image pr1_scm D)) (scm_image pr2_scm D))
                (fun j => dcpo_lub_le (directed_set_image
                (is_monotone_app_r (snd (ds_map D j))) (scm_image pr1_scm D))
                (fun i => _))).
      refine (Trunc_rec _ (ds_upper D i j)). intros [k [p q]].
      refine (transitivity _ (le_dcpo_lub (directed_set_image Hf D) k)).
      refine (transitivity (Hf (fst (ds_map D i), snd (ds_map D j))
                              (fst (ds_map D k), snd (ds_map D k)) (fst p, snd q)) _).
      exact (eq_to_le_dcpo (ap f (eta_prod (ds_map D k)))).
  Qed.

  Corollary fubini_swap_pair (D : DirectedSet (dcpo_rel (X × Y)))
    : dcpo_lub (directed_set_image
                  (is_monotone_fubini_l (scm_image pr2_scm D)) (scm_image pr1_scm D))
      = dcpo_lub (directed_set_image
                    (is_monotone_fubini_r (scm_image pr1_scm D)) (scm_image pr2_scm D)).
  Proof.
    exact ((fubini_pair_l D)^ @ fubini_pair_r D).
  Qed.

End Fubini.
