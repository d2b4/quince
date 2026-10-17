(** Scott opens of a binary product of DCPOs: fixing one coordinate of
    a Scott open gives a Scott open of the other factor, and the
    product of two Scott opens is a Scott open of the product.

    Translated from UniMath.OrderTheory.DCPOs.Examples.BinaryProducts
    (Niels van der Weide), section 9, into the Coq-HoTT foundation.
    Upstream rewrites with the supremum of a constant directed set;
    here upward closure replaces that rewriting.

    Contents:
    1. Sections of a Scott open [section_fst_scott_open],
       [section_snd_scott_open]
    2. Products of Scott opens [prod_scott_open]

    Layer: OrderTheory.
    Dependencies: Preorders, DirectedSets, DCPOs, ScottContinuous,
    ScottContinuousMaps, ProductDCPO, ScottTopology, HoTT Basics, Types,
    Truncations.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.OrderTheory Require Import
  Preorders DirectedSets DCPOs ScottContinuous ScottContinuousMaps ProductDCPO
  ScottTopology.

Local Open Scope dcpo_scope.

Section ProductScottOpen.

  Context `{Funext} {X Y : DCPO}.

  Let const_ds {Z : DCPO} (z : Z) : directed_set (dcpo_rel Z) :=
    Build_directed_set _ _ (is_directed_const z).

  (** * 1. Sections of a Scott open *)

  Lemma is_scott_open_section_fst (P : ScottOpen (X × Y)) (y : Y)
    : is_scott_open (fun x : X => P (x, y)).
  Proof.
    split.
    - intros x1 x2 p q.
      exact (scott_open_upper (scott_open_is_open P) (x := (x1, y)) (y := (x2, y)) p (q, reflexivity y)).
    - intros D HD.
      pose (D' := prod_directed_set D (const_ds y) : directed_set (dcpo_rel (X × Y))).
      assert (HD' : P (dcpo_lub D')).
      { refine (transport (fun z => P z) (prod_dcpo_lub' D (const_ds y))^ _).
        exact (scott_open_upper (scott_open_is_open P) (x := (dcpo_lub D, y))
                 (y := (dcpo_lub D, dcpo_lub (const_ds y))) HD
                 (reflexivity _, le_dcpo_lub (const_ds y) tt)). }
      refine (Trunc_rec _ (scott_open_inaccessible (scott_open_is_open P) D' HD')).
      intros [[i j] Pi]. exact (tr (i; Pi)).
  Qed.

  Definition section_fst_scott_open (P : ScottOpen (X × Y)) (y : Y) : ScottOpen X :=
    Build_ScottOpen _ (is_scott_open_section_fst P y).

  Lemma is_scott_open_section_snd (P : ScottOpen (X × Y)) (x : X)
    : is_scott_open (fun y : Y => P (x, y)).
  Proof.
    split.
    - intros y1 y2 p q.
      exact (scott_open_upper (scott_open_is_open P) (x := (x, y1)) (y := (x, y2)) p (reflexivity x, q)).
    - intros D HD.
      pose (D' := prod_directed_set (const_ds x) D : directed_set (dcpo_rel (X × Y))).
      assert (HD' : P (dcpo_lub D')).
      { refine (transport (fun z => P z) (prod_dcpo_lub' (const_ds x) D)^ _).
        exact (scott_open_upper (scott_open_is_open P) (x := (x, dcpo_lub D))
                 (y := (dcpo_lub (const_ds x), dcpo_lub D)) HD
                 (le_dcpo_lub (const_ds x) tt, reflexivity _)). }
      refine (Trunc_rec _ (scott_open_inaccessible (scott_open_is_open P) D' HD')).
      intros [[i j] Pj]. exact (tr (j; Pj)).
  Qed.

  Definition section_snd_scott_open (P : ScottOpen (X × Y)) (x : X) : ScottOpen Y :=
    Build_ScottOpen _ (is_scott_open_section_snd P x).

  (** * 2. Products of Scott opens *)

  Lemma is_scott_open_prod (P : ScottOpen X) (Q : ScottOpen Y)
    : is_scott_open (fun xy : X × Y => Build_HProp (P (fst xy) * Q (snd xy))).
  Proof.
    split.
    - intros [x1 y1] [x2 y2] [p q] [r s].
      exact (scott_open_upper (scott_open_is_open P) p r,
             scott_open_upper (scott_open_is_open Q) q s).
    - intros D [p q].
      destruct (transport (fun z => P (fst z) * Q (snd z)) (prod_dcpo_lub D) (p, q))
        as [p' q'].
      refine (Trunc_rec _ (scott_open_inaccessible (scott_open_is_open P)
                             (scm_image pr1_scm D) p')).
      intros [i Pi].
      refine (Trunc_rec _ (scott_open_inaccessible (scott_open_is_open Q)
                             (scm_image pr2_scm D) q')).
      intros [j Qj].
      refine (Trunc_rec _ (ds_upper D i j)). intros [k [u1 u2]].
      exact (tr (k; (scott_open_upper (scott_open_is_open P) Pi (fst u1),
                     scott_open_upper (scott_open_is_open Q) Qj (snd u2)))).
  Qed.

  Definition prod_scott_open (P : ScottOpen X) (Q : ScottOpen Y) : ScottOpen (X × Y) :=
    Build_ScottOpen _ (is_scott_open_prod P Q).

  Example prod_scott_open_pair (P : ScottOpen X) (Q : ScottOpen Y) (x : X) (y : Y)
    : prod_scott_open P Q (x, y) = Build_HProp (P x * Q y) := idpath.

End ProductScottOpen.
