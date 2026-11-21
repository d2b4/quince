(** Equalizers of DCPOs: the elements on which two Scott-continuous
    maps agree form a sub-DCPO with the expected universal property,
    and likewise for strict maps of pointed DCPOs.

    Translated from UniMath.OrderTheory.DCPOs.Examples.Equalizers
    (Niels van der Weide) into the Coq-HoTT foundation.  Upstream
    builds the suprema by hand on the equalizer poset
    [Equalizer_order]; here the equalizer is
    the sub-DCPO of SubDCPO.v on the predicate [f x = g x], so only
    closure under suprema and the universal property remain.

    Contents:
    1. Equalizers [equalizer_dcpo] and their universal property
    2. Equalizers of pointed DCPOs [equalizer_pdcpo]

    Layer: OrderTheory.

    Provenance: UniMath; module UniMath.OrderTheory.DCPOs.Examples.Equalizers;
    commit 5ed6c6b707c5e5841f62a77c2d46d6103e1f1d94; 216 upstream lines;
    reproved.

    License: UniMath license (MIT-style); the notice is kept verbatim in
    docs/sources/licenses/UniMath.md. *)

From HoTT Require Import Basics Types.
From Quince.OrderTheory Require Import
  DirectedSets DCPOs ScottContinuous ScottContinuousMaps SubDCPO.

Local Open Scope dcpo_scope.

(** * 1. Equalizers *)

Section Equalizer.

  Context `{Funext} {X Y : DCPO} (f g : ScottContinuousMap X Y).

  Definition is_equalized : X -> HProp := fun x => Build_HProp (f x = g x).

  Lemma lub_equalized (D : DirectedSet (dcpo_rel X))
      (HD : forall i, f (ds_map D i) = g (ds_map D i))
    : f (dcpo_lub D) = g (dcpo_lub D).
  Proof.
    rewrite 2 scm_on_lub.
    apply (dcpo_antisymm Y).
    - apply dcpo_lub_le. intro i.
      exact (transport (fun y => y ⊑ _) (HD i)^ (le_dcpo_lub (scm_image g D) i)).
    - apply dcpo_lub_le. intro i.
      exact (transport (fun y => y ⊑ _) (HD i) (le_dcpo_lub (scm_image f D) i)).
  Qed.

  Definition equalizer_dcpo : DCPO :=
    sub_dcpo X is_equalized (fun D HD => lub_equalized D HD).

  Definition equalizer_pr1_scm : ScottContinuousMap equalizer_dcpo X :=
    pr1_sub_scm X is_equalized (fun D HD => lub_equalized D HD).

  Lemma equalizer_pr1_eq (x : equalizer_dcpo)
    : f (equalizer_pr1_scm x) = g (equalizer_pr1_scm x).
  Proof.
    exact x.2.
  Qed.

  (** The universal property: a map into X equalizing f and g factors
      through the equalizer. *)
  Lemma equalizer_map_is_scott_continuous {W : DCPO}
      (h : ScottContinuousMap W X) (p : forall w, f (h w) = g (h w))
    : is_scott_continuous (fun w : W => ((h w; p w) : equalizer_dcpo)).
  Proof.
    apply (is_scott_continuous_chosen_lub
             (fun w : W => ((h w; p w) : equalizer_dcpo))
             (fun a b q => scm_monotone h q)).
    intro D. apply path_sigma_hprop. cbn.
    refine (scm_on_lub h D @ dcpo_lub_eq_cofinal _ _).
    - intro i. exists i. reflexivity.
    - intro i. exists i. reflexivity.
  Qed.

  Definition equalizer_map_scm {W : DCPO}
      (h : ScottContinuousMap W X) (p : forall w, f (h w) = g (h w))
    : ScottContinuousMap W equalizer_dcpo :=
    Build_ScottContinuousMap _ (equalizer_map_is_scott_continuous h p).

  Example equalizer_map_pr1 {W : DCPO}
      (h : ScottContinuousMap W X) (p : forall w, f (h w) = g (h w))
    : equalizer_map_scm h p · equalizer_pr1_scm = h.
  Proof.
    apply path_scm. intro w. reflexivity.
  Qed.

End Equalizer.

(** * 2. Equalizers of pointed DCPOs *)

Section PointedEqualizer.

  Context `{Funext} {X Y : PointedDCPO} (f g : StrictScottContinuousMap X Y).

  Definition equalizer_pdcpo : PointedDCPO :=
    Build_PointedDCPO (equalizer_dcpo f g)
      (pdcpo_bottom X; sscm_on_bot f @ (sscm_on_bot g)^)
      (fun x => pdcpo_is_bottom X x.1).

  Definition equalizer_pr1_sscm : StrictScottContinuousMap equalizer_pdcpo X :=
    Build_StrictScottContinuousMap (equalizer_pr1_scm f g : equalizer_pdcpo -> X)
      (scm_is_scott_continuous (equalizer_pr1_scm f g), idpath).

  Definition equalizer_map_sscm {W : PointedDCPO}
      (h : StrictScottContinuousMap W X) (p : forall w, f (h w) = g (h w))
    : StrictScottContinuousMap W equalizer_pdcpo.
  Proof.
    refine (Build_StrictScottContinuousMap
              (equalizer_map_scm f g h p : W -> equalizer_pdcpo)
              (scm_is_scott_continuous (equalizer_map_scm f g h p), _)).
    apply path_sigma_hprop. exact (sscm_on_bot h).
  Defined. (* data: its value is computed with *)

End PointedEqualizer.
