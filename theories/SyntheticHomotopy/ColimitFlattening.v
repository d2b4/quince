(** The flattening lemma for colimits. For an equifibered dependent
    diagram [E] over [D], the cocone of SyntheticHomotopy/
    ColimitFlatteningFamily, from the diagram of the sigma types of [E]
    to the total space of the family [E'] over [Colimit D], is
    universal ([unicocone_cocone_E']), so the colimit of the sigma
    types is the total space ([flattening_lemma]).

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.Colimit_Flattening (lines 81–233); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Colimit_Flattening (lines
    81–233: cocone_extends, cocone_isretr, cocone_issect, unicocone_cocone_E',
    flattening_lemma); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 209
    upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram DDiagram Cocone Colimit
  ColimitFunctor ColimitFlatteningFamily.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * Flattening lemma: universality *)

(** Two coherences of transport, by path induction, for [cocone_issect]. *)

Local Definition moveL_transport_V_1_pV {X : Type} (P : X -> Type) {a b : X}
  (p : a = b) (y : P b)
  : moveL_transport_V P p (transport P p^ y) (transport P p (transport P p^ y)) 1
    = ap (transport P p^) (transport_pV P p y)^.
Proof.
  destruct p; reflexivity.
Qed.

Local Definition ap_exist_transport_pV {X : Type} (P : X -> Type) {a b : X}
  (p : a = b) (y : P b)
  : ap (fun z => (a; transport P p^ z) : sig P) (transport_pV P p y)
    = path_sigma' P 1 (transport_Vp P p (transport P p^ y)).
Proof.
  destruct p; reflexivity.
Qed.

Section Flattening.

  Context `{Univalence} {G : PreGraph} (D : Diagram G)
    (E : DDiagram D) `(Equifibered _ _ E).

  Local Notation E' := (ColimitFlatteningFamily.E' D E _).
  Local Notation cocone_E' := (ColimitFlatteningFamily.cocone_E' D E _).
  Local Notation transport_E'_V := (ColimitFlatteningFamily.transport_E'_V D E _).
  Local Notation transport_E'_V_E' := (ColimitFlatteningFamily.transport_E'_V_E' D E _).

  (** We directly prove that [cocone_E'] is universal. We break the proof into parts to slightly speed it up. *)

  Local Opaque path_sigma ap11.

  Local Definition cocone_extends Z: Cocone (diagram_sigma E) Z -> ((sig E') -> Z).
  Proof.
    intros [q qq]; cbn in *.
    intros [x y]; revert x y.
    srapply Colimit_ind; cbn.
    + intros i x y; exact (q i (x; y)).
    + intros i j g x; cbn.
      funext y.
      refine (transport_arrow_toconst _ _ _ @ _).
      refine (_ @ qq i j g (x; y)).
      cbn; f_ap.
      refine (path_sigma' _ 1 _); cbn.
      apply transport_E'_V.
  Defined. (* data: the inverse map; it computes on [colim] *)

  Local Definition cocone_isretr Z
    : cocone_postcompose cocone_E' o cocone_extends Z == idmap.
  Proof.
    intros [q qq].
    srapply path_cocone.
    + intros i x; reflexivity.
    + intros i j g [x y].
      rewrite concat_1p, concat_p1.
      cbn; rewrite ap_path_sigma.
      simpl.
      rewrite Colimit_ind_beta_colimp.
      rewrite ap10_path_forall.
      rewrite concat_pp_p, concat_V_pp.
      refine (_ @ concat_1p _).
      refine (concat_p_pp _ _ _ @ _).
      refine (_ @@ 1).
      match goal with |- ap _ ?X @ _ = _ => set (p := X) end.
      assert (r : transport_E'_V g x y = p^).
      { subst p.
        exact (moveL_transport_V_V E' _ _ _ _)^. }
      rewrite r; clear r.
      destruct p.
      reflexivity.
  Qed.

  Local Definition cocone_issect Z
    : cocone_extends Z o cocone_postcompose cocone_E' == idmap.
  Proof.
    intro f.
    funext [x y].
    revert x y.
    srapply Colimit_ind.
    + cbn; reflexivity.
    + intros i j g x; cbn.
      funext y.
      set (L := cocone_extends Z (cocone_postcompose cocone_E' f)).
      refine (transport_forall _ _ _ @ _).
      transport_paths (transport_paths_FlFr (f:=fun y0 => L (_; y0))).
      lhs napply concat_p1.
      lhs_V napply concat_1p.
      refine (_^ @@ 1).
      lhs rapply (transportD_is_transport E' (fun w => L w = f w)).
      transport_paths FlFr; apply equiv_p1_1q.
      rewrite ap_path_sigma.
      rewrite Colimit_ind_beta_colimp.
      rewrite ap10_path_forall.
      simpl.
      clear L.
      rewrite concat_pp_p, concat_V_pp.
      rewrite ap11_is_ap10_ap01.
      cbn.
      rewrite concat_1p.
      rewrite (ap_compose (fun y => (colim j ((D _f g) x); y)) f).
      rewrite (ap_compose (fun x0 : exists x0 : D j, E (j; x0)
        => (colim j (pr1 x0); pr2 x0)) f).
      rewrite <- ! (ap_pp f).
      apply (ap (ap f)).
      symmetry.
      refine (_ @ concat_pp_p _ _ _).
      match goal with |- _ = (ap ?ff ?pp1 @ ?pp2) @ ?pp3
        => set (p1 := pp1) end.
      assert (p1eq : p1 = ap (transport E' (colimp i j g x)^)
        (transport_pV E' (colimp i j g x) y)^)
        by (subst p1; exact (moveL_transport_V_1_pV E' (colimp i j g x) y)).
      rewrite p1eq; clear p1eq p1.
      rewrite <- ap_compose; cbn.
      rewrite (ap_path_sigma (fun x => E (j; x))
        (fun x y => (colim j x; y))).
      cbn; rewrite !concat_p1, concat_pp_p, ap_V.
      apply moveL_Vp.
      match goal with |- ?pp1 @ _ = ?pp2 @ _
        => set (p1 := pp1);
          change pp2 with (path_sigma' E' 1
                            (transport_E'_V g x
                               (transport E' (colimp i j g x) (transport E' (colimp i j g x)^ y)))) end.
      assert (p1eq : p1 = path_sigma' E' 1 (transport_Vp _ _ _))
        by (subst p1; exact (ap_exist_transport_pV E' (colimp i j g x) y)).
      rewrite p1eq; clear p1eq p1.
      rewrite <- !path_sigma_pp_pp'; f_ap.
      rewrite concat_p1, concat_pp_p.
      refine (1 @@ _).
      apply moveL_Mp.
      rewrite <- ap_V, <- ap_pp.
      srefine (_ @ _).
      - refine (ap (transport E' (colimp i j g x)) _).
        refine ((transport_E'_V _ _ _)^ @ _).
        exact (ap _ (transport_pV _ _ _)).
      - f_ap.
        refine (1 @@ _).
        apply transport_VpV.
      - set (e := transport E' (colimp i j g x)
          (transport E' (colimp i j g x)^ y)).
        rewrite ap_pp, <- ap_compose.
        refine (_ @ (transport_E'_V_E' _ _ _)^).
        refine (1 @@ _).
        subst e.
        refine (_ @ (transport_pVp _ _ _)^).
        rewrite ap_compose.
        f_ap; symmetry.
        apply transport_VpV.
  Qed.

  #[export] Instance unicocone_cocone_E' : UniversalCocone cocone_E'.
  Proof.
    srapply Build_UniversalCocone.
    intro Z; srapply isequiv_adjointify.
    - exact (cocone_extends Z).
    - exact (cocone_isretr Z).
    - exact (cocone_issect Z).
  Defined. (* data: an instance of IsEquiv, whose inverse is [cocone_extends] *)

  (** The flattening lemma follows by colimit uniqueness. *)

  Definition flattening_lemma : Colimit (diagram_sigma E) <~> sig E'.
  Proof.
    srapply colimit_unicity.
    3: apply iscolimit_colimit.
    rapply Build_IsColimit.
    exact unicocone_cocone_E'.
  Defined. (* data: an equivalence; its map is computed with *)

End Flattening.

(** The flattening equivalence sends the colimit's point at [(x; y)] to [(colim i x; y)]. *)
Example flattening_lemma_colim `{Univalence} {G : PreGraph} (D : Diagram G)
  (E : DDiagram D) `{Equifibered _ _ E} (i : G) (x : D i) (y : E (i; x))
  : flattening_lemma D E _ (colim (D := diagram_sigma E) i (x; y)) = (colim i x; y)
  := idpath.
