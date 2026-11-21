(** Colimits of sigma and product diagrams. For a family of diagrams
    [D y] over [y : Y], the diagram of the sigma types [{y : Y & D y i}]
    has as a colimit the sigma of colimits [Q y] of the [D y]
    ([iscolimit_sigma]); maps and equivalences of the families give maps
    and equivalences of the sigma diagrams. For a constant family this
    is the product: [A * Q] is a colimit of the diagram of the products
    [A * D i] ([iscolimit_prod]).

    Adapted from Coq-HoTT (commit fd312335), modules
    Colimits.Colimit_Sigma and Colimits.Colimit_Prod; the Coq-HoTT
    contributors. The modules are outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so they are re-proved here, over
    Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Colimit_Sigma; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 127 upstream lines; adapted.

    Provenance: Coq-HoTT; module HoTT.Colimits.Colimit_Prod; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 38 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv Cocone CoconeFunctor
  Colimit ColimitFunctor.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * Colimit of the dependent sum of a family of diagrams *)

(** Given a family of diagrams [D y], and a colimit [Q y] of each diagram, one can consider the diagram of the sigmas of the types of the [D y]s. Then, a colimit of such a diagram is the sigma of the [Q y]s. *)

Section ColimitSigma.

  Context `{Funext} {G : PreGraph} {Y : Type} (D : Y -> Diagram G).

  (** The diagram of the sigmas. *)

  Definition sigma_diagram : Diagram G.
  Proof.
    srapply Build_Diagram.
    - exact (fun i => {y: Y & D y i}).
    - simpl; intros i j g x.
      exact (x.1; D x.1 _f g x.2).
  Defined. (* data: a diagram; its maps are computed with *)

  (** The embedding, for a particular [y], of [D(y)] in the sigma diagram. *)

  Definition sigma_diagram_map (y: Y) : DiagramMap (D y) sigma_diagram.
  Proof.
    srapply Build_DiagramMap.
    1: exact (fun i x => (y; x)).
    reflexivity.
  Defined. (* data: a diagram map; its components are computed with *)

  Context {Q : Y -> Type}.

  (** The sigma of a family of cocones. *)

  Definition sigma_cocone (C : forall y, Cocone (D y) (Q y))
    : Cocone sigma_diagram (sig Q).
  Proof.
    srapply Build_Cocone; simpl; intros i x.
    1: exact (x.1; legs (C x.1) i x.2).
    simpl; intros g x'.
    srapply path_sigma'.
    1: reflexivity.
    apply legs_comm.
  Defined. (* data: a cocone; its legs are computed with *)

  (** A path of cocones carries the commutation of the first to that of the second. *)

  Local Definition legs_comm_path_cocone {D' : Diagram G} {X : Type} {C1 C2 : Cocone D' X}
    (p : C1 = C2) (i j : G) (g : edge G i j) (x : D' i)
    : legs_comm C1 i j g x @ ap10 (apD10 (ap legs p) i) x
      = ap10 (apD10 (ap legs p) j) (D' _f g x) @ legs_comm C2 i j g x.
  Proof.
    destruct p.
    apply concat_p1_1p.
  Qed.

  (** The map out of [sig Q] a cocone over the sigma diagram induces, fibrewise. *)

  Local Definition sigma_cocone_inv (HQ : forall y, IsColimit (D y) (Q y))
    {X : Type} (CX : Cocone sigma_diagram X) : sig Q -> X
    := fun x => cocone_postcompose_inv (HQ x.1)
      (cocone_precompose (sigma_diagram_map x.1) CX) x.2.

  Local Definition sigma_cocone_inv_eisretr (HQ : forall y, IsColimit (D y) (Q y))
    {X : Type} (CX : Cocone sigma_diagram X)
    : cocone_postcompose (sigma_cocone (fun y => HQ y)) (sigma_cocone_inv HQ CX) = CX.
  Proof.
    pose (CXy := fun y => cocone_precompose (sigma_diagram_map y) CX).
    srapply path_cocone; simpl.
    - intros i x.
      exact (ap10 (apD10 (ap legs (eisretr
        (cocone_postcompose (HQ x.1)) (CXy _))) i) x.2).
    - intros i j g [y x]; simpl.
      rewrite (ap_path_sigma_1p
        (fun x01 x02 => cocone_postcompose_inv (HQ x01) (CXy x01) x02)).
      exact (legs_comm_path_cocone (C1 := cocone_postcompose (HQ y) _)
        (eisretr (cocone_postcompose (HQ y)) (CXy y)) i j g x
        @ whiskerL _ (concat_1p _)).
  Qed.

  Local Definition sigma_cocone_inv_eissect (HQ : forall y, IsColimit (D y) (Q y))
    {X : Type} (f : sig Q -> X)
    : sigma_cocone_inv HQ (cocone_postcompose (sigma_cocone (fun y => HQ y)) f) = f.
  Proof.
    apply path_forall; intros [y x]; simpl.
    unfold sigma_cocone_inv; simpl.
    rewrite <- cocone_precompose_postcompose.
    srapply (apD10 (g := fun x => f (y; x)) _ x).
    snapply equiv_moveR_equiv_V.
    srapply path_cocone.
    1: reflexivity.
    intros i j g x'; simpl.
    hott_simpl.
    exact (ap_compose _ _ _)^.
  Qed.

  (** The main result: [sig Q] is a colimit of the diagram of sigma types. *)

  Definition iscolimit_sigma (HQ : forall y, IsColimit (D y) (Q y))
  : IsColimit sigma_diagram (sig Q).
  Proof.
    srapply (Build_IsColimit (sigma_cocone (fun y => HQ y))).
    srapply Build_UniversalCocone.
    intros X; srapply isequiv_adjointify.
    - exact (sigma_cocone_inv HQ).
    - exact (sigma_cocone_inv_eisretr HQ).
    - exact (sigma_cocone_inv_eissect HQ).
  Defined. (* data: a colimit, whose inverse map is [sigma_cocone_inv] *)

End ColimitSigma.

(** ** Sigma diagrams and diagram maps / equivalences *)

Section SigmaDiagram.

  Context {G : PreGraph} {Y : Type} (D1 D2 : Y -> Diagram G).

  Definition sigma_diagram_functor (m : forall y, DiagramMap (D1 y) (D2 y))
  : DiagramMap (sigma_diagram D1) (sigma_diagram D2).
  Proof.
    srapply Build_DiagramMap.
    - intros i.
      srapply (functor_sigma idmap _).
      intros y; apply m.
    - intros i j g x; simpl in *.
    srapply path_sigma'.
    1: reflexivity.
    simpl.
    apply (DiagramMap_comm (m x.1)).
  Defined. (* data: a diagram map; its components are computed with *)

  Definition sigma_diag_functor_equiv (m : forall y, (D1 y) ~d~ (D2 y))
    : (sigma_diagram D1) ~d~ (sigma_diagram D2).
  Proof.
    srapply (Build_diagram_equiv (sigma_diagram_functor m)).
    intros i.
    srapply isequiv_functor_sigma.
    intros y; apply m.
  Defined. (* data: an equivalence of diagrams; its map is computed with *)

End SigmaDiagram.

(** * Colimit of product by a constant type *)

(** Given a diagram [D], one of his colimits [Q] and a type [A], one can consider the diagram of the products of the types of [D] and [A]. Then, a colimit of such a diagram is [A * Q]. *)

(** This is the constant case of the sigma diagram above, and we reuse its results. *)

Section ColimitProd.

  Context `{Funext} {G : PreGraph} (D : Diagram G) (A : Type).

  Definition prod_diagram : Diagram G.
  Proof.
    srapply Build_Diagram.
    - exact (fun i => A * (D i)).
    - simpl; intros i j f x.
      exact (fst x, D _f f (snd x)).
  Defined. (* data: a diagram; its maps are computed with *)

  Definition diagram_equiv_prod_sigma
    : sigma_diagram (fun _ : A => D) ~d~ prod_diagram.
  Proof.
    unshelve econstructor.
    - srapply Build_DiagramMap; cbn.
      + intro i; apply equiv_sigma_prod0.
      + reflexivity.
    - intro i; cbn.
      apply equiv_sigma_prod0.
  Defined. (* data: an equivalence of diagrams; its map is computed with *)

  Definition iscolimit_prod {Q : Type} (HQ : IsColimit D Q)
  : IsColimit prod_diagram (A * Q).
  Proof.
    eapply iscolimit_postcompose_equiv.
    - apply equiv_sigma_prod0.
    - eapply iscolimit_precompose_equiv.
      + symmetry; exact diagram_equiv_prod_sigma.
      + by apply iscolimit_sigma.
  Defined. (* data: a colimit; its cocone is computed with *)

End ColimitProd.

(** The sigma cocone sends [(y; x)] to the leg of the [y]-th cocone at [x]. *)
Example sigma_cocone_legs {G : PreGraph} {Y : Type} {D : Y -> Diagram G} {Q : Y -> Type}
  (C : forall y, Cocone (D y) (Q y)) (i : G) (y : Y) (x : D y i)
  : sigma_cocone D C i (y; x) = (y; C y i x)
  := idpath.

(** The product diagram's maps act on the second factor. *)
Example prod_diagram_arr `{Funext} {G : PreGraph} (D : Diagram G) (A : Type)
  {i j : G} (g : edge G i j) (a : A) (x : D i)
  : (prod_diagram D A) _f g (a, x) = (a, D _f g x)
  := idpath.
