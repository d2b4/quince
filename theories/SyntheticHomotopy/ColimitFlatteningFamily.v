(** The family over a colimit of an equifibered dependent diagram. A
    dependent diagram [E] over [D] whose functions along the edges are
    equivalences defines, by univalence and recursion on the colimit, a
    type family [E'] over [Colimit D], with [E (i; x)] over [colim i x]
    and the equivalence along [g] as transport over [colimp i j g x]
    ([transport_E']). The pairs of a point of the colimit and a point
    of [E'] over it receive a cocone under the diagram of the sigma
    types of [E] ([cocone_E']); SyntheticHomotopy/ColimitFlattening
    proves it universal, the flattening lemma.

    Adapted from Coq-HoTT (commit fd312335), module
    Colimits.Colimit_Flattening (lines 1–79); the Coq-HoTT contributors.
    The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    SyntheticHomotopy/DDiagram's dependent diagrams.

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Colimits.Colimit_Flattening (lines 1–79:
    E', transport_E', transport_E'_V, transport_E'_V_E', cocone_E'); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 209 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram DDiagram Cocone Colimit.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * Flattening lemma: the family *)

(** This file and SyntheticHomotopy/ColimitFlattening prove the flattening lemma for colimits. This lemma describes the type [sig E'] when [E' : colimit D -> Type] is a type family defined by recursion on a colimit. The flattening lemma in the case of coequalizers is presented in section 6.12 of the HoTT book and is in the kernel's Colimits/Coeq. *)

Section Flattening.
  Context `{Univalence} {G : PreGraph} (D : Diagram G)
    (E : DDiagram D) `(Equifibered _ _ E).

  Let E_f {i j : G} (g : edge G i j) (x : D i) : E (i; x) -> E (j; (D _f g) x)
      := @arr _ E (i; x) (j; D _f g x) (g; 1).

  (** Now, given an equifibered diagram and using univalence, one can define a type family [E' : colimit D -> Type] by recursion on the colimit. *)

  Definition E' : Colimit D -> Type.
  Proof.
    apply Colimit_rec. simple refine (Build_Cocone _ _).
    - exact (fun i x => E (i; x)).
    - intros i j g x; cbn.
      symmetry.
      exact (path_universe (E_f _ _)).
  Defined. (* data: a type family; its fibres over [colim] are computed with *)

  (** ** Helper lemmas *)

  Definition transport_E' {i j : G} (g : edge G i j)  (x : D i) (y : E (i; x))
    : transport E' (colimp i j g x) (E_f g x y) = y.
  Proof.
    refine (transport_idmap_ap _ _ _ @ _).
    srefine (transport2 idmap _ _ @ _).
    2: apply Colimit_rec_beta_colimp; cbn.
    apply (moveR_transport_V idmap).
    symmetry; apply transport_path_universe.
  Qed.

  Definition transport_E'_V {i j : G} (g : edge G i j)  (x : D i) (y : E (i; x))
    : transport E' (colimp i j g x)^ y = E_f g x y.
  Proof.
    apply moveR_transport_V.
    symmetry.
    apply transport_E'.
  Defined. (* computes: [transport_E'_V_E'] and [cocone_isretr] unfold it *)

  Definition transport_E'_V_E' {i j : G} (g : edge G i j)  (x : D i) (y : E (i; x))
    : transport_E' g x y
      = ap (transport E' (colimp i j g x)) (transport_E'_V g x y)^
        @ transport_pV E' (colimp i j g x) y.
  Proof.
    rewrite moveR_transport_V_V, inv_V.
    symmetry; apply ap_transport_transport_pV.
  Qed.

  (** ** Main result *)

  (** We define the cocone over the sigma diagram to [sig E']. *)

  Definition cocone_E' : Cocone (diagram_sigma E) (sig E').
  Proof.
    srapply Build_Cocone; cbn.
    - intros i w.
      exists (colim i w.1); cbn.
      exact w.2.
    - intros i j g x; cbn.
      srapply path_sigma'.
      + apply colimp.
      + apply transport_E'.
  Defined. (* data: a cocone; its legs are computed with *)

End Flattening.

(** The fibre of [E'] over [colim i x] is [E (i; x)]. *)
Example E'_colim `{Univalence} {G : PreGraph} (D : Diagram G) (E : DDiagram D)
  `{Equifibered _ _ E} (i : G) (x : D i)
  : E' D E _ (colim i x) = E (i; x)
  := idpath.

(** The cocone sends [(x; y)] at [i] to the pair of [colim i x] and [y]. *)
Example cocone_E'_legs `{Univalence} {G : PreGraph} (D : Diagram G) (E : DDiagram D)
  `{Equifibered _ _ E} (i : G) (x : D i) (y : E (i; x))
  : cocone_E' D E _ i (x; y) = (colim i x; y)
  := idpath.
