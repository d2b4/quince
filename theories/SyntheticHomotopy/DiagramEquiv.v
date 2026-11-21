(** Equivalences of diagrams of types: maps of diagrams whose components
    are equivalences. An equivalence is invertible as a map of diagrams
    ([diagram_equiv_inv], [diagram_inv_is_section],
    [diagram_inv_is_retraction]), and the equivalences form an
    equivalence relation, written [D1 ~d~ D2].

    Adapted from Coq-HoTT (commit fd312335), module Diagrams.Diagram,
    lines 140–213 (from [diagram_equiv] to the notation); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    Combinatorics/Graph's [PreGraph].

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Diagrams.Diagram (lines 140–213:
    diagram_equiv, diagram_equiv_inv, diagram_inv_is_section,
    diagram_inv_is_retraction, the equivalence-relation instances); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 213 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Diagrams.CommutativeSquares.
From Quince.Combinatorics Require Import Graph.
From Quince.SyntheticHomotopy Require Import Diagram.

Local Open Scope path_scope.
Local Open Scope diagram_scope.

Section DiagramEquiv.
  Context `{Funext} {G : PreGraph}.

  (** An equivalence of diagram is a diagram map whose functions are equivalences. *)

  Record diagram_equiv (D1 D2: Diagram G) :=
    { diag_equiv_map :> DiagramMap D1 D2;
      diag_equiv_isequiv : forall i, IsEquiv (diag_equiv_map i) }.

  Global Arguments diag_equiv_map [D1 D2] e : rename.
  Global Arguments diag_equiv_isequiv [D1 D2] e i : rename.
  Global Arguments Build_diagram_equiv [D1 D2] m H : rename.

  (** Inverse, section and retraction of equivalences of diagrams. *)

  Lemma diagram_equiv_inv {D1 D2 : Diagram G} (w : diagram_equiv D1 D2)
    : DiagramMap D2 D1.
  Proof.
    apply (Build_DiagramMap
             (fun i => (Build_Equiv _ _ _ (diag_equiv_isequiv w i))^-1)).
    intros i j f.
    apply (@comm_square_inverse _ _ _ _ _ _
                                (Build_Equiv _ _ _ (diag_equiv_isequiv w i))
                                (Build_Equiv _ _ _ (diag_equiv_isequiv w j))).
    intros x; apply DiagramMap_comm.
  Defined. (* data: a diagram map; its components are computed with *)

  Lemma diagram_inv_is_section {D1 D2 : Diagram G}
        (w : diagram_equiv D1 D2)
    : diagram_comp w (diagram_equiv_inv w) = diagram_idmap D2.
  Proof.
    destruct w as [[w_obj w_comm] is_eq_w]. simpl in *.
    set (we i := Build_Equiv _ _ _ (is_eq_w i)).
    apply path_DiagramMap.
    exists (fun i => eisretr (we i)).
    simpl.
    intros i j f x.
    rhs napply concat_p1.
    exact (comm_square_inverse_is_retr (we i) (we j) _ x).
  Qed.

  Lemma diagram_inv_is_retraction {D1 D2 : Diagram G}
        (w : diagram_equiv D1 D2)
    : diagram_comp (diagram_equiv_inv w) w = diagram_idmap D1.
  Proof.
    destruct w as [[w_obj w_comm] is_eq_w]. simpl in *.
    set (we i := Build_Equiv _ _ _ (is_eq_w i)).
    apply path_DiagramMap.
    exists (fun i => eissect (we i)).
    simpl.
    intros i j f x.
    rhs napply concat_p1.
    exact (comm_square_inverse_is_sect (we i) (we j) _ x).
  Qed.

  (** The equivalence of diagram is an equivalence relation. *)
  (** Those instances allows to use the tactics reflexivity, symmetry and transitivity. *)
  #[export] Instance reflexive_diagram_equiv : Reflexive diagram_equiv | 1
    := fun D => Build_diagram_equiv (diagram_idmap D) _.

  #[export] Instance symmetric_diagram_equiv : Symmetric diagram_equiv | 1
    := fun D1 D2 m => Build_diagram_equiv (diagram_equiv_inv m) _.

  #[export] Instance transitive_diagram_equiv : Transitive diagram_equiv | 1.
  Proof.
    intros D1 D2 D3 m1 m2.
    napply (Build_diagram_equiv (diagram_comp m2 m1)).
    intros i.
    simpl.
    apply isequiv_compose; [apply m1 | apply m2].
  Defined. (* data: the composite equivalence *)
End DiagramEquiv.

Notation "D1 ~d~ D2" := (diagram_equiv D1 D2) : diagram_scope.

(** The identity equivalence is the identity map. *)
Example reflexive_diagram_equiv_obj `{Funext} {G : PreGraph} (D : Diagram G)
  (i : G) (x : D i)
  : reflexive_diagram_equiv D i x = x
  := idpath.
