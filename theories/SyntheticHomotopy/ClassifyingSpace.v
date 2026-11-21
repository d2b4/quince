(** The classifying space [B G] of a group [G]: a pointed connected
    1-type whose loops are the elements of [G]. Coq-HoTT declares it as
    a higher inductive type, with a base point [bbase], a loop
    [bloop g] for each element and a 2-cell
    [bloop (g h) = bloop g @ bloop h] for each pair, through a private
    inductive and axioms, which a library above the kernel line cannot
    declare. Here it is built from the kernel's higher inductive types:
    the graph quotient of the unit type by [G] is a wedge of circles,
    one for each element; for each pair [(g, h)] a disc is attached
    along the loop [bloop g @ bloop h @ (bloop (g h))^] by a pushout
    over the circle; and the result is truncated at level 1. The
    eliminators are then derived: into 1-types, from a point, a loop
    for each element and the 2-cells, computing on [bloop]; into
    families of sets; and into families of propositions. [B G] is
    0-connected, and [bloop] takes the unit to the constant loop and
    inverses to reversed loops.

    Re-proved from Coq-HoTT Homotopy.ClassifyingSpace.Core
    ([ClassifyingSpace], [bbase], [bloop], [bloop_pp],
    [ClassifyingSpace_rec], [ClassifyingSpace_rec_beta_bloop],
    [ClassifyingSpace_ind_hset], [ClassifyingSpace_ind_hprop],
    [isconnected_classifyingspace], [pClassifyingSpace], [bloop_id],
    [bloop_inv]) onto Quince's [Group]; the construction from the
    kernel's graph quotients, pushouts, circle and truncations is
    original, where upstream declares the higher inductive type. Here
    [bloop_pp] and the eliminators' 2-cells run the other way,
    [bloop g @ bloop h = bloop (g h)].

    Contents:
    1. The construction
    2. The point, the loops and the 2-cells
    3. Eliminators
    4. Connectedness and the laws of [bloop]

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ClassifyingSpace.Core
    (ClassifyingSpace, bbase, bloop, bloop_pp, ClassifyingSpace_rec,
    ClassifyingSpace_rec_beta_bloop, ClassifyingSpace_ind_hset,
    ClassifyingSpace_ind_hprop, isconnected_classifyingspace,
    pClassifyingSpace, bloop_id, bloop_inv); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 773 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From HoTT Require Import Colimits.Pushout Colimits.GraphQuotient Spaces.Circle.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.

Local Open Scope pointed_scope.

(** * 1. The construction *)

Section Construction.

  Context (G : Group).

  Local Notation "g * h" := (group_op G g h).

  (** The 1-skeleton: one point and a loop for each element. *)
  Definition bg_skeleton : Type := GraphQuotient (fun _ _ : Unit => group_carrier G).

  Definition bg_skeleton_base : bg_skeleton := gq tt.

  Definition bg_skeleton_loop (g : G) : bg_skeleton_base = bg_skeleton_base
    := @gqglue _ (fun _ _ : Unit => group_carrier G) tt tt g.

  (** The boundary of the 2-cell of a pair [(g, h)]. *)
  Definition bg_boundary (gh : G * G) : Circle -> bg_skeleton
    := Circle_rec _ bg_skeleton_base
         (bg_skeleton_loop (fst gh) @ bg_skeleton_loop (snd gh)
          @ (bg_skeleton_loop (fst gh * snd gh))^).

  Example bg_boundary_base (gh : G * G) : bg_boundary gh base = bg_skeleton_base
    := idpath.

  (** The 2-skeleton: a disc, the cone on the circle, for each pair. *)
  Definition bg_cells : Type
    := Pushout (fun x : (G * G) * Circle => bg_boundary (fst x) (snd x))
               (fun x : (G * G) * Circle => fst x).

  Definition ClassifyingSpace : Type := Tr 1 bg_cells.

End Construction.

(** * 2. The point, the loops and the 2-cells *)

Section Cells.

  Context {G : Group}.

  Local Notation "g * h" := (group_op G g h).

  Definition bbase : ClassifyingSpace G := tr (pushl (bg_skeleton_base G)).

  Definition bloop (g : G) : bbase = bbase
    := ap (fun x => tr (pushl x)) (bg_skeleton_loop G g).

  (** The 2-cell of [(g, h)]: the boundary loop, composed into [B G], is
      homotopic to a constant map, so it is trivial. *)
  Definition bloop_pp (g h : G) : bloop g @ bloop h = bloop (g * h).
  Proof.
    pose (K := fun y : Circle =>
                 ap (fun w => tr w : ClassifyingSpace G) (pglue (f := fun x : (G * G) * Circle => bg_boundary G (fst x) (snd x))
                              (g := fun x : (G * G) * Circle => fst x) ((g, h), y))).
    assert (q : ap (fun y => tr (pushl (bg_boundary G (g, h) y)) : ClassifyingSpace G) loop
                = 1).
    { apply (cancelR _ _ (K base)).
      refine (concat_Ap K loop @ _).
      refine (ap (concat (K base)) (ap_const loop _) @ _).
      exact (concat_p1 _ @ (concat_1p _)^). }
    assert (r : (bloop g @ bloop h) @ (bloop (g * h))^ = 1).
    { refine (_ @ q).
      refine (_ @ (ap_compose (bg_boundary G (g, h)) (fun x => tr (pushl x)) loop)^).
      refine (_ @ (ap _ (Circle_rec_beta_loop _ _ _))^).
      unfold bloop. refine (_ @ (ap_pp _ _ _)^).
      refine (_ @ ap (concat _) (ap_V _ _)^).
      exact (ap (fun r => r @ _) (ap_pp _ _ _)^). }
    exact (moveL_1M _ _ r).
  Qed.

End Cells.

Arguments bg_skeleton_base {G}.
Arguments bg_skeleton_loop {G} g.

Definition pClassifyingSpace (G : Group) : pType
  := Build_pType (ClassifyingSpace G) bbase.

Example pClassifyingSpace_point (G : Group) : point (pClassifyingSpace G) = bbase
  := idpath.

(** * 3. Eliminators *)

Section Eliminators.

  Context {G : Group}.

  Local Notation "g * h" := (group_op G g h).

  (** Into a 1-type: a point, a loop for each element and the 2-cells. *)
  Section Rec.

    Context (P : Type) `{IsTrunc 1 P} (b : P) (l : G -> b = b)
      (p : forall g h : G, l g @ l h = l (g * h)).

    Definition bg_skeleton_rec : bg_skeleton G -> P
      := GraphQuotient_rec (fun _ => b) (fun _ _ g => l g).

    Example bg_skeleton_rec_base : bg_skeleton_rec bg_skeleton_base = b := idpath.

    Definition bg_skeleton_rec_beta (g : G)
      : ap bg_skeleton_rec (bg_skeleton_loop g) = l g
      := GraphQuotient_rec_beta_gqglue _ _ _ _ _.

    Definition bg_cell_rec (gh : G * G) (y : Circle)
      : bg_skeleton_rec (bg_boundary G gh y) = b.
    Proof.
      revert y. snapply Circle_ind.
      - reflexivity.
      - refine (transport_paths_Fl (f := fun y => bg_skeleton_rec (bg_boundary G gh y))
                  loop 1 @ concat_p1 _ @ _).
        refine (ap inverse (y := idpath b) _).
        refine (ap_compose (bg_boundary G gh) bg_skeleton_rec loop @ _).
        refine (ap _ (Circle_rec_beta_loop _ _ _) @ _).
        refine (ap_pp _ _ _ @ ap011 concat (ap_pp _ _ _) (ap_V _ _) @ _).
        rewrite !bg_skeleton_rec_beta.
        refine (whiskerR (p (fst gh) (snd gh)) _ @ _).
        apply concat_pV.
    Qed.

    Definition ClassifyingSpace_rec : ClassifyingSpace G -> P
      := Trunc_rec (Pushout_rec P bg_skeleton_rec (fun _ => b)
                      (fun x => bg_cell_rec (fst x) (snd x))).

    Example ClassifyingSpace_rec_bbase : ClassifyingSpace_rec bbase = b := idpath.

    Definition ClassifyingSpace_rec_beta_bloop (g : G)
      : ap ClassifyingSpace_rec (bloop g) = l g.
    Proof.
      unfold bloop. refine ((ap_compose _ ClassifyingSpace_rec _)^ @ _).
      apply bg_skeleton_rec_beta.
    Qed.

  End Rec.

  (** Into a family of sets: a point and, over each loop, a path. *)
  Definition ClassifyingSpace_ind_hset (P : ClassifyingSpace G -> Type)
    `{forall x, IsHSet (P x)} (b : P bbase)
    (l : forall g : G, transport P (bloop g) b = b)
    : forall x, P x.
  Proof.
    snapply Trunc_ind; [exact _ |].
    snapply Pushout_ind.
    - snapply GraphQuotient_ind.
      + intros []. exact b.
      + intros [] [] g.
        exact (transport_compose P (fun x => tr (pushl x)) _ _ @ l g).
    - intro gh. exact (transport (fun w => P (tr w)) (pglue (gh, base)) b).
    - intros [gh y]. revert y. snapply Circle_ind.
      + reflexivity.
      + apply path_ishprop.
  Defined. (* data: a section, computing on bbase *)

  Example ClassifyingSpace_ind_hset_bbase (P : ClassifyingSpace G -> Type)
    `{forall x, IsHSet (P x)} (b : P bbase)
    (l : forall g : G, transport P (bloop g) b = b)
    : ClassifyingSpace_ind_hset P b l bbase = b
    := idpath.

  (** Into a family of propositions: a point. *)
  Definition ClassifyingSpace_ind_hprop (P : ClassifyingSpace G -> Type)
    `{forall x, IsHProp (P x)} (b : P bbase)
    : forall x, P x
    := ClassifyingSpace_ind_hset P b (fun _ => path_ishprop _ _).

End Eliminators.

Example ClassifyingSpace_ind_hprop_bbase {G : Group} (P : ClassifyingSpace G -> Type)
  `{forall x, IsHProp (P x)} (b : P bbase)
  : ClassifyingSpace_ind_hprop P b bbase = b
  := idpath.

(** * 4. Connectedness and the laws of [bloop] *)

Global Instance isconnected_classifyingspace (G : Group)
  : IsConnected 0 (ClassifyingSpace G).
Proof.
  apply (Build_Contr _ (tr bbase)).
  snapply Trunc_ind; [exact _ |].
  snapply ClassifyingSpace_ind_hprop; [exact _ |].
  reflexivity.
Qed.

Section BloopLaws.

  Context {G : Group}.

  Definition bloop_id : bloop (group_unit G) = idpath.
  Proof.
    symmetry. apply (cancelL (bloop (group_unit G))).
    refine (concat_p1 _ @ _ @ (bloop_pp _ _)^).
    exact (ap bloop (monoid_unit_l _))^.
  Qed.

  Definition bloop_inv (g : G) : bloop (group_inv G g) = (bloop g)^.
  Proof.
    apply moveL_V1. refine (bloop_pp _ _ @ _).
    exact (ap bloop (group_inv_r g) @ bloop_id).
  Qed.

End BloopLaws.
