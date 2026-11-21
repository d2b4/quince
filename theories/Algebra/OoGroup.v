(** ∞-groups. Every ∞-group is the loop space of a pointed connected
    type, its classifying space, and here that is the definition: an
    ∞-group is a pointed connected type [B G], and its elements are the
    loops at the base point. Multiplication, inverses, the unit and
    every coherence between them are then the operations on paths. A
    homomorphism is a pointed map of classifying spaces, acting on
    elements by [ap] conjugated by its pointing path; it preserves
    products, inverses and the unit, and composition and identities
    act as composites and identities. The loops of any pointed type form
    an ∞-group, the classifying space being the component of the base
    point, and this is functorial.

    Re-proved from Coq-HoTT Algebra.ooGroup ([ooGroup], [group_type],
    [group_loops], [loops_group], [ooGroupHom], [grouphom_fun],
    [group_loops_functor], [loops_functor_group], [grouphom_compose],
    [grouphom_idmap], [group_loops_functor_compose],
    [group_loops_functor_idmap], [compose_grouphom], [idmap_grouphom],
    [grouphom_pp], [grouphom_V], [grouphom_1]; the module names no
    author). The action on loops is written out as [loops_fun] rather
    than taken from the wild-category functor [loops], and its laws are
    proved once for pointed maps. The wild-category instances are
    Algebra/OoGroupWild; 1-groups as ∞-groups are
    SyntheticHomotopy/ClassifyingSpaceLoops' [group_to_oogroup].

    Contents:
    1. ∞-groups
    2. The action of a pointed map on loops
    3. Homomorphisms
    4. The ∞-group of loops of a pointed type

    Layer: Algebra.

    Provenance: Coq-HoTT; module HoTT.Algebra.ooGroup; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 296 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops.
From HoTT Require Import Truncations.Core Truncations.Connectedness.

Local Open Scope pointed_scope.

(** * 1. ∞-groups *)

Record ooGroup := Build_ooGroup {
  classifying_space : pType ;
  isconn_classifying_space :: IsConnected 0 classifying_space }.

(** An element of an ∞-group is a loop at the base point of its
    classifying space. *)
Definition group_type (G : ooGroup) : Type
  := point (classifying_space G) = point (classifying_space G).

Coercion group_type : ooGroup >-> Sortclass.

(** * 2. The action of a pointed map on loops *)

Section LoopsFun.

  Definition loops_fun {X Y : pType} (f : X ->* Y) (p : loops X) : loops Y
    := (point_eq f)^ @ (ap f p @ point_eq f).

  Lemma loops_fun_pp {X Y : pType} (f : X ->* Y) (p q : loops X)
    : loops_fun f (p @ q) = loops_fun f p @ loops_fun f q.
  Proof.
    destruct Y as [Y y], f as [f e]; cbn in *. destruct e. unfold loops_fun; cbn.
    rewrite !concat_p1, !concat_1p. apply ap_pp.
  Qed.

  Lemma loops_fun_V {X Y : pType} (f : X ->* Y) (p : loops X) : loops_fun f p^ = (loops_fun f p)^.
  Proof.
    destruct Y as [Y y], f as [f e]; cbn in *. destruct e. unfold loops_fun; cbn.
    rewrite !concat_p1, !concat_1p. apply ap_V.
  Qed.

  (** [ap f 1] is [1], and what is left cancels. A term, so that
      SyntheticHomotopy/LoopsFunctor's laws, which take it as the
      pointing path of [ploops_fun], can compute. *)
  Definition loops_fun_1 {X Y : pType} (f : X ->* Y) : loops_fun f 1 = 1
    := ap (fun q => (point_eq f)^ @ q) (concat_1p (point_eq f)) @ concat_Vp (point_eq f).

  Lemma loops_fun_compose {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y) (p : loops X)
    : loops_fun (g o* f) p = loops_fun g (loops_fun f p).
  Proof.
    destruct Y as [Y y], Z as [Z z], f as [f e], g as [g d]; cbn in *. destruct e, d.
    unfold loops_fun; cbn. rewrite !concat_p1, !concat_1p. apply ap_compose.
  Qed.

  Lemma loops_fun_idmap {X : pType} (p : loops X) : loops_fun (@pmap_idmap X) p = p.
  Proof. unfold loops_fun; cbn. rewrite concat_p1, concat_1p. apply ap_idmap. Qed.

End LoopsFun.

(** On a pointed map whose pointing path is reflexivity, [loops_fun]
    is [ap] up to the units of concatenation. *)
Example loops_fun_idmap_refl (X : pType) : loops_fun (@pmap_idmap X) 1 = 1 := idpath.

(** There [loops_fun_1] computes to reflexivity. *)
Example loops_fun_1_idmap (X : pType) : loops_fun_1 (@pmap_idmap X) = idpath := idpath.

(** * 3. Homomorphisms *)

Definition ooGroupHom (G H : ooGroup) : Type := classifying_space G ->* classifying_space H.

Definition grouphom_fun {G H : ooGroup} (φ : ooGroupHom G H) : G -> H := loops_fun φ.

Coercion grouphom_fun : ooGroupHom >-> Funclass.

Definition grouphom_compose {G H K : ooGroup} (ψ : ooGroupHom H K) (φ : ooGroupHom G H)
  : ooGroupHom G K
  := ψ o* φ.

Definition grouphom_idmap (G : ooGroup) : ooGroupHom G G := pmap_idmap.

Section GroupHomLaws.

  Context {G H K : ooGroup}.

  Lemma grouphom_pp (φ : ooGroupHom G H) (g1 g2 : G) : φ (g1 @ g2) = φ g1 @ φ g2.
  Proof. apply loops_fun_pp. Qed.

  Lemma grouphom_V (φ : ooGroupHom G H) (g : G) : φ g^ = (φ g)^.
  Proof. apply loops_fun_V. Qed.

  Lemma grouphom_1 (φ : ooGroupHom G H) : φ 1 = 1.
  Proof. apply loops_fun_1. Qed.

  Lemma compose_grouphom (ψ : ooGroupHom H K) (φ : ooGroupHom G H)
    : grouphom_compose ψ φ == ψ o φ.
  Proof. intro g. apply loops_fun_compose. Qed.

  Lemma idmap_grouphom : grouphom_idmap G == idmap.
  Proof. intro g. apply loops_fun_idmap. Qed.

End GroupHomLaws.

(** * 4. The ∞-group of loops of a pointed type *)

(** The classifying space is the component of the base point. *)
Definition group_loops (X : pType) : ooGroup.
Proof.
  pose (BG := Build_pType {x : X & merely (x = point X)} (point X; tr idpath)).
  snapply (Build_ooGroup BG).
  refine (@conn_pointed_type (-1) BG (point X; tr idpath) _).
  apply BuildIsSurjection. intros [x p].
  strip_truncations. apply tr. exists tt.
  apply path_sigma_hprop. exact p^.
Defined. (* data: an ∞-group, whose classifying space is computed with *)

Example group_loops_point (X : pType)
  : (point (classifying_space (group_loops X))).1 = point X := idpath.

(** Its elements are the loops of [X], though not definitionally. *)
Definition loops_group (X : pType) : loops X <~> group_loops X
  := equiv_path_sigma_hprop (point (classifying_space (group_loops X)))
       (point (classifying_space (group_loops X))).

Definition group_loops_functor {X Y : pType} (f : X ->* Y)
  : ooGroupHom (group_loops X) (group_loops Y).
Proof.
  snapply Build_pMap.
  - intros [x p]. exists (f x).
    strip_truncations. exact (tr (ap f p @ point_eq f)).
  - apply path_sigma_hprop. exact (point_eq f).
Defined. (* data: a pointed map, whose underlying map is computed with *)

Example group_loops_functor_apply {X Y : pType} (f : X ->* Y) (x : X) (p : x = point X)
  : (pointed_fun (group_loops_functor f) (x; tr p)).1 = f x := idpath.

(** The action of [group_loops_functor f] is that of [f] on loops. *)
Lemma loops_functor_group {X Y : pType} (f : X ->* Y) (p : loops X)
  : group_loops_functor f (loops_group X p) = loops_group Y (loops_fun f p).
Proof.
  apply (equiv_inj (loops_group Y)^-1). rewrite eissect. cbn.
  unfold grouphom_fun, loops_fun, pr1_path. rewrite !ap_pp, ap_V.
  rewrite !ap_pr1_path_sigma_hprop. apply whiskerL, whiskerR.
  refine ((ap_compose _ _ _)^ @ _). cbn.
  rewrite (ap_compose pr1 f). apply ap. apply ap_pr1_path_sigma_hprop.
Qed.

Lemma group_loops_functor_compose {X Y Z : pType} (ψ : Y ->* Z) (φ : X ->* Y)
  : grouphom_compose (group_loops_functor ψ) (group_loops_functor φ)
    == group_loops_functor (ψ o* φ).
Proof.
  intro g. rewrite <- (eisretr (loops_group X) g).
  refine (compose_grouphom _ _ _ @ _).
  rewrite !loops_functor_group. apply ap. exact (loops_fun_compose ψ φ _)^.
Qed.

Lemma group_loops_functor_idmap {X : pType}
  : grouphom_idmap (group_loops X) == group_loops_functor (@pmap_idmap X).
Proof.
  intro g. refine (idmap_grouphom g @ _).
  rewrite <- (eisretr (loops_group X) g), loops_functor_group.
  apply ap. exact (loops_fun_idmap _)^.
Qed.
