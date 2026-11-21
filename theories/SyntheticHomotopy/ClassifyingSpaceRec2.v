(** Maps out of two classifying spaces, and conjugation. A map
    [B G -> B H -> P] into a 1-type is given by a point, loops for the
    elements of [G] and of [H] each multiplying as their group does, and
    a commuting square for each pair; it computes to the one-variable
    recursion when either argument is the base point. Two commuting
    homomorphisms [G -> K] and [H -> K] so give a map
    [B G -> B H -> B K]. Conjugation by [k] is a homomorphism whose
    image under [B] is homotopic to the identity, the homotopy sending
    the base point along [bloop k].

    Re-proved from Coq-HoTT Homotopy.ClassifyingSpace.Core
    ([ClassifyingSpace_rec_forall], [ClassifyingSpace_rec2],
    [ClassifyingSpace_rec2_beta_bloop1_bbase], [fmap11_B],
    [fmap11_B_bbase], [fmap11_B_bbase']) and
    Homotopy.ClassifyingSpace.Maps ([idmap_fmap_grp_conj]) onto
    Quince's [Group], [IsGroupHom] and Algebra/NormalClosure's
    [conj_by]: the multiplication laws of the loops are stated as
    [l g @ l h = l (g h)], the orientation of SyntheticHomotopy/
    ClassifyingSpace, and the homotopies are built with
    SyntheticHomotopy/ClassifyingSpaceFunctor's
    [ClassifyingSpace_homotopy].

    Contents:
    1. Recursion into a family over another type
    2. Recursion out of two classifying spaces
    3. [B] of two commuting homomorphisms
    4. Conjugation

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ClassifyingSpace.Core
    (ClassifyingSpace_rec_forall, ClassifyingSpace_rec2,
    ClassifyingSpace_rec2_beta_bloop1_bbase, fmap11_B, fmap11_B_bbase,
    fmap11_B_bbase'), HoTT.Homotopy.ClassifyingSpace.Maps
    (idmap_fmap_grp_conj); commit fd312335d7949eb2b29aa33ad8552d5f49018a32;
    773 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom NormalClosure.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceFunctor.

Local Open Scope pointed_scope.

(** * 1. Recursion into a family over another type *)

(** Taking the argument [x] first avoids function extensionality, and
    the result computes to [b] at [bbase]. *)
Definition ClassifyingSpace_rec_forall {G : Group} {X : Type} (P : X -> Type)
  `{forall x, IsTrunc 1 (P x)} (b : forall x, P x) (l : G -> b == b)
  (p : forall (x : X) (g h : G), l g x @ l h x = l (group_op G g h) x)
  : ClassifyingSpace G -> forall x, P x
  := fun y x => ClassifyingSpace_rec (P x) (b x) (fun g => l g x) (p x) y.

Example ClassifyingSpace_rec_forall_bbase {G : Group} {X : Type} (P : X -> Type)
  `{forall x, IsTrunc 1 (P x)} (b : forall x, P x) (l : G -> b == b)
  (p : forall (x : X) (g h : G), l g x @ l h x = l (group_op G g h) x)
  : ClassifyingSpace_rec_forall P b l p bbase = b
  := idpath.

(** * 2. Recursion out of two classifying spaces *)

Section Rec2.

  Context {G H : Group} (P : Type) `{IsTrunc 1 P} (b : P)
    (l1 : G -> b = b) (p1 : forall g g' : G, l1 g @ l1 g' = l1 (group_op G g g'))
    (l2 : H -> b = b) (p2 : forall h h' : H, l2 h @ l2 h' = l2 (group_op H h h'))
    (c : forall (g : G) (h : H), l1 g @ l2 h = l2 h @ l1 g).

  (** The loop [l1 g] as a self-homotopy of the map out of [B H]. *)
  Definition bg_rec2_loop (g : G)
    : ClassifyingSpace_rec P b l2 p2 == ClassifyingSpace_rec P b l2 p2.
  Proof.
    snapply ClassifyingSpace_homotopy; [exact _ | exact (l1 g) |].
    intro h. refine (whiskerR (ClassifyingSpace_rec_beta_bloop P b l2 p2 h) _ @ _).
    refine ((c g h)^ @ _).
    exact (whiskerL _ (ClassifyingSpace_rec_beta_bloop P b l2 p2 h)^).
  Defined. (* data: a homotopy, computing to l1 g on bbase *)

  Example bg_rec2_loop_bbase (g : G) : bg_rec2_loop g bbase = l1 g := idpath.

  Definition ClassifyingSpace_rec2 : ClassifyingSpace G -> ClassifyingSpace H -> P.
  Proof.
    snrefine (ClassifyingSpace_rec_forall (fun _ => P) (ClassifyingSpace_rec P b l2 p2)
                bg_rec2_loop _).
    1: exact _.
    intros y g g'. revert y.
    snapply ClassifyingSpace_ind_hprop; [exact _ |].
    exact (p1 g g').
  Defined. (* data: the map, computing on bbase in either argument *)

  Example ClassifyingSpace_rec2_bbase_r (y : ClassifyingSpace H)
    : ClassifyingSpace_rec2 bbase y = ClassifyingSpace_rec P b l2 p2 y
    := idpath.

  Example ClassifyingSpace_rec2_bbase_l (x : ClassifyingSpace G)
    : ClassifyingSpace_rec2 x bbase
      = ClassifyingSpace_rec P b l1
          (fun g g' => ClassifyingSpace_ind_hprop
                         (fun y => bg_rec2_loop g y @ bg_rec2_loop g' y
                                   = bg_rec2_loop (group_op G g g') y)
                         (p1 g g') bbase) x
    := idpath.

  Definition ClassifyingSpace_rec2_beta_bloop1_bbase (g : G)
    : ap10 (ap ClassifyingSpace_rec2 (bloop g)) bbase = l1 g.
  Proof.
    refine ((ap_apply_Fl (bloop g) ClassifyingSpace_rec2 bbase)^ @ _).
    apply ClassifyingSpace_rec_beta_bloop.
  Qed.

End Rec2.

(** * 3. [B] of two commuting homomorphisms *)

Section Fmap11.

  Context {G H K : Group} (f1 : G -> K) (f2 : H -> K)
    `{!IsGroupHom (group_op G) (group_op K) f1} `{!IsGroupHom (group_op H) (group_op K) f2}
    (comm : forall (g : G) (h : H), group_op K (f1 g) (f2 h) = group_op K (f2 h) (f1 g)).

  Definition bg_fmap11 : ClassifyingSpace G -> ClassifyingSpace H -> ClassifyingSpace K
    := ClassifyingSpace_rec2 (ClassifyingSpace K) bbase
         (fun g => bloop (f1 g)) (fun g g' => bloop_pp _ _ @ ap bloop (grouphom_op f1 g g')^)
         (fun h => bloop (f2 h)) (fun h h' => bloop_pp _ _ @ ap bloop (grouphom_op f2 h h')^)
         (fun g h => bloop_pp _ _ @ ap bloop (comm g h) @ (bloop_pp _ _)^).

  (** At the base point of [B G] it is [B f2]. *)
  Example bg_fmap11_bbase (y : ClassifyingSpace H) : bg_fmap11 bbase y = bg_fmap f2 y
    := idpath.

  (** At the base point of [B H] it is [B f1], up to homotopy. *)
  Definition bg_fmap11_bbase' : (fun x => bg_fmap11 x bbase) == bg_fmap f1.
  Proof.
    snapply ClassifyingSpace_homotopy; [exact _ | exact idpath |].
    intro g. refine (concat_p1 _ @ _ @ (concat_1p _)^).
    refine (ClassifyingSpace_rec_beta_bloop _ _ _ _ g @ _).
    exact (ap_bg_fmap_bloop f1 g)^.
  Defined. (* data: a homotopy, trivial on bbase *)

  Example bg_fmap11_bbase'_bbase : bg_fmap11_bbase' bbase = idpath := idpath.

End Fmap11.

(** * 4. Conjugation *)

(** [B] of conjugation by [k] is homotopic to the identity, by a
    homotopy moving the base point along [bloop k]. *)
Definition bg_fmap_conj_by {H : Group} (k : H)
  : bg_fmap (conj_by (op := group_op H) (inv := group_inv H) k) == idmap.
Proof.
  snapply ClassifyingSpace_homotopy; [exact _ | exact (bloop k) |].
  intro x. refine (whiskerR (ap_bg_fmap_bloop _ x) _ @ _).
  refine (bloop_pp _ _ @ _ @ (bloop_pp _ _)^ @ whiskerL _ (ap_idmap _)^).
  apply ap. unfold conj_by.
  refine ((sg_assoc _ _ _)^ @ ap (group_op H k) _).
  refine ((sg_assoc _ _ _)^ @ _).
  exact (ap (group_op H x) (group_inv_l k) @ monoid_unit_r x).
Defined. (* data: a homotopy, computing to bloop k on bbase *)

Example bg_fmap_conj_by_bbase {H : Group} (k : H) : bg_fmap_conj_by k bbase = bloop k
  := idpath.
