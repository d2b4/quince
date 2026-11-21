(** The classifying space as a functor. A homomorphism [f : G -> H]
    gives a pointed map [B G ->* B H], sending the loop of [g] to the
    loop of [f g], by the pointed recursion principle into pointed
    1-types; it preserves identities and composites up to pointed
    homotopy, and homotopic homomorphisms give homotopic maps. Two maps
    out of [B G] into a 1-type are homotopic when they agree at the base
    point compatibly with every loop.

    Re-proved from Coq-HoTT Homotopy.ClassifyingSpace.Core
    ([pClassifyingSpace_rec], [pClassifyingSpace_rec_beta_bloop],
    [ClassifyingSpace_rec_homotopy], [is0functor_pclassifyingspace],
    [ap_fmap_b_beta_bloop], [bloop_natural],
    [is1functor_pclassifyingspace]) onto Quince's [Group],
    [IsGroupHom] and the loop action [loops_fun] of Algebra/OoGroup:
    upstream states functoriality with WildCat's [Is0Functor] and
    [Is1Functor] on its category of groups; here the functor laws are
    pointed homotopies, and the homotopy principle is stated for any
    two maps into a 1-type, not only for two maps given by recursion.

    Contents:
    1. Pointed recursion and homotopies out of [B G]
    2. [B] on homomorphisms

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ClassifyingSpace.Core
    (pClassifyingSpace_rec, pClassifyingSpace_rec_beta_bloop,
    ClassifyingSpace_rec_homotopy, is0functor_pclassifyingspace,
    ap_fmap_b_beta_bloop, bloop_natural, is1functor_pclassifyingspace); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 773 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops.
From HoTT Require Import Truncations.Core.
From Quince.Hierarchy Require Import AlgebraStructures.
From Quince.Algebra Require Import GroupHom OoGroup.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace.

Local Open Scope pointed_scope.

(** * 1. Pointed recursion and homotopies out of [B G] *)

Section PointedRec.

  Context {G : Group}.

  Local Notation "g * h" := (group_op G g h).

  (** [B] is left adjoint to the loops of pointed 1-types. *)
  Definition pClassifyingSpace_rec (P : pType) `{IsTrunc 1 P} (l : G -> loops P)
    (p : forall g h : G, l g @ l h = l (g * h))
    : pClassifyingSpace G ->* P
    := Build_pMap (ClassifyingSpace_rec P (point P) l p) idpath.

  Example pClassifyingSpace_rec_bbase (P : pType) `{IsTrunc 1 P} (l : G -> loops P)
    (p : forall g h : G, l g @ l h = l (g * h))
    : pClassifyingSpace_rec P l p bbase = point P
    := idpath.

  Definition pClassifyingSpace_rec_beta_bloop (P : pType) `{IsTrunc 1 P}
    (l : G -> loops P) (p : forall g h : G, l g @ l h = l (g * h)) (g : G)
    : loops_fun (pClassifyingSpace_rec P l p) (bloop g) = l g.
  Proof.
    refine (concat_1p _ @ concat_p1 _ @ _).
    apply ClassifyingSpace_rec_beta_bloop.
  Qed.

  (** Two maps into a 1-type agree when they agree at [bbase],
      compatibly with every loop [bloop g]. *)
  Definition ClassifyingSpace_homotopy {P : Type} `{IsTrunc 1 P}
    (f k : ClassifyingSpace G -> P) (q : f bbase = k bbase)
    (c : forall g : G, ap f (bloop g) @ q = q @ ap k (bloop g))
    : f == k.
  Proof.
    snapply ClassifyingSpace_ind_hset; [exact _ | exact q |].
    intro g. refine (transport_paths_FlFr _ _ @ _).
    refine (concat_pp_p _ _ _ @ _). apply moveR_Vp. exact (c g)^.
  Defined. (* data: a homotopy, computing to q on bbase *)

  Example ClassifyingSpace_homotopy_bbase {P : Type} `{IsTrunc 1 P}
    (f k : ClassifyingSpace G -> P) (q : f bbase = k bbase)
    (c : forall g : G, ap f (bloop g) @ q = q @ ap k (bloop g))
    : ClassifyingSpace_homotopy f k q c bbase = q
    := idpath.

End PointedRec.

(** * 2. [B] on homomorphisms *)

Section Functor.

  Context {G H : Group}.

  Definition bg_fmap (f : G -> H) `{!IsGroupHom (group_op G) (group_op H) f}
    : pClassifyingSpace G ->* pClassifyingSpace H
    := pClassifyingSpace_rec (pClassifyingSpace H) (fun g => bloop (f g))
         (fun g h => bloop_pp _ _ @ ap bloop (grouphom_op f g h)^).

  Example bg_fmap_bbase (f : G -> H) `{!IsGroupHom (group_op G) (group_op H) f}
    : bg_fmap f bbase = bbase
    := idpath.

  Definition ap_bg_fmap_bloop (f : G -> H) `{!IsGroupHom (group_op G) (group_op H) f}
    (g : G)
    : ap (bg_fmap f) (bloop g) = bloop (f g)
    := ClassifyingSpace_rec_beta_bloop _ _ _ _ g.

  Definition bg_fmap_loops (f : G -> H) `{!IsGroupHom (group_op G) (group_op H) f}
    (g : G)
    : loops_fun (bg_fmap f) (bloop g) = bloop (f g)
    := pClassifyingSpace_rec_beta_bloop _ _ _ g.

  (** Homotopic homomorphisms give homotopic maps. *)
  Definition bg_fmap_homotopic (f f' : G -> H)
    `{!IsGroupHom (group_op G) (group_op H) f} `{!IsGroupHom (group_op G) (group_op H) f'}
    (h : f == f')
    : bg_fmap f ==* bg_fmap f'.
  Proof.
    snapply Build_pHomotopy.
    - snapply ClassifyingSpace_homotopy; [exact _ | exact idpath |].
      intro g. refine (concat_p1 _ @ _ @ (concat_1p _)^).
      refine (ap_bg_fmap_bloop f g @ ap bloop (h g) @ (ap_bg_fmap_bloop f' g)^).
    - reflexivity.
  Defined. (* data: a pointed homotopy *)

End Functor.

Section FunctorLaws.

  Context {G H K : Group}.

  Definition bg_fmap_idmap
    : bg_fmap (idmap : G -> G) ==* pmap_idmap.
  Proof.
    snapply Build_pHomotopy.
    - snapply ClassifyingSpace_homotopy; [exact _ | exact idpath |].
      intro g. refine (concat_p1 _ @ _ @ (concat_1p _)^).
      exact (ap_bg_fmap_bloop idmap g @ (ap_idmap _)^).
    - reflexivity.
  Defined. (* data: a pointed homotopy *)

  Definition bg_fmap_compose (f : G -> H) (k : H -> K)
    `{!IsGroupHom (group_op G) (group_op H) f} `{!IsGroupHom (group_op H) (group_op K) k}
    : bg_fmap (k o f) ==* bg_fmap k o* bg_fmap f.
  Proof.
    snapply Build_pHomotopy.
    - snapply ClassifyingSpace_homotopy; [exact _ | exact idpath |].
      intro g. refine (concat_p1 _ @ _ @ (concat_1p _)^).
      refine (ap_bg_fmap_bloop (k o f) g @ _).
      refine (_ @ (ap_compose (bg_fmap f) (bg_fmap k) (bloop g))^).
      refine ((ap_bg_fmap_bloop k (f g))^ @ _).
      exact (ap (ap (bg_fmap k)) (ap_bg_fmap_bloop f g)^).
    - reflexivity.
  Defined. (* data: a pointed homotopy *)

End FunctorLaws.

Example bg_fmap_homotopic_bbase {G H : Group} (f f' : G -> H)
  `{!IsGroupHom (group_op G) (group_op H) f} `{!IsGroupHom (group_op G) (group_op H) f'}
  (h : f == f')
  : bg_fmap_homotopic f f' h bbase = idpath
  := idpath.

Example bg_fmap_idmap_bbase {G : Group} : bg_fmap_idmap (G := G) bbase = idpath
  := idpath.

Example bg_fmap_compose_bbase {G H K : Group} (f : G -> H) (k : H -> K)
  `{!IsGroupHom (group_op G) (group_op H) f} `{!IsGroupHom (group_op H) (group_op K) k}
  : bg_fmap_compose f k bbase = idpath
  := idpath.
