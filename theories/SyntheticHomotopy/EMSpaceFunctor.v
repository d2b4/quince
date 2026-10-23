(** Eilenberg–Mac Lane spaces as a functor. A homomorphism
    [f : G -> H] gives a pointed map [K(G, n) ->* K(H, n)]
    ([em_fmap]): [f] itself at [n = 0], [B f] at [n = 1], and the
    truncation of the suspension of the map below at [n + 2]. Homotopic
    homomorphisms give homotopic maps ([em_fmap_homotopic]), and the
    identity and composites go to the identity and composites up to
    pointed homotopy ([em_fmap_idmap], [em_fmap_compose]); so an
    isomorphism of groups gives a pointed equivalence
    ([pequiv_em_fmap]). [K(G, n)] of a contractible group is
    contractible ([contr_em_contr]).

    Re-proved from Coq-HoTT (commit fd312335), module Homotopy.EMSpace,
    lines 111–155 and 224–233 ([K'], [is0functor_em], [is1functor_em],
    [contr_em_contr]); the Coq-HoTT contributors. Upstream's WildCat
    functor structure of [K(-, n)], [psusp] and [pTr] is written out:
    [fmap (pTr k)] is [ptr_fmap] here, with its laws proved directly,
    [fmap psusp] is SyntheticHomotopy/PointedSusp's [psusp_fun], [fmap B]
    is SyntheticHomotopy/ClassifyingSpaceFunctor's [bg_fmap], and
    [emap (K' n)] of an isomorphism is [pequiv_em_fmap].
    [ispointedfunctor_em] (WildCat's pointed functors) is not ported.

    Contents:
    1. The truncation functor on pointed maps
    2. The functor on homomorphisms
    3. Its laws, and isomorphisms
    4. Contractible groups

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy EMSpace, ClassifyingSpace,
    ClassifyingSpaceFunctor, ClassifyingSpaceHom, PointedSusp; Algebra
    GroupHom, SubgroupFactor; Hierarchy Monoid, AlgebraStructures; HoTT
    Basics, Types, Pointed (Core, pEquiv, pTrunc), Homotopy.Suspension,
    Truncations.Core, Modalities.ReflectiveSubuniverse.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.pEquiv Pointed.pTrunc.
From HoTT Require Import Homotopy.Suspension Truncations.Core Modalities.ReflectiveSubuniverse.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom SubgroupFactor.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceFunctor
  ClassifyingSpaceHom PointedSusp EMSpace.

Local Open Scope pointed_scope.

(** * 1. The truncation functor on pointed maps *)

Definition ptr_fmap (k : trunc_index) {X Y : pType} (g : X ->* Y) : pTr k X ->* pTr k Y
  := Build_pMap (Trunc_functor k g) (ap tr (point_eq g)).

Example ptr_fmap_tr (k : trunc_index) {X Y : pType} (g : X ->* Y) (x : X)
  : ptr_fmap k g (tr x) = tr (g x) := idpath.

Definition ptr_fmap_homotopic `{Funext} (k : trunc_index) {X Y : pType} {g g' : X ->* Y}
  (p : g ==* g')
  : ptr_fmap k g ==* ptr_fmap k g'
  := phomotopy_path (ap (ptr_fmap k) (path_pforall p)).

Definition ptr_fmap_idmap (k : trunc_index) (X : pType)
  : ptr_fmap k (@pmap_idmap X) ==* pmap_idmap.
Proof.
  snapply Build_pHomotopy.
  - intro x. strip_truncations. reflexivity.
  - reflexivity.
Defined. (* data: a pointed homotopy *)

Definition ptr_fmap_compose (k : trunc_index) {X Y Z : pType} (g : Y ->* Z) (f : X ->* Y)
  : ptr_fmap k (g o* f) ==* ptr_fmap k g o* ptr_fmap k f.
Proof.
  pointed_reduce.
  snapply Build_pHomotopy.
  - intro x. strip_truncations. reflexivity.
  - reflexivity.
Defined. (* data: a pointed homotopy *)

(** * 2. The functor on homomorphisms *)

Fixpoint em_fmap (n : nat) {G H : Group} (f : G -> H)
  `{!IsGroupHom (group_op G) (group_op H) f} {struct n}
  : K(G, n) ->* K(H, n)
  := match n with
     | O => Build_pMap f (grouphom_unit f)
     | S m =>
         match m return (K(G, m) ->* K(H, m)) -> K(G, S m) ->* K(H, S m) with
         | O => fun _ => bg_fmap f
         | S m' => fun r => ptr_fmap (S (S m')) (psusp_fun r)
         end (em_fmap m f)
     end.

Example em_fmap_zero {G H : Group} (f : G -> H)
  `{!IsGroupHom (group_op G) (group_op H) f} (g : G)
  : em_fmap 0 f g = f g := idpath.

Example em_fmap_one {G H : Group} (f : G -> H)
  `{!IsGroupHom (group_op G) (group_op H) f}
  : em_fmap 1 f = bg_fmap f := idpath.

(** * 3. Its laws, and isomorphisms *)

Section Laws.

  Context `{fs : Funext} {G H K : Group}.

  Definition em_fmap_homotopic (n : nat) (f f' : G -> H)
    `{!IsGroupHom (group_op G) (group_op H) f} `{!IsGroupHom (group_op G) (group_op H) f'}
    (h : f == f')
    : em_fmap n f ==* em_fmap n f'.
  Proof.
    induction n as [|[|m] IH].
    - snapply Build_pHomotopy.
      + exact h.
      + apply path_ishprop.
    - exact (bg_fmap_homotopic f f' h).
    - exact (ptr_fmap_homotopic _ (psusp_fun_homotopic IH)).
  Defined. (* data: a pointed homotopy *)

  Definition em_fmap_idmap (n : nat)
    : em_fmap n (idmap : G -> G) ==* pmap_idmap.
  Proof.
    induction n as [|[|m] IH].
    - snapply Build_pHomotopy.
      + reflexivity.
      + apply path_ishprop.
    - exact bg_fmap_idmap.
    - refine (ptr_fmap_homotopic _ (psusp_fun_homotopic IH) @* _).
      refine (ptr_fmap_homotopic _ (psusp_fun_idmap _) @* _).
      exact (ptr_fmap_idmap _ _).
  Defined. (* data: a pointed homotopy *)

  Definition em_fmap_compose (n : nat) (f : G -> H) (k : H -> K)
    `{!IsGroupHom (group_op G) (group_op H) f} `{!IsGroupHom (group_op H) (group_op K) k}
    : em_fmap n (k o f) ==* em_fmap n k o* em_fmap n f.
  Proof.
    induction n as [|[|m] IH].
    - snapply Build_pHomotopy.
      + reflexivity.
      + apply path_ishprop.
    - exact (bg_fmap_compose f k).
    - refine (ptr_fmap_homotopic _ (psusp_fun_homotopic IH) @* _).
      refine (ptr_fmap_homotopic _ (psusp_fun_compose _ _) @* _).
      exact (ptr_fmap_compose _ _ _).
  Defined. (* data: a pointed homotopy *)

End Laws.

(** An isomorphism of groups gives a pointed equivalence. *)
Definition pequiv_em_fmap `{fs : Funext} (n : nat) {G H : Group} (f : GroupIso G H)
  : K(G, n) <~>* K(H, n).
Proof.
  refine (Build_pEquiv (em_fmap n f) _).
  snapply isequiv_adjointify.
  - exact (em_fmap n f^-1 (IsGroupHom0 := isgrouphom_group_iso (group_iso_inverse f))).
  - intro y.
    refine ((em_fmap_compose n _ _ y)^ @ _).
    refine (em_fmap_homotopic n _ idmap (eisretr f) y @ _).
    exact (em_fmap_idmap n y).
  - intro x.
    refine ((em_fmap_compose n _ _ x)^ @ _).
    refine (em_fmap_homotopic n _ idmap (eissect f) x @ _).
    exact (em_fmap_idmap n x).
  Unshelve. all: exact _.
Defined. (* data: the equivalence *)

Example pequiv_em_fmap_apply `{fs : Funext} (n : nat) {G H : Group} (f : GroupIso G H)
  (x : K(G, n))
  : pequiv_em_fmap n f x = em_fmap n f x := idpath.

(** * 4. Contractible groups *)

Global Instance contr_em_contr `{Univalence} {G : Group} `{Contr G} (n : nat)
  : Contr K(G, n).
Proof.
  induction n as [|[|n] IH].
  - exact _.
  - exact _.
  - pose proof (contr_susp K(G, S n)).
    rapply contr_O_contr.
Defined. (* data: contractibility, used by instance search *)
