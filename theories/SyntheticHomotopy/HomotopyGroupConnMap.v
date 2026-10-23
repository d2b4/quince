(** Homotopy groups along connected maps. An [n]-connected pointed map
    is [(n - k)]-connected on [k]-fold loops ([conn_map_iloops_fun]),
    so it is a bijection on [π_n] ([isequiv_pi_connmap]), an
    isomorphism of groups when [n] is positive, and a surjection on
    [π_(n+1)] ([issurj_pi_connmap]); in particular the truncation map
    [X -> Tr n X] is a bijection on [π_n] ([pequiv_pi_Tr]). The
    [π_(n+2)] of an [(n+1)]-truncated type vanishes, and a 0-connected
    [(n+1)]-type with trivial [π_(n+1)] is an [n]-type. A pointed map
    with a pointed retraction is injective on every [π_n].

    Re-proved from Coq-HoTT (commit fd312335), module
    Homotopy.HomotopyGroup, lines 284–382; the Coq-HoTT contributors.
    Upstream states these for WildCat's [fmap (pPi n)] and
    [fmap (iterated_loops k)]; here they are for
    SyntheticHomotopy/HomotopyGroup's [pi_fmap] and LoopsFunctor's
    [iloops_fun], whose maps on elements are upstream's, so the
    kernel's [conn_map_fmap_loops] is [conn_map_ploops_fun] by
    conversion and [conn_map_iterated_fmap_loops] is re-proved by the
    same induction; [fmap_comp] and [fmap2] are [pi_fmap_compose] and
    SyntheticHomotopy/WhiteheadsPrinciple's [pi_fmap_phomotopic].

    Contents:
    1. Connected maps on loops
    2. Homotopy groups along connected maps
    3. Truncated types and sections

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy LoopsFunctor, Pi1, HomotopyGroup,
    WhiteheadsPrinciple; Algebra GroupHom, SubgroupFactor; Hierarchy
    PointedTrunc, Monoid, AlgebraStructures; HoTT Basics, Types, HFiber,
    Pointed (Core, Loops), Truncations (Core, Connectedness,
    SeparatedTrunc), Modalities (ReflectiveSubuniverse, Modality),
    Universes.HSet.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Pointed.Core Pointed.Loops.
From HoTT Require Import Truncations.Core Truncations.Connectedness Truncations.SeparatedTrunc.
From HoTT Require Import Modalities.ReflectiveSubuniverse Modalities.Modality Universes.HSet.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom SubgroupFactor.
From Quince.SyntheticHomotopy Require Import LoopsFunctor Pi1 HomotopyGroup
  WhiteheadsPrinciple.

Local Open Scope pointed_scope.

Section ConnMap.

  Context `{Univalence}.

  (** * 1. Connected maps on loops *)

  Global Instance conn_map_ploops_fun {n : trunc_index} {X Y : pType} (f : X ->* Y)
    `{!IsConnMap n.+1 f}
    : IsConnMap n (ploops_fun f)
    := conn_map_fmap_loops X Y f.

  Definition conn_map_iloops_fun (n : trunc_index) (k : nat) {X Y : pType} (f : X ->* Y)
    (C : IsConnMap (trunc_index_inc' n k) f)
    : IsConnMap n (iloops_fun k f).
  Proof.
    induction k in n, C |- *.
    - exact C.
    - exact (conn_map_ploops_fun (n:=n) (iloops_fun k f) (IsConnMap0:=IHk n.+1 C)).
  Qed.

  (** * 2. Homotopy groups along connected maps *)

  Global Instance isequiv_pi_connmap (n : nat) {X Y : pType} (f : X ->* Y)
    `{!IsConnMap n f}
    : IsEquiv (pi_fmap n f).
  Proof.
    pose proof (C := conn_map_iloops_fun 0 n f ltac:(rewrite trunc_index_inc'_0n; exact _)).
    exact (O_inverts_conn_map (Tr 0) (iloops_fun n f)).
  Qed.

  Definition pequiv_pi_connmap (n : nat) {X Y : pType} (f : X ->* Y)
    `{!IsConnMap n f}
    : pi_pset n X <~>* pi_pset n Y
    := Build_pEquiv (pi_fmap n f) (isequiv_pi_connmap n f).

  Example pequiv_pi_connmap_tr (n : nat) {X Y : pType} (f : X ->* Y) `{!IsConnMap n f}
    (p : iterated_loops n X)
    : pequiv_pi_connmap n f (tr p) = tr (iloops_fun n f p) := idpath.

  (** For positive [n], an isomorphism of groups. *)
  Definition grp_iso_pi_connmap (n : nat) {X Y : pType} (f : X ->* Y)
    `{!IsConnMap (S n) f}
    : GroupIso (pi_group n X) (pi_group n Y)
    := (Build_Equiv _ _ (pi_group_fmap n f) (isequiv_pi_connmap (S n) f);
        isgrouphom_pi_group_fmap n f).

  Example grp_iso_pi_connmap_tr (n : nat) {X Y : pType} (f : X ->* Y) `{!IsConnMap (S n) f}
    (p : iterated_loops (S n) X)
    : grp_iso_pi_connmap n f (tr p) = tr (iloops_fun (S n) f p) := idpath.

  (** The truncation map is a bijection on [π_n]; instance search finds
      it as [isequiv_pi_connmap]. *)
  Definition isequiv_pi_Tr (n : nat) (X : pType)
    : IsEquiv (pi_fmap n (@ptr n X))
    := _.

  Definition pequiv_pi_Tr (n : nat) (X : pType)
    : pi_pset n X <~>* pi_pset n (pTr n X)
    := pequiv_pi_connmap n ptr.

  Example pequiv_pi_Tr_zero (X : pType) (x : X)
    : pequiv_pi_Tr 0 X (tr x) = tr (tr x) := idpath.

  Definition grp_iso_pi_Tr (n : nat) (X : pType)
    : GroupIso (pi_group n X) (pi_group n (pTr (S n) X))
    := grp_iso_pi_connmap n ptr.

  Example grp_iso_pi_Tr_tr (n : nat) (X : pType) (p : iterated_loops (S n) X)
    : grp_iso_pi_Tr n X (tr p) = tr (iloops_fun (S n) ptr p) := idpath.

  (** An [n]-connected map is surjective on [(n+1)]-fold loops and on
      [π_(n+1)]. *)
  Definition issurj_iterated_loops_connmap (n : nat) {X Y : pType} (f : X ->* Y)
    {C : IsConnMap n f}
    : IsSurjection (iloops_fun (S n) f).
  Proof.
    apply conn_map_iloops_fun. cbn. rewrite trunc_index_inc'_0n. exact C.
  Qed.

  Definition issurj_pi_connmap (n : nat) {X Y : pType} (f : X ->* Y)
    {C : IsConnMap n f}
    : IsConnMap (Tr (-1)) (pi_fmap (S n) f).
  Proof.
    pose proof (issurj_iterated_loops_connmap n f).
    rapply conn_map_O_functor_strong_leq.
  Qed.

  (** * 3. Truncated types and sections *)

  (** The [π_(n+2)] of an [(n+1)]-type vanishes. *)
  Definition contr_pi_succ_istrunc (n : nat) (X : pType) `{IsTrunc n.+1 X}
    : Contr (pi_pset (S (S n)) X).
  Proof.
    rapply contr_O_contr.
    rapply (equiv_istrunc_contr_iterated_loops (S (S n))).
  Qed.

  (** A 0-connected [(n+1)]-type with trivial [π_(n+1)] is an [n]-type. *)
  Definition istrunc_contr_pi (n : nat) (X : pType)
    `{IsConnected 0 X} `{IsTrunc n.+1 X} (c : Contr (pi_pset (S n) X))
    : IsTrunc n X.
  Proof.
    apply (equiv_istrunc_contr_iterated_loops (S n) X)^-1.
    rapply (conn_point_elim (-1)%trunc).
    pose proof (istrunc_iterated_loops (S n) X).
    exact (contr_equiv' (pi_pset (S n) X) (equiv_tr 0 _)^-1%equiv).
  Qed.

  Proposition isembedding_pi_psect (n : nat) {X Y : pType}
    (s : X ->* Y) (r : Y ->* X) (k : r o* s ==* pmap_idmap)
    : IsEmbedding (pi_fmap n s).
  Proof.
    apply isembedding_isinj_hset.
    apply (isinj_section (r:=pi_fmap n r)).
    intro x.
    lhs_V exact (pi_fmap_compose n r s x).
    lhs exact (pi_fmap_phomotopic n k x).
    exact (pi_fmap_idmap n x).
  Qed.

End ConnMap.
