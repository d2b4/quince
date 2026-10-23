(** Homotopy groups of spheres from the Hopf construction. For an
    [n]-connected H-space [X] the loop–suspension unit is a bijection on
    [π_(2n+1)] ([isequiv_pi_connected_hspace]): surjective by
    Freudenthal, injective because the Hopf construction retracts it.
    With the circle's H-space structure this gives [π_2 S² ≅ ℤ]
    ([pi2_s2]); Freudenthal carries it up, [π_n S^n ≅ ℤ] for [n ≥ 1]
    ([pin_sn]). The Hopf fibration [S¹ -> S³ -> S²] ([fiberseq_hopf],
    its total space the join [S¹ * S¹ ≃ S³], [pequiv_hopf_total_s3])
    has a fibre whose homotopy groups vanish from [π_2] on, so its long
    exact sequence makes [π_(n+3) S² ≅ π_(n+3) S³]
    ([grp_iso_pi_s2_s3]), and [π_3 S² ≅ ℤ] ([pi3_s2]).

    Re-proved from Coq-HoTT (commit fd312335), modules Homotopy.Hopf,
    lines 79–101 ([isequiv_Pi_connected_hspace],
    [grp_iso_Pi_connected_hspace]), and Homotopy.PiSpheres, sections
    [Pi2S2] to [Pi3S2] (lines 50–143, less
    [contr_pi_succ_succ_psphere_1], SyntheticHomotopy/PiSpheres'
    [contr_pi_s1]); the Coq-HoTT contributors. Upstream's [Pi n.+1] and
    [abgroup_Z] are SyntheticHomotopy/HomotopyGroup's [pi_group n] and
    PiSpheres' [int_group]; [groupiso_pi_loops] and
    [groupiso_pi_functor] are [grp_iso_pi1_pequiv] of LoopsFunctor's
    [pequiv_iloops_unfold] and EMSpace's [pequiv_iloops_fun]; the long
    exact sequence is SyntheticHomotopy/HomotopyLESGroups', and
    upstream's [grp_iso_isexact], for an exact sequence whose outer
    groups are trivial, is [isequiv_isgroupexact_contr] here, from
    Algebra/KernelImage's [injective_kernel_trivial].

    Contents:
    1. Homotopy groups of connected H-spaces
    2. [π_n S^n]
    3. The Hopf fibration and [π_3 S²]

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy SuspensionFunctor, HSpace, HSpaceS1,
    PointedSusp, LoopsFunctor, Pi1, HomotopyGroup, HomotopyGroupConnMap,
    Spheres, PiSpheres, Hopf, JoinCore, JoinSusp, HomotopyLES, HomotopyLESGroups,
    EMSpace; Algebra GroupHom, SubgroupFactor, KernelImage, GroupExact;
    Hierarchy Suspension, Monoid, AlgebraStructures; HoTT Basics, Types,
    HFiber, Pointed (Core, Loops, pEquiv), Truncations (Core,
    Connectedness), Spaces.Nat.Core, Homotopy.ExactSequence,
    Universes.HSet.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Pointed.Core Pointed.Loops Pointed.pEquiv.
From HoTT Require Import Truncations.Core Truncations.Connectedness.
From HoTT Require Import Spaces.Nat.Core.
From Quince.SyntheticHomotopy Require Import Spheres.
From HoTT Require Import Homotopy.ExactSequence Universes.HSet.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom SubgroupFactor KernelImage GroupExact.
From Quince.SyntheticHomotopy Require Import HSpace HSpaceS1 PointedSusp LoopsFunctor Pi1
  HomotopyGroup HomotopyGroupConnMap PiSpheres Hopf JoinCore JoinSusp HomotopyLES
  HomotopyLESGroups EMSpace.

Local Open Scope pointed_scope.

(** * 1. Homotopy groups of connected H-spaces *)

Section HSpacePi.

  Context `{Univalence}.

  (** The unit is a bijection on [π_(2n+1)]; the H-space is
      left-invertible by its connectivity. *)
  Proposition isequiv_pi_connected_hspace {n : nat} (X : pType)
    `{IsConnected n X} `{IsHSpace X}
    : IsEquiv (pi_fmap (S (nat_add n n)) (loop_susp_unit X)).
  Proof.
    napply isequiv_surj_emb.
    - apply issurj_pi_connmap.
      destruct n.
      + by apply (conn_map_loop_susp_unit (-1)).
      + rewrite <- trunc_index_add_nat_add.
        by apply conn_map_loop_susp_unit.
    - pose (is0connected_isconnected n.-2 _).
      napply isembedding_pi_psect.
      apply hopf_retraction.
  Qed.

  Definition grp_iso_pi_connected_hspace {n : nat} (X : pType)
    `{IsConnected n X} `{IsHSpace X}
    : GroupIso (pi_group (nat_add n n) X) (pi_group (nat_add n n) (loops (psusp X)))
    := (Build_Equiv _ _ _ (isequiv_pi_connected_hspace X);
        isgrouphom_pi_group_fmap _ (loop_susp_unit X)).

  Example grp_iso_pi_connected_hspace_tr {n : nat} (X : pType)
    `{IsConnected n X} `{IsHSpace X} (p : iterated_loops (S (nat_add n n)) X)
    : grp_iso_pi_connected_hspace X (tr p) = tr (iloops_fun _ (loop_susp_unit X) p) := idpath.

End HSpacePi.

(** * 2. [π_n S^n] *)

Section PinSn.

  Context `{Univalence}.

  (** [π_2 S²] is [π_1 (Ω S²)], which is [π_1 S¹] through the unit. *)
  Definition pi2_s2 : GroupIso (pi_group 1 (psphere 2)) int_group
    := group_iso_compose grp_iso_pi1_s1
         (group_iso_inverse (grp_iso_pi_connected_hspace (n := 0) (psphere 1))).

  Example pi2_s2_apply (a : pi_group 1 (psphere 2))
    : pi2_s2 a
      = grp_iso_pi1_s1 ((group_iso_inverse (grp_iso_pi_connected_hspace (n := 0) (psphere 1))) a)
    := idpath.

  (** From [S^(n+2)] up the unit is an isomorphism on [π_(n+2)], the
      [(n+2)]-sphere being [(n+1)]-connected. *)
  Definition pin_sn (n : nat) : GroupIso (pi_group n (psphere (S n))) int_group.
  Proof.
    destruct n.
    1: exact grp_iso_pi1_s1.
    induction n as [|n IHn].
    1: exact pi2_s2.
    refine (group_iso_compose _ (grp_iso_pi1_pequiv (pequiv_iloops_unfold (S n) _))).
    refine (group_iso_compose IHn _).
    apply group_iso_inverse.
    snapply (grp_iso_pi_connmap _ (loop_susp_unit (psphere (S (S n))))).
    apply (isconnmap_pred_add n.-2).
    rewrite 2 trunc_index_add_succ.
    change (IsConnMap (Tr (n +2+ n)) (loop_susp_unit (psphere (S (S n))))).
    rapply conn_map_loop_susp_unit.
  Defined. (* data: the isomorphism *)

  Example pin_sn_zero : pin_sn 0 = grp_iso_pi1_s1 := idpath.

  Example pin_sn_one : pin_sn 1 = pi2_s2 := idpath.

End PinSn.

(** * 3. The Hopf fibration and [π_3 S²] *)

Section ExactContr.

  (** A homomorphism between trivial groups in an exact sequence is an
      isomorphism. *)
  Local Lemma isequiv_isgroupexact_contr {A B C D : Group} (i : A -> B) (f : B -> C) (g : C -> D)
    `{!IsGroupHom (group_op A) (group_op B) i} `{!IsGroupHom (group_op B) (group_op C) f}
    `{!IsGroupHom (group_op C) (group_op D) g} `{Contr A} `{Contr D}
    (e1 : IsGroupExact (eC := group_unit C) i f) (e2 : IsGroupExact (eC := group_unit D) f g)
    : IsEquiv f.
  Proof.
    apply isequiv_surj_emb.
    - apply BuildIsSurjection. intro c. exact (exact_kernel_image _ _ e2 c (path_contr _ _)).
    - apply isembedding_isinj_hset. intros x y.
      refine (fst (injective_kernel_trivial (eA := group_unit B) (eB := group_unit C) f) _ x y).
      intros b k.
      refine (Trunc_rec _ (exact_kernel_image _ _ e1 b k)).
      intros [a p]. exact (p^ @ ap i (path_contr a (group_unit A)) @ grouphom_unit i).
  Qed.

End ExactContr.

Section Pi3S2.

  Context `{Univalence}.

  (** The Hopf construction on the circle is a family over
      [psusp (psphere 1)], which is [psphere 2]; its projection is the
      Hopf fibration, with the circle as the fibre over the base point. *)
  Definition hopf_pr1 : psigma (hopf_construction (psphere 1)) ->* psphere 2
    := Build_pMap pr1 1.

  Example hopf_pr1_apply (x : psigma (hopf_construction (psphere 1))) : hopf_pr1 x = x.1
    := idpath.

  Definition fiberseq_hopf
    : FiberSeq (psphere 1) (psigma (hopf_construction (psphere 1))) (psphere 2).
  Proof.
    exists hopf_pr1.
    snapply Build_pEquiv'.
    - exact (hfiber_fibration (point (psphere 2)) _).
    - reflexivity.
  Defined. (* data: the fibre sequence *)

  Example i_fiberseq_hopf_apply (x : psphere 1)
    : i_fiberseq fiberseq_hopf x = (North; x) := idpath.

  (** Its total space is [S¹ * S¹], the 3-sphere. *)
  Definition pequiv_hopf_total_s3
    : psigma (hopf_construction (psphere 1)) <~>* psphere 3
    := pequiv_pjoin_sphere 1 1 o*E pequiv_hopf_total_join (psphere 1).

  Example pequiv_hopf_total_s3_pt
    : pequiv_hopf_total_s3 pt = equiv_join_sphere 2 2 (joinl pt) := idpath.

  (** From [π_3] on, [S²] and [S³] have the same homotopy groups: the
      fibre's groups on either side of [π_(n+3)] of the projection
      vanish. *)
  Definition grp_iso_pi_s2_s3 (n : nat)
    : GroupIso (pi_group (S (S n)) (psphere 2)) (pi_group (S (S n)) (psphere 3)).
  Proof.
    refine (group_iso_compose
              (grp_iso_pi1_pequiv (pequiv_iloops_fun (S (S n)) pequiv_hopf_total_s3)) _).
    apply group_iso_inverse.
    refine (Build_Equiv _ _ (pi_group_fmap (S (S n)) hopf_pr1) _; isgrouphom_pi_group_fmap _ _).
    exact (isequiv_isgroupexact_contr _ _ _
             (isgroupexact_pi (i_fiberseq fiberseq_hopf) hopf_pr1 (S (S n)))
             (isgroupexact_pi_base (i_fiberseq fiberseq_hopf) hopf_pr1 (S n))).
  Defined. (* data: the isomorphism *)

  Example grp_iso_pi_s2_s3_apply (n : nat) (a : pi_group (S (S n)) (psphere 2))
    : grp_iso_pi_s2_s3 n a
      = pi_group_fmap (S (S n)) pequiv_hopf_total_s3
          ((Build_Equiv _ _ (pi_group_fmap (S (S n)) hopf_pr1) _)^-1 a)
    := idpath.

  Definition pi3_s2 : GroupIso (pi_group 2 (psphere 2)) int_group
    := group_iso_compose (pin_sn 2) (grp_iso_pi_s2_s3 0).

  Example pi3_s2_apply (a : pi_group 2 (psphere 2))
    : pi3_s2 a = pin_sn 2 (grp_iso_pi_s2_s3 0 a) := idpath.

End Pi3S2.
