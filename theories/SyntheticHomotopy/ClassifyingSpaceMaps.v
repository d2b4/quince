(** The components of the mapping space [B G -> B H]. Under
    univalence they are the conjugacy classes of homomorphisms
    [G -> H]: [B] sends conjugate homomorphisms to homotopic maps, so
    it descends to the quotient by conjugacy; the induced map is
    injective, since a homotopy between [B u] and [B v] gives at the
    base point an element of [H] conjugating [u] into [v]; and it is
    surjective, since every map into the connected [B H] is merely
    pointed and so merely [B] of a homomorphism.

    Re-proved from Coq-HoTT Homotopy.ClassifyingSpace.Maps
    ([groupreps], [groupreps_to_pi0_map_bg],
    [isemb_groupreps_to_pi0_map_bg], as the injectivity
    [isinj_groupreps_to_pi0_map_bg], [issurj_pointed_fun_conn], inlined
    in the proof of surjectivity and not stated,
    [issurj_groupreps_to_pi0_map_bg],
    [isequiv_groupreps_to_pi0_map_bg],
    [equiv_groupreps_to_pi0_map_bg]) onto Quince's [Group],
    [IsGroupHom] and Algebra/NormalClosure's [conj_by], with the
    conjugacy relation of Coq-HoTT Algebra.Groups.Group
    ([conj_grp_homo]): upstream proves surjectivity by composing
    surjections found by typeclass search; here it is direct, through
    SyntheticHomotopy/ClassifyingSpaceHom's [bg_fmap_bg_unfmap].

    Contents:
    1. Conjugate homomorphisms
    2. The map from conjugacy classes to components
    3. Injective and surjective

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ClassifyingSpace.Maps
    (groupreps, groupreps_to_pi0_map_bg, isemb_groupreps_to_pi0_map_bg as
    injectivity, issurj_pointed_fun_conn inlined,
    issurj_groupreps_to_pi0_map_bg, isequiv_groupreps_to_pi0_map_bg,
    equiv_groupreps_to_pi0_map_bg), HoTT.Algebra.Groups.Group (conj_grp_homo);
    commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 241 upstream lines;
    reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Pointed.Core.
From HoTT Require Import Truncations.Core Truncations.SeparatedTrunc Truncations.Connectedness.
From HoTT Require Import Universes.HSet Colimits.Quotient.
From Quince.Hierarchy Require Import AlgebraStructures.
From Quince.Algebra Require Import GroupHom NormalClosure.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace ClassifyingSpaceLoops
  ClassifyingSpaceFunctor ClassifyingSpaceHom ClassifyingSpaceRec2.

Local Open Scope pointed_scope.

Section Components.

  Context `{ua : Univalence} {G H : Group}.

  Local Notation grouphom := {f : G -> H & IsGroupHom (group_op G) (group_op H) f}.
  Local Notation conj := (conj_by (op := group_op H) (inv := group_inv H)).

  Local Instance isgrouphom_grouphom_pr1 (u : grouphom)
    : IsGroupHom (group_op G) (group_op H) u.1
    := u.2.

  (** * 1. Conjugate homomorphisms *)

  (** [u] and [v] are conjugate when some [k] has [u g = k (v g) k⁻¹]
      for every [g]. *)
  Definition grouphom_conj (u v : grouphom) : Type
    := merely {k : H & forall g : G, u.1 g = conj k (v.1 g)}.

  (** The set of representations [G -> H]. *)
  Definition groupreps : Type := Quotient grouphom_conj.

  Example groupreps_class (u : grouphom) : groupreps := class_of grouphom_conj u.

  (** * 2. The map from conjugacy classes to components *)

  Definition bg_fmap_conj (u v : grouphom) (r : grouphom_conj u v)
    : tr (n := 0) (pointed_fun (bg_fmap u.1)) = tr (pointed_fun (bg_fmap v.1)).
  Proof.
    strip_truncations. destruct r as [k r].
    apply ap, path_forall. intro x.
    refine (bg_fmap_homotopic u.1 (conj k o v.1) r x @ _).
    refine (bg_fmap_compose v.1 (conj k) x @ _).
    exact (bg_fmap_conj_by k (bg_fmap v.1 x)).
  Qed.

  Definition groupreps_to_pi0_map_bg
    : groupreps -> Tr 0 (ClassifyingSpace G -> ClassifyingSpace H)
    := Quotient_rec grouphom_conj _ (fun u => tr (pointed_fun (bg_fmap u.1))) bg_fmap_conj.

  Example groupreps_to_pi0_map_bg_class (u : grouphom)
    : groupreps_to_pi0_map_bg (class_of grouphom_conj u) = tr (pointed_fun (bg_fmap u.1))
    := idpath.

  (** * 3. Injective and surjective *)

  (** A homotopy [q] from [B u] to [B v] at the base point conjugates
      [u] into [v]. *)
  Lemma grouphom_conj_of_homotopy (u v : grouphom)
    (q : pointed_fun (bg_fmap u.1) == bg_fmap v.1) (g : G)
    : u.1 g = conj (bloop^-1 (q bbase)) (v.1 g).
  Proof.
    apply (equiv_inj bloop). unfold conj_by.
    refine (_ @ whiskerL _ (bloop_pp _ _) @ bloop_pp _ _).
    refine (_ @ ap011 (fun r s => r @ (bloop (v.1 g) @ s)) (eisretr bloop (q bbase))^
                  (ap inverse (eisretr bloop (q bbase))^ @ (bloop_inv _)^)).
    refine (_ @ concat_pp_p _ _ _). apply moveL_pV.
    refine (whiskerR (ap_bg_fmap_bloop u.1 g)^ _ @ _ @ whiskerL _ (ap_bg_fmap_bloop v.1 g)).
    exact (concat_Ap q (bloop g)).
  Qed.

  Definition isinj_groupreps_to_pi0_map_bg (a b : groupreps)
    : groupreps_to_pi0_map_bg a = groupreps_to_pi0_map_bg b -> a = b.
  Proof.
    revert a b. snapply Quotient_ind2_hprop; [exact _ |].
    intros u v p. apply qglue.
    apply (equiv_path_Tr _ _)^-1 in p. strip_truncations. apply tr.
    exists (bloop^-1 (ap10 p bbase)).
    exact (grouphom_conj_of_homotopy u v (ap10 p)).
  Qed.

  Definition issurj_groupreps_to_pi0_map_bg : IsSurjection groupreps_to_pi0_map_bg.
  Proof.
    apply BuildIsSurjection. intro t. strip_truncations.
    pose proof (merely_path_is0connected (ClassifyingSpace H) (t bbase) bbase) as e.
    strip_truncations. apply tr.
    pose (φ := Build_pMap (A := pClassifyingSpace G) (B := pClassifyingSpace H) t e).
    exists (class_of grouphom_conj (bg_unfmap φ; isgrouphom_bg_unfmap φ)).
    exact (ap tr (path_forall _ _ (bg_fmap_bg_unfmap φ))).
  Qed.

  Global Instance isequiv_groupreps_to_pi0_map_bg : IsEquiv groupreps_to_pi0_map_bg.
  Proof.
    apply isequiv_surj_emb.
    - exact issurj_groupreps_to_pi0_map_bg.
    - apply isembedding_isinj_hset. exact isinj_groupreps_to_pi0_map_bg.
  Qed.

  (** The components of [B G -> B H] are the conjugacy classes of
      homomorphisms [G -> H]. *)
  Definition equiv_groupreps_to_pi0_map_bg
    : groupreps <~> Tr 0 (ClassifyingSpace G -> ClassifyingSpace H)
    := Build_Equiv _ _ groupreps_to_pi0_map_bg _.

  Example equiv_groupreps_to_pi0_map_bg_class (u : grouphom)
    : equiv_groupreps_to_pi0_map_bg (class_of grouphom_conj u) = tr (pointed_fun (bg_fmap u.1))
    := idpath.

End Components.
