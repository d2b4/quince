(** The loops of the classifying space. Under univalence, the loops of
    [B G] at its base point are the elements of [G]: [bloop] is an
    equivalence [G <~> loops (B G)], by the encode–decode method. The
    family of codes sends the base point to the set [G] and the loop of
    [g] to the path of the equivalence [t ↦ t g]; encoding a loop
    transports the unit along it, and decoding is defined by induction
    into a family of sets. Since [bloop] takes products to
    concatenations, it is an isomorphism of groups from [G] to the
    fundamental group of [B G]; and [B G] is an ∞-group of
    Algebra/OoGroup whose elements are those of [G].

    Re-proved from Coq-HoTT Homotopy.ClassifyingSpace.Core (section
    [EncodeDecode]: [codes], [encode], [codes_transport], [decode],
    [decode_encode], [isequiv_bloop], [equiv_g_loops_bg],
    [grp_iso_g_pi1_bg]) onto Quince's [Group], [GroupIso] and [Pi1];
    the ∞-group is original.

    Contents:
    1. Codes
    2. Encode and decode
    3. The fundamental group of [B G]
    4. [B G] as an ∞-group

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.ClassifyingSpace.Core (section
    EncodeDecode: codes, encode, codes_transport, decode, decode_encode,
    isequiv_bloop, equiv_g_loops_bg, grp_iso_g_pi1_bg); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 773 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops.
From HoTT Require Import Truncations.Core Truncations.Connectedness Universes.TruncType.
From Quince.Hierarchy Require Import Monoid AlgebraStructures.
From Quince.Algebra Require Import GroupHom SubgroupFactor OoGroup.
From Quince.SyntheticHomotopy Require Import ClassifyingSpace Pi1.

Local Open Scope pointed_scope.

Section EncodeDecode.

  Context `{Univalence} {G : Group}.

  Local Notation "g * h" := (group_op G g h).

  (** * 1. Codes *)

  (** Right multiplication by [g], an equivalence. *)
  Definition group_mul_r_equiv (g : G) : G <~> G.
  Proof.
    snapply (equiv_adjointify (fun t => t * g) (fun t => t * group_inv G g)).
    - intro t. refine ((sg_assoc _ _ _)^ @ _).
      exact (ap (group_op G t) (group_inv_l g) @ monoid_unit_r t).
    - intro t. refine ((sg_assoc _ _ _)^ @ _).
      exact (ap (group_op G t) (group_inv_r g) @ monoid_unit_r t).
  Defined. (* data: an equivalence, computed with *)

  Example group_mul_r_equiv_apply (g t : G) : group_mul_r_equiv g t = t * g := idpath.

  Definition bg_codes : ClassifyingSpace G -> HSet.
  Proof.
    snapply (ClassifyingSpace_rec HSet (Build_HSet G)); [exact _ .. | |].
    - intro g. exact (path_trunctype (group_mul_r_equiv g)).
    - intros g h. cbn beta.
      refine ((path_trunctype_pp _ _)^ @ _).
      apply ap, path_equiv, path_forall. intro t.
      exact (sg_assoc _ _ _)^.
  Defined. (* data: the family of codes, computed on bbase *)

  Example bg_codes_bbase : trunctype_type (bg_codes bbase) = G := idpath.

  Definition bg_codes_transport (g t : G)
    : transport bg_codes (bloop g) t = t * g.
  Proof.
    refine (transport_idmap_ap _ (bloop g) t @ _).
    refine (_ @ transport_path_universe (group_mul_r_equiv g) t).
    apply (transport2 idmap).
    refine (ap_compose bg_codes trunctype_type (bloop g) @ _).
    refine (ap (ap trunctype_type) (ClassifyingSpace_rec_beta_bloop _ _ _ _ g) @ _).
    apply ap_trunctype.
  Qed.

  Definition bg_codes_transport_V (g t : G)
    : transport bg_codes (bloop g)^ t = t * group_inv G g.
  Proof.
    snapply (moveR_transport_V (fun x => trunctype_type (bg_codes x))). symmetry.
    exact (bg_codes_transport g _ @ eisretr (group_mul_r_equiv g) t).
  Qed.

  (** * 2. Encode and decode *)

  Definition bg_encode (b : ClassifyingSpace G) (p : bbase = b) : bg_codes b
    := transport bg_codes p (group_unit G).

  Definition bg_decode : forall b : ClassifyingSpace G, bg_codes b -> bbase = b.
  Proof.
    snapply ClassifyingSpace_ind_hset; [exact _ | exact bloop |].
    intro g. apply path_forall. intro t.
    refine (transport_arrow (bloop g) bloop t @ _).
    refine (transport_paths_r _ _ @ _).
    refine (ap (fun s => bloop s @ bloop g) (bg_codes_transport_V g t) @ _).
    refine (bloop_pp _ _ @ ap bloop _).
    exact (eisretr (group_mul_r_equiv g) t).
  Defined. (* data: the decoding map, computing to bloop on bbase *)

  Example bg_decode_bbase (g : G) : bg_decode bbase g = bloop g := idpath.

  Definition bg_decode_encode (b : ClassifyingSpace G) (p : bbase = b)
    : bg_decode b (bg_encode b p) = p.
  Proof. destruct p. exact bloop_id. Qed.

  Global Instance isequiv_bloop : IsEquiv (@bloop G).
  Proof.
    snapply (isequiv_adjointify bloop (bg_encode bbase)).
    - exact (bg_decode_encode bbase).
    - intro g. exact (bg_codes_transport g _ @ monoid_unit_l g).
  Qed.

  (** The defining property of [B G]: its loops are the elements of [G]. *)
  Definition equiv_g_loops_bg : G <~> loops (pClassifyingSpace G)
    := Build_Equiv _ _ bloop _.

  Example equiv_g_loops_bg_apply (g : G) : equiv_g_loops_bg g = bloop g := idpath.

  (** * 3. The fundamental group of [B G] *)

  Definition grp_iso_g_pi1_bg : GroupIso G (Pi1 (pClassifyingSpace G)).
  Proof.
    exists (equiv_tr 0 (loops (pClassifyingSpace G)) oE equiv_g_loops_bg).
    split. intros g h. exact (ap tr (bloop_pp g h)^).
  Defined. (* data: an isomorphism, computed with *)

  Example grp_iso_g_pi1_bg_apply (g : G) : grp_iso_g_pi1_bg g = tr (bloop g) := idpath.

End EncodeDecode.

(** * 4. [B G] as an ∞-group *)

Definition group_to_oogroup (G : Group) : ooGroup
  := Build_ooGroup (pClassifyingSpace G) _.

Example group_to_oogroup_space (G : Group)
  : classifying_space (group_to_oogroup G) = pClassifyingSpace G := idpath.

Definition equiv_group_to_oogroup `{Univalence} (G : Group)
  : G <~> group_type (group_to_oogroup G)
  := equiv_g_loops_bg.

Example equiv_group_to_oogroup_apply `{Univalence} (G : Group) (g : G)
  : (equiv_group_to_oogroup G g : point _ = point _) = bloop g := idpath.

(** Its multiplication is that of [G]. *)
Definition equiv_group_to_oogroup_op `{Univalence} (G : Group) (g h : G)
  : equiv_group_to_oogroup G (group_op G g h)
    = equiv_group_to_oogroup G g @ equiv_group_to_oogroup G h
  := (bloop_pp g h)^.
