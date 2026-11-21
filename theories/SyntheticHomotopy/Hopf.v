(** The Hopf construction. For a pointed type [X] with an H-space
    structure whose left multiplications [x * -] are equivalences, the
    family over [psusp X] that is [X] at both poles and glues along
    [merid x] by [x * -] ([hopf_construction], the HoTT Book's
    Definition 8.5.6, first edition, p. 282). When the right
    multiplications are equivalences too, its total space is the join
    [X * X] ([pequiv_hopf_total_join], the Book's Lemma 8.5.7, p. 283).
    The Book takes [X] connected, which makes both multiplications
    equivalences (its Lemma 8.5.5). Its connecting map
    [loops (psusp X) ->* X] is a retraction of the loop–suspension unit
    ([hopf_retraction]), so for an [m+1]-connected H-space the unit
    inverts [(m +2+ m)+1]-truncation ([freudenthal_hspace'],
    [freudenthal_hspace]), one degree more than Freudenthal's theorem
    gives, and an [(m+1 +2+ m+1)+1]-truncated, [m+2]-connected H-space
    is the truncation of the loops of its suspension ([licata_finster],
    generalising the main lemma of the proof of Licata and Finster's
    Theorem 4.3, [‖Ω (Σ A)‖₁ ≃ A] for a 0-connected 1-type [A] with an
    h-structure: "Eilenberg-MacLane Spaces in Homotopy Type Theory",
    LICS 2014, authors' PDF, p. 6).

    Re-proved from Coq-HoTT (commit fd312335), module Homotopy.Hopf,
    lines 1–137 without [isequiv_Pi_connected_hspace] and
    [grp_iso_Pi_connected_hspace], which need homotopy groups along
    connected maps and are in SyntheticHomotopy/PiSpheresHopf; the Coq-HoTT
    contributors. The left multiplication [x *.] is [mult x], on
    SyntheticHomotopy/HSpace's [IsHSpace]; the pointed suspension, its
    unit and Freudenthal's connectivity are SyntheticHomotopy/PointedSusp's;
    the join is SyntheticHomotopy/JoinCore's [JoinT], a pushout as
    upstream's [Join]; Pointed/pModality's [pequiv_O_inverts] (loaded,
    not importable) is written out with Hierarchy/PointedTrunc's
    [ptr_fmap].

    Contents:
    1. The Hopf construction
    2. Its total space
    3. The retraction of the unit
    4. Freudenthal for H-spaces and Licata–Finster

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.Hopf (lines 1–137:
    hopf_construction, pequiv_hopf_total_join, transport_hopf_construction,
    hopf_retraction, freudenthal_hspace', freudenthal_hspace, licata_finster;
    not isequiv_Pi_connected_hspace, grp_iso_Pi_connected_hspace); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 102 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.
From HoTT Require Import Colimits.Pushout.
From HoTT Require Import Truncations.Core Truncations.Connectedness Truncations.SeparatedTrunc.
From HoTT Require Import Modalities.Descent.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import ConnectingMap.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.SyntheticHomotopy Require Import HSpace HSpaceHomotopy PointedSusp JoinCore.

Local Open Scope pointed_scope.
Local Open Scope trunc_scope.
Local Open Scope hierarchy_scope.

(** * 1. The Hopf construction *)

(** [X] at both poles, glued along [merid x] by [x * -]. *)
Definition hopf_construction `{Univalence} (X : pType)
  `{IsHSpace X} `{forall a : X, IsEquiv (mult a)}
  : pFam (psusp X).
Proof.
  srapply Build_pFam.
  - apply (Susp_rec (Y:=Type) X X).
    exact (fun x => path_universe (mult x)).
  - simpl. exact pt.
Defined. (* data: a pointed family, computed with *)

(** The fibre over [North] is [X], pointed at its point. *)
Example hopf_construction_north `{Univalence} (X : pType)
  `{IsHSpace X} `{forall a : X, IsEquiv (mult a)}
  : hopf_construction X North = X :> Type := idpath.

(** Transport along [merid x] is left multiplication by [x]. *)
Lemma transport_hopf_construction `{Univalence} {X : pType}
  `{IsHSpace X} `{forall a : X, IsEquiv (mult a)}
  : forall x y : X, transport (hopf_construction X) (merid x) y = x * y.
Proof.
  intros x y.
  transport_to_ap.
  refine (ap (fun z => transport idmap z y) _ @ _).
  1: apply Susp_rec_beta_merid.
  apply transport_path_universe.
Defined. (* data: a path, composed by later proofs *)

(** * 2. Its total space *)

(** The total space is the join [X * X]; it sends [(x; y)] in the fibre
    over a meridian's ends to [(y, x * y)]. *)
Definition pequiv_hopf_total_join `{Univalence} (X : pType)
  `{IsHSpace X} `{forall a : X, IsEquiv (mult a)}
  `{forall a : X, IsEquiv (fun x : X => x * a)}
  : psigma (hopf_construction X) <~>* pjoin X X.
Proof.
  snapply Build_pEquiv'.
  { refine (_ oE equiv_pod_flatten (f := const_tt X) (g := const_tt X)
    (@Build_poDescent _ _ _ (const_tt X) (const_tt X)
    (Unit_ind (pointed_type X)) (Unit_ind (pointed_type X))
    (fun x => Build_Equiv _ _ (mult x) _))).
    snapply equiv_pushout.
    { cbn. refine (equiv_sigma_prod0 _ _ oE _ oE equiv_sigma_symm0 _ _).
      snapply equiv_functor_sigma_id.
      intros x.
      exact (Build_Equiv _ _ (fun y : X => y * x) _). }
    1,2: exact (equiv_contr_sigma (Unit_ind (pointed_type X))).
    1,2: reflexivity. }
  reflexivity.
Defined. (* data: a pointed equivalence *)

(** The base point [(North; pt)] goes to [joinl pt]. *)
Example pequiv_hopf_total_join_pt `{Univalence} (X : pType)
  `{IsHSpace X} `{forall a : X, IsEquiv (mult a)}
  `{forall a : X, IsEquiv (fun x : X => x * a)}
  : pequiv_hopf_total_join X pt = joinl pt := idpath.

(** * 3. The retraction of the unit *)

(** The connecting map of the Hopf construction is a retraction of
    [loop_susp_unit X] (Buchholtz, Christensen, Taxerås Flaten and
    Rijke, "Central H-spaces and banded types", arXiv 2301.02636v1,
    Proposition 2.15, p. 7; upstream cites it as Proposition 2.19). *)
Proposition hopf_retraction `{Univalence} (X : pType)
  `{IsHSpace X} `{forall a : X, IsEquiv (mult a)}
  : connecting_map_family (hopf_construction X) o* loop_susp_unit X
    ==* pmap_idmap.
Proof.
  napply hspace_phomotopy_from_homotopy.
  1: assumption.
  intro x; cbn.
  refine (transport_pp _ _ _ _ @ _); unfold dpoint.
  apply moveR_transport_V.
  refine (transport_hopf_construction _ _
            @ _ @ (transport_hopf_construction _ _)^).
  exact (hspace_right_identity _ @ (hspace_left_identity _)^).
Defined. (* data: a pointed homotopy *)

(** * 4. Freudenthal for H-spaces and Licata–Finster *)

(** For an [m+1]-connected left-invertible H-space the unit inverts
    [(m +2+ m)+1]-truncation: it is [m +2+ m]-connected by Freudenthal,
    and has the retraction above. *)
Definition freudenthal_hspace' `{Univalence}
  {m : trunc_index} (X : pType) `{IsConnected m.+1 X}
  `{IsHSpace X} `{forall a : X, IsEquiv (mult a)}
  : O_inverts (Tr (m +2+ m).+1) (loop_susp_unit X).
Proof.
  set (r := connecting_map_family (hopf_construction X)).
  napply (OO_inverts_conn_map_factor_conn_map _ (m +2+ m) _ r).
  2, 4: exact _.
  1: apply O_lex_leq_Tr.
  rapply (conn_map_homotopic _ equiv_idmap (r o loop_susp_unit X)).
  symmetry.
  napply hopf_retraction.
Defined. (* data: an equivalence on truncations *)

(** For [m >= -1] left-invertibility follows from connectivity. *)
Definition freudenthal_hspace `{Univalence}
  {m : trunc_index} (X : pType) `{IsConnected m.+2 X}
  `{IsHSpace X}
  : O_inverts (Tr (m.+1 +2+ m.+1).+1) (loop_susp_unit X).
Proof.
  pose (is0connected_isconnected m _).
  exact (freudenthal_hspace' (m:=m.+1) X).
Defined. (* data: an equivalence on truncations *)

(** An [m+2]-connected, [k]-truncated H-space, [k = (m+1 +2+ m+1)+1],
    is the [k]-truncation of the loops of its suspension; Licata and
    Finster's case is [m = -2]. *)
Definition licata_finster `{Univalence}
  {m : trunc_index} (X : pType) `{IsConnected m.+2 X}
  (k := (m.+1 +2+ m.+1).+1) `{IsHSpace X} `{IsTrunc k X}
  : X <~>* pTr k (loops (psusp X)).
Proof.
  refine (_ o*E pequiv_ptr (n:=k)).
  snapply Build_pEquiv.
  1: exact (ptr_fmap k (loop_susp_unit X)).
  exact (freudenthal_hspace X).
Defined. (* data: the equivalence *)

(** It sends [x] to the truncation of [merid x @ (merid pt)^]. *)
Example licata_finster_apply `{Univalence} {m : trunc_index} (X : pType)
  `{IsConnected m.+2 X} `{IsHSpace X} `{IsTrunc (m.+1 +2+ m.+1).+1 X} (x : X)
  : licata_finster X x = tr (merid x @ (merid pt)^) := idpath.
