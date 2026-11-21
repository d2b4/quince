(** The moduli type of coherent H-space structures. Paths between
    H-space structures are homotopies between their operations that
    respect the unit laws ([equiv_path_ishspace]). Coherent H-space
    structures on [A] are pointed sections of the evaluation fibration
    [ev A] ([equiv_iscohhspace_psect]); when [A] is a left-invertible
    coherent H-space, [ev A] is trivial ([hspace_ev_trivialization]),
    and the coherent H-space structures on [A] are the pointed maps
    [A ->* (A ->** A)] ([equiv_cohhspace_ppmap]).

    This generalizes a formula of Arkowitz–Curjel and Copeland for
    spaces; it is Theorem 2.27 of Buchholtz, Christensen, Taxerås Flaten
    and Rijke, "Central H-spaces and banded types", arXiv:2301.02636v1
    (page 9), there with the smash–hom adjunction as a last step, which
    is not stated here.

    Adapted from Coq-HoTT (commit fd312335), module
    Homotopy.HSpace.Moduli (lines 1–137 of 226); the Coq-HoTT
    contributors. The module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, with
    upstream's proofs, over HSpace's [IsHSpace], whose operation is
    Quince's [Mult]. HSpaceUpgrade has the rest of the module.

    Contents:
    1. Paths between H-space structures
    2. Sections of evaluation fibrations
    3. Coherent H-space structures as pointed maps
    4. Examples

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.HSpace.Moduli (lines 1–137:
    path_ishspace_type, equiv_path_ishspace, equiv_iscohhspace_psect,
    equiv_pmap_hspace, equiv_map_pmap_hspace, pequiv_map_pmap_hspace,
    hspace_ev_trivialization, equiv_cohhspace_ppmap); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 120 upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.pEquiv.
From Quince.Hierarchy Require Import Operations Notations.
From Quince.SyntheticHomotopy Require Import HSpace HSpaceCoherent
  HSpacePointwise PointedSection EvaluationFibration.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope hierarchy_scope.

(** * 1. Paths between H-space structures *)

(** Paths between H-space structures correspond to homotopies between
    the underlying binary operations which respect the identities. This
    is the type of the latter. *)
Definition path_ishspace_type {X : pType} (mu nu : IsHSpace X) : Type.
Proof.
  destruct mu as [mu mu_lid mu_rid], nu as [nu nu_lid nu_rid].
  refine { h : forall x0 x1, mu x0 x1 = nu x0 x1 & prod (forall x:X, _) (forall x:X, _) }.
  - exact (mu_lid x = h pt x @ nu_lid x).
  - exact (mu_rid x = h x pt @ nu_rid x).
Defined. (* computes: equiv_path_ishspace unfolds it *)

(** Transport of left and right identities of binary operations along
    paths between the underlying functions. *)
Local Definition transport_binop_lr_id `{Funext} {X : Type} {x : X}
  {mu nu : X -> X -> X} `{mu_lid : forall y, mu x y = y}
  `{mu_rid : forall y, mu y x = y} (p : mu = nu)
  : transport (fun m : X -> X -> X =>
                 (forall y, m x y = y) * (forall y, m y x = y))
      p (mu_lid, mu_rid)
    = (fun y => (ap100 p _ _)^ @ mu_lid y,
         fun y => (ap100 p _ _)^ @ mu_rid y).
Proof.
  induction p; cbn.
  apply path_prod'; funext y.
  all: exact (concat_1p _)^.
Defined. (* data: a path, used by equiv_path_ishspace *)

(** Characterization of paths between H-space structures. *)
Definition equiv_path_ishspace `{Funext} {X : pType} (mu nu : IsHSpace X)
  : path_ishspace_type mu nu <~> (mu = nu).
Proof.
  destruct mu as [mu mu_lid mu_rid], nu as [nu nu_lid nu_rid];
    unfold path_ishspace_type.
  nrefine (equiv_ap_inv' issig_ishspace _ _ oE _).
  nrefine (equiv_path_sigma _ _ _ oE _); cbn.
  apply (equiv_functor_sigma' (equiv_path_arrow2 _ _)); intro h; cbn.
  nrefine (equiv_concat_l _ _ oE _).
  1: apply transport_binop_lr_id.
  nrefine (equiv_path_prod _ _ oE _); cbn.
  apply equiv_functor_prod';
    nrefine (equiv_path_forall _ _ oE _);
    apply equiv_functor_forall_id; intro x.
  all: nrefine (equiv_moveR_Vp _ _ _ oE _);
    apply equiv_concat_r;
    apply whiskerR; symmetry;
    apply ap100_path_arrow2.
Defined. (* data: an equivalence *)

(** * 2. Sections of evaluation fibrations *)

(** Coherent H-space structures on a pointed type are pointed sections
    of the evaluation fibration [ev A]. *)
Definition equiv_iscohhspace_psect `{Funext} (A : pType)
  : IsCohHSpace A <~> pSect (ev A).
Proof.
  refine (issig_psect (ev A) oE _^-1%equiv oE (issig_iscohhspace A)^-1%equiv).
  unfold Mult.
  apply equiv_functor_sigma_id; intro mu.
  apply (equiv_functor_sigma' (equiv_apD10 _ _ _)); intro H1; cbn.
  apply equiv_functor_sigma_id; intro H2; cbn.
  refine (equiv_path_inverse _ _ oE _).
  apply equiv_concat_r.
  apply concat_p1.
Defined. (* data: an equivalence, used by equiv_cohhspace_ppmap *)

(** When [A] is a left-invertible H-space, the family
    [fun a => B ->* [A, a]] is trivial. *)
Lemma equiv_pmap_hspace `{Funext} {A B : pType}
  (a : A) `{IsHSpace A} `{!IsEquiv (mult a)}
  : (B ->* A) <~> (B ->* [A, a]).
Proof.
  napply pequiv_pequiv_postcompose.
  rapply pequiv_hspace_left_op.
Defined. (* data: an equivalence *)

Proposition equiv_map_pmap_hspace `{Funext} {A B : pType}
  `{IsHSpace A} `{forall a : A, IsEquiv (mult a)}
  : (B ->* A) * A <~> (B -> A).
Proof.
  transitivity {a : A & {f : B -> A & f pt = a}}.
  2: exact (equiv_sigma_contr _ oE (equiv_sigma_symm _)^-1%equiv).
  refine (_ oE (equiv_sigma_prod0 _ _)^-1%equiv oE equiv_prod_symm _ _).
  apply equiv_functor_sigma_id; intro a.
  exact ((issig_pmap B [A, a])^-1%equiv oE equiv_pmap_hspace a).
Defined. (* data: an equivalence *)

(** [equiv_map_pmap_hspace] is pointed when [B] is [A] ([selfmaps A] is
    pointed at [idmap]): a pointed equivalence between the domains of
    [psnd : (A ->* A) * A ->* A] and [ev A]. *)
Proposition pequiv_map_pmap_hspace `{Funext} {A : pType}
  `{IsHSpace A} `{forall a : A, IsEquiv (mult a)}
  : [(A ->* A) * A, (pmap_idmap, pt)] <~>* selfmaps A.
Proof.
  snapply Build_pEquiv'.
  1: exact equiv_map_pmap_hspace.
  cbn.
  exact (path_forall _ _ hspace_left_identity).
Defined. (* data: a pointed equivalence *)

(** When [A] is coherent, [pequiv_map_pmap_hspace] is a pointed
    equivalence over [A], a trivialization of [ev A]. *)
Proposition hspace_ev_trivialization `{Funext} {A : pType}
  `{IsCoherent A} `{forall a : A, IsEquiv (mult a)}
  : ev A o* pequiv_map_pmap_hspace ==* psnd (A:=[A ->* A, pmap_idmap]).
Proof.
  snapply Build_pHomotopy.
  { intros [f x]; cbn.
    exact (ap _ (dpoint_eq f) @ hspace_right_identity _). }
  cbn.
  refine (concat_1p _ @ _^).
  refine (concat_p1 _ @ concat_p1 _ @ _).
  refine (ap10_path_forall _ _ _ _ @ _).
  exact iscoherent.
Defined. (* data: a pointed homotopy *)

(** * 3. Coherent H-space structures as pointed maps *)

Theorem equiv_cohhspace_ppmap `{Funext} {A : pType}
  `{IsCoherent A} `{forall a : A, IsEquiv (mult a)}
  : IsCohHSpace A <~> (A ->* (A ->** A)).
Proof.
  refine (_ oE equiv_iscohhspace_psect A).
  refine (_ oE (equiv_pequiv_pslice_psect _ _ _ hspace_ev_trivialization^*)^-1%equiv).
  refine (_ oE equiv_psect_psnd (A:=[A ->* A, pmap_idmap])).
  refine (pequiv_pequiv_postcompose _); symmetry.
  rapply pequiv_hspace_left_op.
Defined. (* data: an equivalence *)

(** * 4. Examples *)

(** Every H-space structure has the reflexive homotopy to itself. *)
Example path_ishspace_type_refl `{Funext} (A : pType) (mu : IsHSpace A)
  : path_ishspace_type mu mu.
Proof.
  destruct mu as [m l r].
  exact (fun _ _ => idpath; (fun x => (concat_1p _)^, fun x => (concat_1p _)^)).
Defined. (* computes: a homotopy, as data *)

(** The section of [ev A] given by a coherent H-space structure is left
    multiplication. *)
Example equiv_iscohhspace_psect_value `{Funext} (A : pType)
  (c : IsCohHSpace A) (a b : A)
  : (equiv_iscohhspace_psect A c).1 a b
    = @mult A (@hspace_op A (ishspace_cohhspace A c)) a b
  := idpath.

(** The trivialization sends [(f, x)] to [x] times [f]. *)
Example equiv_map_pmap_hspace_value `{Funext} {A B : pType} `{IsHSpace A}
  `{forall a : A, IsEquiv (mult a)} (f : B ->* A) (a : A) (b : B)
  : equiv_map_pmap_hspace (f, a) b = a * f b
  := idpath.

Example pequiv_map_pmap_hspace_value `{Funext} {A : pType} `{IsHSpace A}
  `{forall a : A, IsEquiv (mult a)} (f : A ->* A) (x : A)
  : pequiv_map_pmap_hspace (f, x) = (fun b => x * f b)
  := idpath.
