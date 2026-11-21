(** Whitehead's principle for truncated types (HoTT Book 8.8). A map
    that is a bijection on components and an equivalence on loops at
    every point is an equivalence (8.8.1, 8.8.2); between 0-connected
    pointed types the loops at the base point are enough; and between
    [n]-truncated types a map that is a bijection on components and an
    isomorphism on every homotopy group [π_(k+1)], at every base point,
    is an equivalence (8.8.3).

    Re-proved from Coq-HoTT Homotopy.WhiteheadsPrinciple
    ([isequiv_issurj_tr0_isequiv_ap], [isequiv_isbij_tr0_isequiv_loops],
    [isequiv_is0connected_isequiv_loops], [whiteheads_principle]) onto
    Quince's loop functor [ploops_fun] and homotopy groups [pi_fmap]:
    upstream states the hypotheses with WildCat's [fmap loops] and
    [fmap (Pi k.+1)] and moves between [π_(k+1) (Ω X)] and [π_(k+2) X]
    with [pi_loops] and [fmap_pi_loops]; here that step is the
    truncation of [iloops_unfold] and its naturality
    (SyntheticHomotopy/LoopsFunctor).

    Contents:
    1. Bijective on components and on loops (8.8.1, 8.8.2)
    2. The 0-connected case
    3. Truncated Whitehead's principle (8.8.3)

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.WhiteheadsPrinciple
    (isequiv_issurj_tr0_isequiv_ap, isequiv_isbij_tr0_isequiv_loops,
    isequiv_is0connected_isequiv_loops, whiteheads_principle); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 114 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types HFiber Pointed.Core Pointed.Loops.
From HoTT Require Import Truncations.Core Truncations.SeparatedTrunc Truncations.Connectedness.
From Quince.Hierarchy Require Import PointedMap.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.Algebra Require Import OoGroup.
From Quince.SyntheticHomotopy Require Import LoopsFunctor HomotopyGroup.

Local Open Scope pointed_scope.

(** * 1. Bijective on components and on loops (8.8.1, 8.8.2) *)

(** On loops at a point, [ploops_fun] of the map pointed there is [ap]. *)
Example ploops_fun_from_point {A B : Type} (f : A -> B) (x : A) (p : x = x)
  : ploops_fun (pmap_from_point f x) p = 1^ @ (ap f p @ 1) := idpath.

Definition isequiv_issurj_tr0_isequiv_ap `{Univalence} {A B : Type} (f : A -> B)
  {i : IsSurjection (Trunc_functor 0 f)} {ii : forall x y, IsEquiv (@ap _ _ f x y)}
  : IsEquiv f.
Proof.
  apply (equiv_isequiv_ap_isembedding f)^-1 in ii.
  srapply isequiv_surj_emb.
  srapply BuildIsSurjection.
  intro b.
  pose proof (@center _ (i (tr b))) as p.
  revert p. apply Trunc_functor. apply sig_ind. srapply Trunc_ind.
  intros a p.
  apply (equiv_path_Tr _ _)^-1 in p.
  strip_truncations.
  exact (a; p).
Defined. (* data: an equivalence *)

Definition isequiv_isbij_tr0_isequiv_loops `{Univalence} {A B : Type} (f : A -> B)
  {i : IsEquiv (Trunc_functor 0 f)}
  {ii : forall x, IsEquiv (ploops_fun (pmap_from_point f x))}
  : IsEquiv f.
Proof.
  srapply (isequiv_issurj_tr0_isequiv_ap f).
  intros x y.
  apply isequiv_inhab_codomain.
  intro p.
  apply (ap (@tr 0 _)) in p.
  apply (@equiv_inj _ _ _ i (tr x) (tr y)) in p.
  apply (equiv_path_Tr _ _)^-1 in p.
  strip_truncations.
  destruct p.
  exact (isequiv_homotopic _ (H := ii x) (fun _ => concat_1p _ @ concat_p1 _)).
Defined. (* data: an equivalence *)

(** * 2. The 0-connected case *)

(** Between 0-connected pointed types the loops at the base point are
    enough. *)
Definition isequiv_is0connected_isequiv_loops `{Univalence} {A B : pType}
  `{IsConnected 0 A} `{IsConnected 0 B} (f : A ->* B) (e : IsEquiv (ploops_fun f))
  : IsEquiv f.
Proof.
  apply isequiv_isbij_tr0_isequiv_loops.
  1: apply isequiv_contr_contr.
  rapply conn_point_elim.
  snrefine (isequiv_homotopic
              ((fun q => point_eq f @ (q @ (point_eq f)^)) o ploops_fun f) _).
  - exact (isequiv_compose (ploops_fun f) _).
  - intro r. cbn. unfold loops_fun. cbn.
    refine (_ @ concat_1p _ @ concat_p1 _).
    hott_simpl.
Defined. (* data: an equivalence *)

(** * 3. Truncated Whitehead's principle (8.8.3) *)

(** [π_(n+1) X] is [π_n (Ω X)], by the truncation of [iloops_unfold]. *)
Definition pi_pset_unfold (n : nat) (X : pType) : pi_pset (S n) X -> pi_pset n (loops X)
  := Trunc_functor 0 (iloops_unfold n X).

Example pi_pset_unfold_tr (n : nat) (X : pType) (p : iterated_loops (S n) X)
  : pi_pset_unfold n X (tr p) = tr (iloops_unfold n X p) := idpath.

Global Instance isequiv_pi_pset_unfold (n : nat) (X : pType) : IsEquiv (pi_pset_unfold n X) := _.

Section Whitehead.

  Context `{Funext}.

  (** The unfolding is natural: [π_n (Ω f)] after it is [π_(n+1) f]. *)
  Lemma pi_pset_unfold_natural (n : nat) {X Y : pType} (f : X ->* Y) (a : pi_pset (S n) X)
    : pi_fmap n (ploops_fun f) (pi_pset_unfold n X a) = pi_pset_unfold n Y (pi_fmap (S n) f a).
  Proof.
    strip_truncations. exact (ap tr (ap10 (ap pointed_fun (iloops_unfold_natural n f)) a)^).
  Qed.

  Definition isequiv_pi_fmap_ploops_fun (n : nat) {X Y : pType} (f : X ->* Y)
    `{IsEquiv _ _ (pi_fmap (S n) f)} : IsEquiv (pi_fmap n (ploops_fun f))
    := isequiv_commsq (pi_fmap (S n) f) (pi_fmap n (ploops_fun f)) (pi_pset_unfold n X)
         (pi_pset_unfold n Y) (fun a => (pi_pset_unfold_natural n f a)^).

  (** Homotopic pointed maps act alike on homotopy groups. *)
  Lemma pi_fmap_phomotopic (n : nat) {X Y : pType} {f g : X ->* Y} (h : f ==* g)
    : pi_fmap n f == pi_fmap n g.
  Proof. intro a. destruct (path_pforall h). reflexivity. Qed.

End Whitehead.

Definition whiteheads_principle `{Univalence} {A B : Type} {f : A -> B}
  (n : trunc_index) {H0 : IsTrunc n A} {H1 : IsTrunc n B}
  {i : IsEquiv (Trunc_functor 0 f)}
  {ii : forall (x : A) (k : nat), IsEquiv (pi_fmap (S k) (pmap_from_point f x))}
  : IsEquiv f.
Proof.
  revert A B H0 H1 f i ii.
  induction n as [| n IHn].
  1: intros; apply isequiv_contr_contr.
  intros A B H0 H1 f i ii.
  apply isequiv_isbij_tr0_isequiv_loops; [exact i |].
  intro x.
  snrefine (isequiv_homotopic (@ap _ _ f x x) _).
  2: intro p; exact (concat_1p _ @ concat_p1 _)^.
  nrefine (IHn (x = x) (f x = f x) _ _ (@ap _ _ f x x) _ _); [exact _ | exact _ | |].
  - refine (isequiv_homotopic _ (H := ii x O) _).
    intro a; strip_truncations. exact (ap tr (concat_1p _ @ concat_p1 _)).
  - intros p k; revert p.
    assert (h3 : forall (y : A) (q : x = y),
               IsEquiv (pi_fmap (S k) (pmap_from_point (@ap _ _ f x y) q))).
    2: exact (h3 x).
    intros y q. destruct q.
    pose proof (ii x (S k)).
    refine (isequiv_homotopic _ (H := isequiv_pi_fmap_ploops_fun (S k) (pmap_from_point f x)) _).
    apply pi_fmap_phomotopic. snapply Build_pHomotopy.
    + intro p; exact (concat_1p _ @ concat_p1 _).
    + reflexivity.
Defined. (* data: an equivalence *)
