(** Suspension prespectra, the sphere prespectrum and connective
    prespectra. The suspension prespectrum of a pointed type [A] has the
    iterated suspensions [psusp_iter n A] as its levels, glued by the
    unit of the loop–suspension adjunction, so that its structure maps
    are the identity up to pointed homotopy; a pointed map gives a map of
    suspension prespectra. The sphere prespectrum is the suspension
    prespectrum of [psphere 0], with the spheres as its levels. A
    prespectrum is connective when its level [n] is [(n-1)]-connected;
    every suspension prespectrum is, the sphere prespectrum among them.

    Adapted from agda-unimath (commit 75518656), modules
    synthetic-homotopy-theory.suspension-prespectra
    ([suspension-Prespectrum]),
    synthetic-homotopy-theory.sphere-prespectrum
    ([sphere-Prespectrum]),
    synthetic-homotopy-theory.connective-prespectra
    ([is-connective-Prespectrum], [is-prop-is-connective-Prespectrum])
    and synthetic-homotopy-theory.connective-spectra
    ([is-connective-Spectrum]); the agda-unimath contributors.
    Restated: upstream asks level [n] to be [n]-connected, which no
    suspension prespectrum is at level [0] when [A] is not connected
    (the sphere prespectrum's [Bool], for one); here it is
    [(n-1)]-connected, so that the homotopy groups vanish in negative
    degrees. Upstream glues the suspension prespectrum by the adjoint of
    the identity, here by the unit, which is that adjoint up to the
    identity law of the loops functor. A connective spectrum is a
    spectrum whose prespectrum is connective, as upstream, so it has no
    class of its own. The functoriality and the connectivity of
    suspension prespectra are original.

    Contents:
    1. Iterated suspensions
    2. Suspension prespectra
    3. The sphere prespectrum
    4. Connective prespectra

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.suspension-prespectra
    (`suspension-Prespectrum`), synthetic-homotopy-theory.sphere-prespectrum
    (`sphere-Prespectrum`), synthetic-homotopy-theory.connective-prespectra
    (`is-connective-Prespectrum`, `is-prop-is-connective-Prespectrum`),
    synthetic-homotopy-theory.connective-spectra (`is-connective-Spectrum`);
    commit 75518656f287c203b41cb7f71df46e02b987a084; 76, 46, 144, 167 upstream
    lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.

From HoTT Require Import Truncations.Core Truncations.Connectedness.
From Quince.SyntheticHomotopy Require Import Spheres.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.SyntheticHomotopy Require Import
  Spectrum PrespectrumMap LoopsFunctor PointedSusp LoopSuspAdjoint.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** * 1. Iterated suspensions *)

Fixpoint psusp_iter (n : nat) (A : pType) : pType
  := match n with
     | 0 => A
     | S m => psusp (psusp_iter m A)
     end.

Example psusp_iter_two (A : pType) : psusp_iter 2 A = psusp (psusp A)
  := idpath.

Fixpoint psusp_iter_fun (n : nat) {A B : pType} (f : A ->* B)
  : psusp_iter n A ->* psusp_iter n B
  := match n with
     | 0 => f
     | S m => psusp_fun (psusp_iter_fun m f)
     end.

Example psusp_iter_fun_north (n : nat) {A B : pType} (f : A ->* B)
  : psusp_iter_fun n.+1 f North = North
  := idpath.

(** * 2. Suspension prespectra *)

Definition suspension_prespectrum (A : pType) : Prespectrum
  := Build_Prespectrum (fun n => psusp_iter n A)
       (fun n => loop_susp_unit (psusp_iter n A)).

Example suspension_prespectrum_level (A : pType) (n : nat)
  : suspension_prespectrum A n = psusp_iter n A
  := idpath.

(** Its structure maps are the identity: the second triangle identity
    of the adjunction. *)
Definition pstructure_map_suspension_prespectrum (A : pType) (n : nat)
  : pstructure_map (suspension_prespectrum A) n ==* pmap_idmap
  := loop_susp_triangle2 (psusp_iter n A).

(** Its glue is upstream's, the adjoint of the identity. *)
Definition glue_suspension_prespectrum `{Funext} (A : pType) (n : nat)
  : loop_susp_adjoint _ _ pmap_idmap ==* glue (suspension_prespectrum A) n.
Proof.
  refine (pmap_prewhisker _ (phomotopy_path ploops_fun_idmap) @* _).
  exact (pmap_postcompose_idmap _).
Defined. (* data: a pointed homotopy *)

(** A pointed map gives a map of suspension prespectra, the square at
    each level the naturality of the unit. *)
Definition suspension_prespectrum_fun {A B : pType} (f : A ->* B)
  : PrespectrumMap (suspension_prespectrum A) (suspension_prespectrum B).
Proof.
  snapply Build_PrespectrumMap.
  - exact (fun n => psusp_iter_fun n f).
  - intros n.
    exact (loop_susp_unit_natural (psusp_iter_fun n f))^*.
Defined. (* computes: in suspension_prespectrum_fun_level *)

Example suspension_prespectrum_fun_level {A B : pType} (f : A ->* B) (n : nat)
  : spmap (suspension_prespectrum_fun f) n = psusp_iter_fun n f
  := idpath.

(** * 3. The sphere prespectrum *)

(** Upstream suspends [Fin 2] pointed at its zero; here [psphere 0],
    which is [pBool] by the kernel's [pequiv_S0_Bool], so that the
    levels are the spheres. *)
Definition sphere_prespectrum : Prespectrum
  := suspension_prespectrum (psphere 0).

Example sphere_prespectrum_two : sphere_prespectrum 2 = psphere 2
  := idpath.

Definition sphere_prespectrum_level (n : nat)
  : sphere_prespectrum n = psphere n.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - exact (ap (fun X : pType => psusp X) IH).
Defined. (* data: a path of pointed types *)

(** * 4. Connective prespectra *)

(** Level [n] is [(n-1)]-connected; [trunc_index_inc (-1) n] is
    [n - 1]. *)
Class IsConnectivePrespectrum (E : Prespectrum)
  := isconnected_prespectrum
     : forall n, IsConnected (Tr (trunc_index_inc (-1) n)) (E n).

Global Instance ishprop_isconnectiveprespectrum `{Funext} (E : Prespectrum)
  : IsHProp (IsConnectivePrespectrum E).
Proof.
  unfold IsConnectivePrespectrum; exact _.
Qed.

Example isconnective_unit_prespectrum
  : IsConnectivePrespectrum unit_prespectrum
  := fun n => _.

(** The [n]-fold suspension of a pointed type is [(n-1)]-connected, a
    pointed type being [(-1)]-connected. *)
Global Instance isconnected_psusp_iter (n : nat) (A : pType)
  : IsConnected (Tr (trunc_index_inc (-1) n)) (psusp_iter n A).
Proof.
  induction n as [|n IH].
  - exact (is_minus_one_connected_pointed A).
  - exact (isconnected_susp (H := IH)).
Qed.

Global Instance isconnective_suspension_prespectrum (A : pType)
  : IsConnectivePrespectrum (suspension_prespectrum A)
  := fun n => isconnected_psusp_iter n A.

Example isconnective_sphere_prespectrum
  : IsConnectivePrespectrum sphere_prespectrum
  := _.

(** Connectivity is invariant under levelwise equivalences. *)
Lemma isconnective_levelwise_equiv {E F : Prespectrum}
  (f : PrespectrumMap E F) `{forall n, IsEquiv (f n)}
  `{IsConnectivePrespectrum E}
  : IsConnectivePrespectrum F.
Proof.
  intros n.
  exact (isconnected_equiv' _ _ (Build_Equiv _ _ (f n) _) (isconnected_prespectrum n)).
Qed.
