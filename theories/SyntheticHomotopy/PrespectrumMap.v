(** Structure maps and maps of prespectra. The structure map of a
    prespectrum [E] at [n] is the adjoint [psusp (E n) ->* E (n+1)] of
    its glue [E n ->* loops (E (n+1))] under the loop–suspension
    adjunction of SyntheticHomotopy/LoopSuspAdjoint; being a spectrum is
    a proposition. A map of prespectra [E -> F] is a sequence of pointed
    maps [f n : E n ->* F n] whose squares with the glue maps commute up
    to pointed homotopy; maps compose, the identity is one, and a map
    that is an equivalence at every level carries a spectrum to a
    spectrum.

    Adapted from agda-unimath (commit 75518656), modules
    synthetic-homotopy-theory.prespectra
    ([pointed-structure-map-Prespectrum]),
    synthetic-homotopy-theory.spectra ([is-spectrum-Prop]; its
    [pointed-structure-equiv-Spectrum] is SyntheticHomotopy/Spectrum's
    [equiv_glue], not restated here) and
    synthetic-homotopy-theory.maps-of-prespectra
    ([coherence-map-Prespectrum], [map-Prespectrum],
    [id-map-Prespectrum]); the agda-unimath contributors. Upstream
    bundles a prespectrum as a dependent pair; here it is
    SyntheticHomotopy/Spectrum's record. The composition of maps and the
    transfer of the spectrum property along a levelwise equivalence are
    original.

    Contents:
    1. The structure maps
    2. Being a spectrum is a proposition
    3. Maps of prespectra
    4. Levelwise equivalences

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module synthetic-homotopy-theory.prespectra
    (`pointed-structure-map-Prespectrum`), synthetic-homotopy-theory.spectra
    (`is-spectrum-Prop`; its `pointed-structure-equiv-Spectrum` is
    `SyntheticHomotopy/Spectrum`'s `equiv_glue`, not restated here),
    synthetic-homotopy-theory.maps-of-prespectra (`coherence-map-Prespectrum`,
    `map-Prespectrum`, `id-map-Prespectrum`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 117, 143, 128 upstream lines;
    adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.

From Quince.SyntheticHomotopy Require Import
  Spectrum LoopsFunctor PointedSusp LoopSuspAdjoint.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** * 1. The structure maps *)

(** The adjoint of the glue map, the inverse direction of
    [loop_susp_adjoint], written out so that it needs no [Funext]. *)
Definition pstructure_map (E : Prespectrum) (n : nat)
  : psusp (E n) ->* E n.+1
  := loop_susp_counit (E n.+1) o* psusp_fun (glue E n).

Example pstructure_map_north (E : Prespectrum) (n : nat)
  : pstructure_map E n North = point (E n.+1)
  := idpath.

Definition pstructure_map_merid (E : Prespectrum) (n : nat) (x : E n)
  : ap (pstructure_map E n) (merid x) = glue E n x.
Proof.
  unfold pstructure_map, loop_susp_counit, psusp_fun; cbn.
  rewrite ap_compose.
  exact (ap _ (functor_susp_beta_merid _ _) @ Susp_rec_beta_merid _).
Defined. (* data: a path in a loop space, not a proposition *)

Definition pstructure_map_adjoint `{Funext} (E : Prespectrum) (n : nat)
  : loop_susp_adjoint (E n) (E n.+1) (pstructure_map E n) = glue E n
  := eisretr (loop_susp_adjoint (E n) (E n.+1)) (glue E n).

(** * 2. Being a spectrum is a proposition *)

Global Instance ishprop_isspectrum `{Funext} (E : Prespectrum)
  : IsHProp (IsSpectrum E).
Proof.
  unfold IsSpectrum; exact _.
Qed.

(** * 3. Maps of prespectra *)

Record PrespectrumMap (E F : Prespectrum) :=
  { spmap :> forall n, E n ->* F n
    ; spmap_glue : forall n,
        ploops_fun (spmap n.+1) o* glue E n ==* glue F n o* spmap n }.

Arguments spmap {E F} _ n.
Arguments spmap_glue {E F} _ n.

Definition spmap_idmap `{Funext} (E : Prespectrum) : PrespectrumMap E E.
Proof.
  snapply Build_PrespectrumMap.
  - exact (fun n => pmap_idmap).
  - intros n; cbn beta.
    exact (pmap_prewhisker _ (phomotopy_path ploops_fun_idmap)
           @* pmap_postcompose_idmap _ @* (pmap_precompose_idmap _)^*).
Defined. (* computes: in spmap_idmap_level *)

Example spmap_idmap_level `{Funext} (E : Prespectrum) (n : nat)
  : spmap (spmap_idmap E) n = pmap_idmap
  := idpath.

Definition spmap_compose `{Funext} {E F G : Prespectrum}
  (g : PrespectrumMap F G) (f : PrespectrumMap E F)
  : PrespectrumMap E G.
Proof.
  snapply Build_PrespectrumMap.
  - exact (fun n => g n o* f n).
  - intros n; cbn beta.
    refine (pmap_prewhisker _ (phomotopy_path (ploops_fun_compose _ _)) @* _).
    refine (pmap_compose_assoc _ _ _ @* _).
    refine (pmap_postwhisker _ (spmap_glue f n) @* _).
    refine ((pmap_compose_assoc _ _ _)^* @* _).
    refine (pmap_prewhisker _ (spmap_glue g n) @* _).
    exact (pmap_compose_assoc _ _ _).
Defined. (* computes: in spmap_compose_level *)

Example spmap_compose_level `{Funext} {E F G : Prespectrum}
  (g : PrespectrumMap F G) (f : PrespectrumMap E F) (n : nat)
  : spmap (spmap_compose g f) n = g n o* f n
  := idpath.

(** The constant map to the unit prespectrum of
    SyntheticHomotopy/Spectrum. *)
Definition spmap_to_unit `{Funext} (E : Prespectrum)
  : PrespectrumMap E unit_prespectrum.
Proof.
  snapply Build_PrespectrumMap.
  - exact (fun n => pconst).
  - intros n; cbn beta.
    exact (pmap_prewhisker _ ploops_fun_pconst @* pconst_compose _
           @* (pconst_compose _)^*).
Defined. (* computes: in spmap_to_unit_level *)

Example spmap_to_unit_level `{Funext} (E : Prespectrum) (n : nat) (x : E n)
  : spmap_to_unit E n x = tt
  := idpath.

(** * 4. Levelwise equivalences *)

(** Along a map that is an equivalence at every level, the glue maps of
    the source are equivalences exactly when those of the target are,
    by the square [spmap_glue] and two-out-of-three. *)
Lemma isspectrum_levelwise_equiv {E F : Prespectrum}
  (f : PrespectrumMap E F) `{forall n, IsEquiv (f n)} `{IsSpectrum E}
  : IsSpectrum F.
Proof.
  intros n.
  napply (cancelR_isequiv (f n)); [exact _ |].
  napply (isequiv_homotopic _ (spmap_glue f n)).
  exact _.
Qed.

Lemma isspectrum_levelwise_equiv_inv {E F : Prespectrum}
  (f : PrespectrumMap E F) `{forall n, IsEquiv (f n)} `{IsSpectrum F}
  : IsSpectrum E.
Proof.
  intros n.
  napply (cancelL_isequiv (ploops_fun (f n.+1))); [exact _ |].
  napply (isequiv_homotopic _ (spmap_glue f n)^*).
  exact _.
Qed.
