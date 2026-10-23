(** Prespectra and spectra. A prespectrum is a sequence of pointed
    types [E n] with pointed maps [E n ->* loops (E (n+1))]; it is a
    spectrum when each of them is an equivalence. Truncating each type
    of a spectrum, [E n] at level [k + n], is again a spectrum
    ([strunc]).

    Re-proved from Coq-HoTT (commit fd312335), module Spectra.Spectrum;
    the Coq-HoTT contributors. The module is outside the closed core of
    Coq-HoTT (docs/standards/kernel.md). Upstream imports the aggregator
    [Pointed]; here only its core modules and
    Hierarchy/PointedTrunc and SyntheticHomotopy/PointedTruncLoops, the
    re-proof of its [pTrunc].

    Contents:
    1. Prespectra and spectra
    2. Truncations of spectra
    3. Examples

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy PointedTruncLoops; Hierarchy
    PointedTrunc; HoTT Basics, Types, Pointed (Core, Loops, pEquiv),
    Truncations.Core.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From HoTT Require Import Pointed.Core Pointed.Loops Pointed.pEquiv.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.SyntheticHomotopy Require Import PointedTruncLoops.


Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope equiv_scope.
Local Open Scope pointed_scope.

(** * 1. Prespectra and spectra *)

Record Prespectrum :=
  { deloop :> nat -> pType
    ; glue : forall n, deloop n ->* loops (deloop (n .+1)) }.

Class IsSpectrum (E : Prespectrum) :=
  is_equiv_glue :: forall n, IsEquiv (glue E n).

Definition equiv_glue (E : Prespectrum) `{IsSpectrum E}
: forall n, E n <~>* loops (E n.+1)
  := fun n => Build_pEquiv (glue E n) _.

Record Spectrum :=
  { to_prespectrum :> Prespectrum
    ; to_is_spectrum :: IsSpectrum to_prespectrum }.

(** * 2. Truncations of spectra *)

Definition strunc `{Univalence} (k : trunc_index) (E : Spectrum) : Spectrum.
Proof.
  simple refine (Build_Spectrum (Build_Prespectrum (fun n => pTr (trunc_index_inc k n) (E n)) _) _).
  - intros n.
    exact ((ptr_loops _ (E n.+1)) o*E (pequiv_ptr_functor _ (equiv_glue E n))).
  - intros n. unfold glue.
    rapply isequiv_compose.
Defined. (* data: a spectrum *)

(** * 3. Examples *)

(** The prespectrum constant at the unit type, glued by the constant
    map. *)
Definition unit_prespectrum : Prespectrum
  := Build_Prespectrum (fun _ => pUnit) (fun _ => pconst).

Example unit_prespectrum_deloop (n : nat) : unit_prespectrum n = pUnit
  := idpath.

(** The [k]-truncation of a spectrum has [E n] truncated at [k + n]. *)
Example strunc_deloop `{Univalence} (k : trunc_index) (E : Spectrum) (n : nat)
  : strunc k E n = pTr (trunc_index_inc k n) (E n)
  := idpath.
