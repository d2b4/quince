(** Quasi-idempotents. A pre-idempotent [f] with witness [I : f (f x) =
    f x] is quasi-idempotent when [ap f (I x) = I (f x)] for every [x]:
    one coherence datum beyond pre-idempotence, after Lurie's Higher
    Algebra, Lemma 7.3.5.14, which suggests it is enough for an
    idempotent to split. Quasi-idempotence passes along homotopies, and
    the composite [s o r] of a retract is quasi-idempotent, so every map
    with a splitting is.

    Adapted from Coq-HoTT (commit fd312335), module Idempotents, lines
    251–349 (sections "Quasi-idempotents" and "Split morphisms are
    quasi-idempotent"); the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here. The Higher Algebra lemma is cited from upstream's
    comment, without its edition; the author's version of September 18,
    2017 has no Lemma 7.3.5.14, and the lemma meant was not found there
    (backlog 2026-10-23).

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Idempotents (lines 251–349:
    IsQuasiIdempotent, isqidem_homotopic, QuasiIdempotent, qidem_retract,
    isqidem_split); commit fd312335d7949eb2b29aa33ad8552d5f49018a32; 852
    upstream lines; adapted.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics.
From Quince.SyntheticHomotopy Require Import Retract PreIdempotent.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** *** Quasi-idempotents *)

(** However, homotopically we may naturally expect to need some coherence on the witness [isidem] of idempotency.  And indeed, in homotopy theory there are pre-idempotents which do not split; we will see an example later on.  We expect a "coherent idempotent" to involve infinitely many data.  However, Lemma 7.3.5.14 of *Higher Algebra* suggests that for an idempotent to admit *some* coherentification, hence also a splitting, it suffices to have *one* additional datum.  By modifying the construction given there, we can show similarly in type theory that any idempotent satisfying an additional coherence datum splits.  We will call a pre-idempotent with this one additional datum a "quasi-idempotent", since it is related to a fully coherent idempotent similarly to the way having a "quasi-inverse" is related to being a coherent equivalence. *)

Class IsQuasiIdempotent {X : Type} (f : X -> X) `{IsPreIdempotent _ f}
  := isidem2 : forall x, ap f (isidem f x) = isidem f (f x).

Arguments isidem2 {X} f {_ _} x.

Definition isqidem_homotopic {X : Type}
           (f : X -> X) `{IsQuasiIdempotent _ f} {g : X -> X} (p : f == g)
: @IsQuasiIdempotent X g (ispreidem_homotopic f p).
Proof.
  intros x; unfold isidem; simpl.
  Open Scope long_path_scope.
  rewrite (concat_Ap (fun x => (p x)^) (p x)^).
  rewrite !ap_pp, !concat_pp_p; apply whiskerL.
  rewrite !concat_p_pp; apply moveL_pM.
  rewrite (concat_pA_p (fun x => (p x)^) (p x)).
  rewrite (concat_pA_p (fun x => (p x)^) (isidem _ x)).
  rewrite (concat_Ap (fun x => (p x)^) (ap f (p x)^)).
  rewrite !concat_pp_p; apply whiskerL.
  rewrite !ap_V; apply moveR_Vp.
  rewrite <- ap_compose.
  rewrite isidem2; try exact _.
  symmetry; exact (concat_Ap (isidem f) (p x)).
  Close Scope long_path_scope.
Qed.

Definition QuasiIdempotent (X : Type) := { f : PreIdempotent X & IsQuasiIdempotent f }.
Definition quasiidempotent_pr1 {X : Type} : QuasiIdempotent X -> X -> X := pr1.
Coercion quasiidempotent_pr1 : QuasiIdempotent >-> Funclass.

Instance isqidem_qidem {X : Type} (f : QuasiIdempotent X)
: IsQuasiIdempotent f
  := f.2.

(** The identity function has a canonical structure of a quasi-idempotent. *)
Instance isqidem_idmap (X : Type) : @IsQuasiIdempotent X idmap _
  := fun _ => 1.

Definition qidem_idmap (X : Type) : QuasiIdempotent X.
Proof.
  exists (preidem_idmap X); exact _.
Defined. (* data: a quasi-idempotent; its map is computed with *)

(** We have made [IsPreIdempotent] and [IsQuasiIdempotent] typeclasses as an experiment.  It could be that they should revert back to [Definitions]. *)

(** ** Split morphisms are quasi-idempotent *)

(** First we show that given a retract, the composite [s o r] is quasi-idempotent. *)

Instance ispreidem_retract {X : Type} (R : RetractOf X)
: IsPreIdempotent (retract_idem R).
Proof.
  exact (fun x => ap (retract_sect R) (retract_issect R (retract_retr R x))).
Defined. (* data: the witness of pre-idempotence, which preidem_retract carries *)

Definition preidem_retract {X : Type} (R : RetractOf X)
: PreIdempotent X
:= (retract_idem R ; ispreidem_retract R).

Arguments ispreidem_retract / .
Arguments preidem_retract / .

Instance isqidem_retract {X : Type} (R : RetractOf X)
: IsQuasiIdempotent (retract_idem R).
Proof.
  destruct R as [A r s H]; intros x; unfold isidem; simpl.
  refine ((ap_compose _ _ _) @ _).
  apply ap.
  refine ((ap_compose _ _ _)^ @ _).
  refine (cancelR _ _ (H (r x)) _).
  refine (concat_A1p H (H (r x))).
Defined. (* data: the witness of quasi-idempotence, which qidem_retract carries *)

Definition qidem_retract {X : Type} (R : RetractOf X)
: QuasiIdempotent X
:= (preidem_retract R ; isqidem_retract R).

(** In particular, it follows that any split function is quasi-idempotent. *)

Instance ispreidem_split {X : Type} (f : X -> X) (S : Splitting f)
: IsPreIdempotent f.
Proof.
  destruct S as [R p].
  exact (ispreidem_homotopic _ p).
Defined. (* data: the witness of pre-idempotence of a split map *)

Arguments ispreidem_split / .

Instance isqidem_split {X : Type} (f : X -> X) (S : Splitting f)
: @IsQuasiIdempotent X f (ispreidem_split f S).
Proof.
  destruct S as [R p].
  exact (isqidem_homotopic _ p).
Defined. (* data: the witness of quasi-idempotence of a split map *)

Arguments isqidem_split / .

(** The witness of pre-idempotence of a retract's composite applies the
    section to the homotopy at the retracted point. *)
Example isidem_retract {X : Type} (R : RetractOf X) (x : X)
  : isidem (preidem_retract R) x
    = ap (retract_sect R) (retract_issect R (retract_retr R x))
  := idpath.

(** The identity's witness of quasi-idempotence is reflexivity. *)
Example isidem2_idmap (X : Type) (x : X) : isidem2 (qidem_idmap X) x = idpath
  := idpath.
