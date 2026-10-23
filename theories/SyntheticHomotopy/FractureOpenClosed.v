(** The propositional fracture theorem. For a proposition [U], the open
    and closed modalities satisfy both hypotheses of the lex-modal
    fracture theorem of FractureTheorem: the [Op U]-connected types are
    [Cl U]-modal ([gluable_open_closed]) and conversely
    ([disjoint_open_closed]), with funext; their nullification versions
    [Op' U] and [Cl' U] satisfy both without it. So every type is the
    pullback of its open and closed reflections over the closed
    reflection of its open one.

    Re-proved from Coq-HoTT (commit fd312335), module
    Modalities.Fracture (lines 156–212); the Coq-HoTT contributors. The
    module is outside the closed core of Coq-HoTT
    (docs/standards/kernel.md), so it is re-proved here, over
    SyntheticHomotopy/OpenModality and ClosedModality.

    Contents:
    1. With funext
    2. Without funext
    3. The fracture square of an open and a closed modality

    Layer: SyntheticHomotopy.
    Dependencies: Nullification, LexModality, OpenModality,
    ClosedModality, FractureTheorem; HoTT Basics, Types, Extensions,
    Limits.Pullback, Modalities (Modality, Accessible).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Extensions Limits.Pullback.
From HoTT Require Import Modalities.Modality Modalities.Accessible.
From Quince.SyntheticHomotopy Require Import Nullification LexModality
  OpenModality ClosedModality FractureTheorem.

Local Open Scope path_scope.

(** * 1. With funext *)

(** An easy example of the lex-modal fracture theorem is supplied by the
    open and closed modalities for an hprop [U]. *)

Definition gluable_open_closed `{Funext} (U : HProp)
: Gluable (Op U) (Cl U).
Proof.
  intros A.
  change (Contr (U -> A) -> (U -> Contr A)); intros ? u.
  apply (Build_Contr _ (center (U -> A) u)); intros a.
  exact (ap10 (path_contr _ (fun _ => a)) u).
Defined. (* data: the centres of contraction *)

Definition disjoint_open_closed `{Funext} (U : HProp)
: Disjoint (Op U) (Cl U).
Proof.
  intros A.
  change ((U -> Contr A) -> Contr (U -> A)); intros uc.
  apply (Build_Contr _ (fun u => let i := uc u in center A)).
  intros f; apply path_arrow; intros u.
  pose (uc u); apply path_contr.
Defined. (* data: the centres of contraction *)

(** * 2. Without funext *)

(** We can also prove the same thing without funext if we use the
    nullification versions of these modalities. *)

Definition gluable_open_closed' (U : HProp)
: Gluable (Op' U) (Cl' U).
Proof.
  intros A ? u; simpl in *.
  pose proof (contr_inhabited_hprop U u).
  assert (Contr A).
  { simple refine (contr_equiv (Op' U A) _).
    - refine (O_rec idmap).
      intros []; simpl.
      apply ooextendable_equiv.
      exact (equiv_isequiv (@equiv_contr_contr U Unit _ _)).
    - refine (isequiv_adjointify _ (to (Op' U) A) _ _).
      + intros a; apply O_rec_beta.
      + apply O_indpaths; cbn. reflexivity. }
  apply ooextendable_contr; exact _.
Defined. (* data: the centres of contraction *)

Definition disjoint_open_closed' (U : HProp)
: Disjoint (Op' U) (Cl' U).
Proof.
  intros A An.
  apply isconnected_from_elim; intros C Cn f.
  simple refine (@local_rec _ C Cn tt _ tt ; _); simpl.
  - intros u.
    exact (f (@local_rec _ A An u Empty_rec tt)).
  - intros a; simpl.
    refine (@local_indpaths _ C Cn tt (fun _ => f a) _ _ tt);
      intros u; simpl in *.
    refine (_ @ (@local_rec_beta _ C Cn tt _ u)^).
    apply ap.
    exact (@local_indpaths _ A An u (fun _ => a) _ (Empty_ind _) tt).
Defined. (* data: the centres of contraction *)

(** * 3. The fracture square of an open and a closed modality *)

(** Every type is the pullback of its open and closed reflections over
    the closed reflection of its open one. Not upstream. *)
Example ispullback_fracture_open_closed `{Univalence} (U : HProp)
  (A : Type)
  : IsPullback (fracture_square (Op U) (Cl U) A)
  := ispullback_fracture_square _ _ (gluable_open_closed U) A.

(** The universe is the gluing of the open and closed parts. *)
Example equiv_fracture_open_closed `{Univalence} (U : HProp)
  : Type <~> { B : Type_ (Op U) & { C : Type_ (Cl U) & C -> Cl U B }}
  := equiv_fracture_unglue _ _ (gluable_open_closed U)
       (disjoint_open_closed U).
