(** Nullification at a family of types, the case of localization whose
    generating maps all have codomain [Unit]: a modality, not only a
    reflective subuniverse, and accessible by definition; every
    accessible modality lifts to any other universe.

    Re-proved from Coq-HoTT Modalities.Nullification over the kernel's
    localization seed [Modalities.Localization] and its [Modality] and
    [Accessible] libraries, with upstream's definitions and proofs.

    Contents:
    1. Extendability over [Unit]
    2. The nullification modality
    3. Nullification and accessibility

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Modalities.Nullification; commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 73 upstream lines; mechanical.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Extensions.
From HoTT Require Import Modalities.Modality Modalities.Accessible.
From HoTT Require Export Modalities.Localization.

Local Open Scope path_scope.

(** * 1. Extendability over [Unit] *)

(** The type families over [Unit] make the induction go through. *)
Definition extendable_over_unit (n : nat)
  (A : Type@{a}) (C : Unit -> Type@{i}) (D : forall u, C u -> Type@{j})
  (ext : ExtendableAlong@{a a i k} n (const_tt A) C)
  (ext' : forall (c : forall u, C u),
            ExtendableAlong@{a a j k} n (const_tt A) (fun u => (D u (c u))))
  : ExtendableAlong_Over@{a a i j k} n (const_tt A) C D ext.
Proof.
  generalize dependent C; simple_induction n n IH;
    intros C D ext ext'; [exact tt | split].
  - intros g g'.
    exists ((fst (ext' (fst ext g).1)
                 (fun a => ((fst ext g).2 a)^ # (g' a))).1);
      intros a; simpl.
    apply moveR_transport_p.
    exact ((fst (ext' (fst ext g).1)
                (fun a => ((fst ext g).2 a)^ # (g' a))).2 a).
  - intros h k h' k'.
    apply IH; intros g.
    exact (snd (ext' k) (fun u => g u # h' u) k').
Defined. (* data: the extensions *)

Definition ooextendable_over_unit@{i j k l m}
  (A : Type@{i}) (C : Unit -> Type@{j}) (D : forall u, C u -> Type@{k})
  (ext : ooExtendableAlong@{l l j m} (const_tt A) C)
  (ext' : forall (c : forall u, C u),
            ooExtendableAlong (const_tt A) (fun u => (D u (c u))))
  : ooExtendableAlong_Over (const_tt A) C D ext
  := fun n => extendable_over_unit n A C D (ext n) (fun c => ext' c n).

(** At [n = 0] there is nothing to extend. *)
Example extendable_over_unit_zero (A : Type) (C : Unit -> Type)
  (D : forall u, C u -> Type) (ext : ExtendableAlong 0 (const_tt A) C)
  (ext' : forall c, ExtendableAlong 0 (const_tt A) (fun u => D u (c u)))
  : extendable_over_unit 0 A C D ext ext' = tt
  := idpath.

(** * 2. The nullification modality *)

#[local] Hint Extern 4 => progress (cbv beta iota) : typeclass_instances.

Definition Nul@{a i} (S : NullGenerators@{a}) : Modality@{i}.
Proof.
  (** The localization supplies most of the data. *)
  simple refine (Build_Modality' (Loc (null_to_local_generators S)) _ _).
  - exact _.
  - intros A.
    (** Universes are given by hand. *)
    snrefine (reflectsD_from_OO_ind@{i} _ _ _).
    + intros B B_inO g.
      refine (Localize_ind@{a i i i} (null_to_local_generators S) A B g _); intros i.
      apply ooextendable_over_unit; intros c.
      refine (ooextendable_postcompose@{a a i i i i i i i i}
                (fun (_:Unit) => B (c tt)) _ _
                (fun u => transport B (ap@{Set _} c (path_unit tt u))) _).
      exact (ooextendable_islocal _ i).
    + reflexivity.
    + apply inO_paths@{i i}.
Defined. (* data: the modality *)

(** The notation [IsNull] read through [Nul]. *)
Notation IsNull f := (In (Nul f)).

(** The unit of nullification is the localization's constructor. *)
Example to_nul (S : NullGenerators) (A : Type) (a : A)
  : to (Nul S) A a = @loc (null_to_local_generators S) A a
  := idpath.

(** * 3. Nullification and accessibility *)

(** Nullification modalities are accessible by definition. *)
#[export] Instance accmodality_nul (S : NullGenerators) : IsAccModality (Nul S).
Proof.
  unshelve econstructor.
  - exact S.
  - intros; reflexivity.
Defined. (* data: its generators *)

(** Accessible modalities lift to other universes. *)
Definition lift_accmodality@{a i j} (O : Subuniverse@{i}) `{IsAccModality@{a i} O}
  : Modality@{j}
  := Nul@{a j} (acc_ngen O).

#[export] Instance O_eq_lift_accmodality (O : Subuniverse@{i}) `{IsAccModality@{a i} O}
  : O <=> lift_accmodality O.
Proof.
  split; intros A; apply inO_iff_isnull.
Qed.
