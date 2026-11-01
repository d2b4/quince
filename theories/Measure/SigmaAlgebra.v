(** σ-algebras. The measurable subsets of a type [X] are an operation
    class [Measurable X], a predicate on the subsets [X -> HProp] of
    Hierarchy/Subsets, as the opens are in Topology/Space;
    [IsSigmaAlgebra X] asks that being measurable is a proposition,
    that the empty subset is measurable, that a subset with exactly the
    members outside a measurable subset is measurable, and that the
    union of a sequence of measurable subsets is measurable. The record
    [MeasurableSpace] bundles a carrier with its measurable subsets.
    From the laws: the whole space is measurable, under Funext so is
    the complement of a measurable subset, and under Univalence so are
    binary unions, the finite unions [union_upto U n] of measurable
    subsets, the unions of the sequences [U, V, ⊥, ⊥, ...], and
    any subset with the same members as a measurable one
    ([measurable_ext], [measurable_iff]). Under [ExcludedMiddle]
    countable, binary and finite intersections and differences of
    measurable subsets are measurable. Every type carries
    the discrete σ-algebra, in which every subset is measurable.

    Original; Folland, *Real Analysis*, section 1.2, for the statements.
    The complement law asks for any subset with the complement's
    members, so that the class does not need Funext to form the
    complement as a proposition.

    Contents:
    1. Measurable subsets and σ-algebras
    2. Consequences of the laws
    3. Intersections and differences, under excluded middle
    4. The discrete σ-algebra

    Layer: Measure.
    Dependencies: Hierarchy Fin, Operations, Notations, HPropLattice,
    CompleteLattice, Subsets; HoTT Basics, Types, Truncations,
    Universes.TruncType, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations HPropLattice CompleteLattice Subsets.

Local Open Scope hierarchy_scope.

(** * 1. Measurable subsets and σ-algebras *)

Class Measurable (X : Type) := is_measurable : (X -> HProp) -> Type.

Class IsSigmaAlgebra (X : Type) `{Measurable X} := {
  measurable_hprop :: forall U : X -> HProp, IsHProp (is_measurable U) ;
  measurable_bot : is_measurable ⊥ ;
  measurable_complement_of : forall U V : X -> HProp,
    is_measurable U -> (forall x, V x <-> ~ U x) -> is_measurable V ;
  measurable_sup : forall U : nat -> X -> HProp,
    (forall n, is_measurable (U n)) -> is_measurable (sup U) }.

Record MeasurableSpace := {
  mspace_carrier :> Type ;
  mspace_measurable :: Measurable mspace_carrier ;
  mspace_is_sigma_algebra :: IsSigmaAlgebra mspace_carrier }.

Global Instance ishprop_issigmaalgebra `{Funext} (X : Type) `{Measurable X}
  : IsHProp (IsSigmaAlgebra X).
Proof.
  apply hprop_allpath. intros [h1 b1 c1 s1] [h2 b2 c2 s2].
  destruct (path_ishprop h1 h2), (path_ishprop b1 b2), (path_ishprop c1 c2),
    (path_ishprop s1 s2).
  reflexivity.
Qed.

(** The sequence [U, V, ⊥, ⊥, ...], whose union is [U ⊔ V]. *)
Definition seq_two {X : Type} (U V : X -> HProp) (n : nat) : X -> HProp
  := match n with O => U | S O => V | _ => ⊥ end.

Example seq_two_one {X : Type} (U V : X -> HProp) : seq_two U V 1 = V := idpath.

Lemma path_sup_seq_two `{Univalence} {X : Type} (U V : X -> HProp)
  : sup (seq_two U V) = U ⊔ V.
Proof.
  apply path_subset.
  - apply subset_sup_least. intros [|[|n]] x w; cbn in w.
    + exact (tr (inl w)).
    + exact (tr (inr w)).
    + destruct w.
  - intros x w. strip_truncations. destruct w as [u|v].
    + exact (tr (0%nat; u)).
    + exact (tr (1%nat; v)).
Qed.

(** The intersection of a sequence of subsets. *)
Definition inf_seq `{Funext} {X : Type} (U : nat -> X -> HProp) : X -> HProp
  := fun x => Build_HProp (forall n, U n x).

Section Laws.

  Context {X : Type} `{IsSigmaAlgebra X}.

  (** * 2. Consequences of the laws *)

  Lemma measurable_top : is_measurable ⊤.
  Proof.
    apply (measurable_complement_of ⊥ ⊤ measurable_bot). intro x. split.
    - intros _ [].
    - intros _. exact tt.
  Qed.

  Lemma measurable_seq_two (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    (n : nat)
    : is_measurable (seq_two U V n).
  Proof. destruct n as [|[|n]]; [exact mU | exact mV | exact measurable_bot]. Qed.

  Lemma measurable_compl `{Funext} (U : X -> HProp) (mU : is_measurable U)
    : is_measurable (complement U).
  Proof. exact (measurable_complement_of U _ mU (fun x => (idmap, idmap))). Qed.

  Context `{Univalence}.

  Lemma measurable_ext (U V : X -> HProp) (p : subset U V) (q : subset V U)
    (mU : is_measurable U)
    : is_measurable V.
  Proof. exact (transport is_measurable (path_subset U V p q) mU). Qed.

  (** A set with the same points as a measurable set is measurable. *)
  Lemma measurable_iff (U V : X -> HProp) (mU : is_measurable U) (h : forall x, U x <-> V x)
    : is_measurable V.
  Proof. exact (measurable_ext U V (fun x => fst (h x)) (fun x => snd (h x)) mU). Qed.

  Lemma measurable_join (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : is_measurable (U ⊔ V).
  Proof.
    rewrite <- path_sup_seq_two.
    exact (measurable_sup _ (measurable_seq_two U V mU mV)).
  Qed.

  Lemma measurable_union_upto (U : nat -> X -> HProp) (mU : forall n, is_measurable (U n))
    (n : nat)
    : is_measurable (union_upto U n).
  Proof.
    induction n as [| n IH]; [exact (mU 0%nat) | exact (measurable_join _ _ IH (mU _))].
  Qed.

  (** * 3. Intersections and differences, under excluded middle *)

  Context `{ExcludedMiddle}.

  Lemma measurable_inf_seq (U : nat -> X -> HProp) (mU : forall n, is_measurable (U n))
    : is_measurable (inf_seq U).
  Proof.
    refine (measurable_complement_of (sup (fun n => complement (U n))) _
              (measurable_sup _ (fun n => measurable_compl _ (mU n))) _).
    intro x. split.
    - intros u w. strip_truncations. destruct w as [n nu]. exact (nu (u n)).
    - intros nw n. destruct (LEM (U n x) _) as [u|nu].
      + exact u.
      + destruct (nw (tr (n; nu))).
  Qed.

  Lemma measurable_meet (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : is_measurable (U ⊓ V).
  Proof.
    refine (measurable_complement_of (complement U ⊔ complement V) _
              (measurable_join _ _ (measurable_compl _ mU) (measurable_compl _ mV)) _).
    intro x. split.
    - intros [u v] w. strip_truncations. destruct w as [nu|nv]; auto.
    - intro nw. split.
      + destruct (LEM (U x) _) as [u|nu]; [exact u | destruct (nw (tr (inl nu)))].
      + destruct (LEM (V x) _) as [v|nv]; [exact v | destruct (nw (tr (inr nv)))].
  Qed.

  Lemma measurable_diff (U V : X -> HProp) (mU : is_measurable U) (mV : is_measurable V)
    : is_measurable (U ⊓ complement V).
  Proof. exact (measurable_meet U _ mU (measurable_compl V mV)). Qed.

  (** A meet of finitely many measurable subsets is measurable. *)
  Lemma measurable_fin_meet (k : nat) (V : Fin k -> X -> HProp)
    (mV : forall i, is_measurable (V i))
    : is_measurable (fun x => Build_HProp (forall i, V i x)).
  Proof.
    induction k as [| k IH].
    - refine (measurable_ext ⊤ _ _ (fun _ _ => tt) measurable_top).
      intros x _ i. destruct i.
    - refine (measurable_ext ((fun x => Build_HProp (forall i, V (inl i) x)) ⊓ V (inr tt)) _ _ _
                (measurable_meet _ _ (IH (fun i => V (inl i)) (fun i => mV (inl i))) (mV (inr tt)))).
      + intros x [h k'] [i | []]; [exact (h i) | exact k'].
      + intros x h. exact ((fun i => h (inl i)), h (inr tt)).
  Qed.

End Laws.

(** * 4. The discrete σ-algebra *)

Definition measurable_discrete (X : Type) : Measurable X := fun _ => Unit.

Definition issigmaalgebra_discrete (X : Type) : @IsSigmaAlgebra X (measurable_discrete X).
Proof. snapply Build_IsSigmaAlgebra; intros; exact _ || exact tt. Defined. (* computes: its measurability proofs are compared by conversion, as in the measurable_bot examples *)

Definition discrete_mspace (X : Type) : MeasurableSpace
  := Build_MeasurableSpace X (measurable_discrete X) (issigmaalgebra_discrete X).

Example measurable_discrete_bool : @is_measurable Bool (measurable_discrete Bool) ⊤ = Unit
  := idpath.

Example inf_seq_at `{Funext} {X : Type} (U : nat -> X -> HProp) (x : X)
  : inf_seq U x = Build_HProp (forall n, U n x) := idpath.
