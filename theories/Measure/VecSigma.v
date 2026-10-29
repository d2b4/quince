(** The σ-algebra on vectors [Fin n -> R]. A cylinder is a subset
    [{x | x i ∈ U}] with [U] a Borel subset of [R]; the cylinders
    generate the σ-algebra [measurable_vec n], for which every
    coordinate is measurable, and a map into vectors is measurable as
    soon as each of its coordinates is. Splitting off the last
    coordinate, [vec_unsnoc], and its inverse, CompactBox's
    [vec_snoc], are measurable to and from the product σ-algebra on
    [(Fin n -> R) * R]. A box [vec_box a b] is the meet of [n]
    cylinders, so measurable, and its preimage under [vec_snoc] is the
    rectangle of the first [n] coordinates' box and the last closed
    interval. Boxes are not measurable by induction on [n] through
    [vec_unsnoc]: the hypothesis and the step land at different
    universes, so the meet is taken in one σ-algebra. Measurability of
    a set, or of a map between vector spaces, read at one universe
    instance of the resized σ-algebra gives it at another
    ([measurable_vec_change], [measurable_vec_map_change]). Examples:
    the σ-algebra at a subset, a cylinder at a coordinate,
    [vec_unsnoc] of a vector.

    Original, as SequenceSigma is for sequences; Tao, *An Introduction
    to Measure Theory* (2011), Exercise 1.2.22 and Example 1.7.13, for
    the setting.

    Contents:
    1. Cylinders and the σ-algebra
    2. The last coordinate
    3. Boxes
    4. Measurability at another universe instance
    5. Examples

    Layer: Measure.
    Dependencies: SigmaAlgebra, SigmaGenerated, MeasurableMap, Borel,
    ProductSigma, SequenceSigma; Topology CompactBox, CompactInterval,
    DistSet;
    Reals Axioms; Hierarchy Fin, Operations, Notations, HPropLattice,
    Subsets; HoTT Basics, Types, ExcludedMiddle.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Operations Notations HPropLattice Subsets.
From Quince.Reals Require Import Axioms.
From Quince.Topology Require Import CompactInterval CompactBox DistSet.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel ProductSigma
  SequenceSigma.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. Cylinders and the σ-algebra *)

(** The cylinder [{x | x i ∈ U}], [U] Borel. *)
Definition is_vec_cylinder {n : nat} (E : (Fin n -> R) -> HProp) : Type
  := {i : Fin n & {U : R -> HProp & {_ : measurable_R U & (fun x => U (x i)) = E}}}.

Definition vec_generated (n : nat) : Measurable (Fin n -> R)
  := measurable_generated is_vec_cylinder.

(** The σ-algebra the cylinders generate, resized ([resize_hprop]) to the
    lowest universe. Generated as it is, the σ-algebra on [Fin n.+1 -> R]
    lies a universe above the product σ-algebra on [(Fin n -> R) * R],
    which lies above the one on [Fin n -> R], and no statement proved by
    induction on [n] could use both. *)
Global Instance measurable_vec `{Funext} `{ExcludedMiddle} (n : nat) : Measurable (Fin n -> R)
  := fun E => resize_hprop
                (@Build_HProp (vec_generated n E)
                   (@measurable_hprop _ _ (issigmaalgebra_generated is_vec_cylinder) E)).

Section Vectors.

  Context `{Univalence} `{ExcludedMiddle}.

  Lemma measurable_vec_iff (n : nat) (E : (Fin n -> R) -> HProp)
    : measurable_vec n E <-> vec_generated n E.
  Proof. exact (resize_hprop_iff _). Qed.

  Global Instance issigmaalgebra_vec (n : nat) : IsSigmaAlgebra (Fin n -> R).
  Proof.
    pose (G := issigmaalgebra_generated (@is_vec_cylinder n)).
    snapply Build_IsSigmaAlgebra.
    - intros U. exact (trunctype_istrunc (resize_hprop _)).
    - exact (snd (measurable_vec_iff n _) (@measurable_bot _ _ G)).
    - intros U V mU h. apply (snd (measurable_vec_iff n _)).
      exact (@measurable_complement_of _ _ G U V (fst (measurable_vec_iff n _) mU) h).
    - intros U mU. apply (snd (measurable_vec_iff n _)).
      exact (@measurable_sup _ _ G U (fun k => fst (measurable_vec_iff n _) (mU k))).
  Qed.

  Lemma measurable_vec_coord (n : nat) (i : Fin n) : IsMeasurableMap (fun x : Fin n -> R => x i).
  Proof.
    intros U mU. apply (snd (measurable_vec_iff n _)).
    exact (generated_base is_vec_cylinder _ (i; (U; (mU; idpath)))).
  Qed.

  (** A map into vectors is measurable when each coordinate is. *)
  Lemma measurable_into_vec {Y : Type} `{IsSigmaAlgebra Y} (n : nat) (f : Y -> Fin n -> R)
    (hf : forall i, IsMeasurableMap (fun y => f y i))
    : IsMeasurableMap f.
  Proof.
    assert (g : @IsMeasurableMap Y _ _ (vec_generated n) f).
    { refine (measurable_into_generated _ _ _). intros E [i [U [mU p]]]. destruct p.
      exact (hf i U mU). }
    intros E mE. exact (g E (fst (measurable_vec_iff n E) mE)).
  Qed.

  (** * 2. The last coordinate *)

  Definition vec_unsnoc {n : nat} (x : Fin n.+1 -> R) : (Fin n -> R) * R
    := (fun i => x (inl i), x (inr tt)).

  Lemma vec_unsnoc_snoc (n : nat) (p : (Fin n -> R) * R) : vec_unsnoc (vec_snoc p) = p.
  Proof. destruct p as [y t]. reflexivity. Qed.

  Lemma vec_snoc_unsnoc (n : nat) (x : Fin n.+1 -> R) : vec_snoc (vec_unsnoc x) = x.
  Proof. apply path_forall. intros [i | []]; reflexivity. Qed.

  Global Instance measurable_vec_snoc (n : nat) : IsMeasurableMap (@vec_snoc n).
  Proof.
    apply measurable_into_vec. intros [i | []].
    - pose proof (measurable_vec_coord n i). pose proof (@measurable_fst (Fin n -> R) R _ _ _ _).
      exact (measurable_compose (@fst (Fin n -> R) R) (fun y : Fin n -> R => y i)).
    - exact (@measurable_snd (Fin n -> R) R _ _ _ _).
  Qed.

  Global Instance measurable_vec_unsnoc (n : nat) : IsMeasurableMap (@vec_unsnoc n).
  Proof.
    refine (measurable_pair (fun x : Fin n.+1 -> R => fun i => x (inl i))
              (fun x => x (inr tt))).
    - apply measurable_into_vec. intros i. exact (measurable_vec_coord n.+1 (inl i)).
    - exact (measurable_vec_coord n.+1 (inr tt)).
  Qed.

  (** * 3. Boxes *)

  Definition vec_init {n : nat} (a : Fin n.+1 -> R) : Fin n -> R := fun i => a (inl i).

  (** A box in [R]ⁿ⁺¹ is a rectangle along the last coordinate. *)
  Lemma vec_box_snoc (n : nat) (a b : Fin n.+1 -> R)
    : preimage vec_snoc (vec_box a b)
      = rect (vec_box (vec_init a) (vec_init b)) (closed_interval (a (inr tt)) (b (inr tt))).
  Proof.
    apply path_subset.
    - intros [y t] h. exact ((fun i => h (inl i)), h (inr tt)).
    - intros [y t] [h k] [i | []]; [exact (h i) | exact k].
  Qed.

  (** A meet of finitely many measurable subsets is measurable. *)
  Lemma measurable_fin_meet {X : Type} `{IsSigmaAlgebra X} (k : nat) (V : Fin k -> X -> HProp)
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

  (** A box is the meet of [n] cylinders. *)
  Theorem measurable_vec_box (n : nat) (a b : Fin n -> R) : is_measurable (vec_box a b).
  Proof.
    exact (measurable_fin_meet n (fun i x => closed_interval (a i) (b i) (x i))
             (fun i => measurable_vec_coord n i _ (borel_closed_interval (a i) (b i)))).
  Qed.

End Vectors.

(** * 4. Measurability at another universe instance

    Outside the section: a section variable would fix the universes of
    [LEM] for both lemmas, and the change of instance is their point. *)

(** Measurability on [Fin n -> R] read at another universe instance: the
    resized σ-algebra contains the cylinders, so it contains every set
    they generate. *)
Lemma measurable_vec_change `{Univalence} `{ExcludedMiddle} (n : nat)
  (E : (Fin n -> R) -> HProp) (h : measurable_vec n E)
  : measurable_vec n E.
Proof.
  pose proof (fst (measurable_vec_iff n E) h) as g.
  refine (generated_least _ _ E g). intros V [i [U [mU p]]]. destruct p.
  exact (measurable_vec_coord n i U mU).
Qed.

(** A measurable map between vector spaces read at other universe
    instances of the two σ-algebras. [measurable_into_vec] gives a map
    whose source sits above its target; through this lemma a pushforward
    of [lebesgue_vec n] is a measure at the instance of [lebesgue_vec n]
    itself, and the invariance theorems built on it hold with both sides
    at one instance. *)
Lemma measurable_vec_map_change `{Univalence} `{ExcludedMiddle} (m n : nat)
  (f : (Fin m -> R) -> (Fin n -> R)) (h : IsMeasurableMap f)
  : IsMeasurableMap f.
Proof.
  intros E mE. exact (measurable_vec_change _ _ (h E (measurable_vec_change _ _ mE))).
Qed.

(** * 5. Examples *)

Example vec_generated_at (n : nat) (E : (Fin n -> R) -> HProp)
  : vec_generated n E = measurable_generated is_vec_cylinder E := idpath.

Example measurable_vec_cylinder `{Univalence} `{ExcludedMiddle} (n : nat) (i : Fin n)
  (U : R -> HProp) (mU : measurable_R U)
  : measurable_vec n (fun x => U (x i)) := measurable_vec_coord n i U mU.

Example vec_cylinder_at (n : nat) (i : Fin n) (U : R -> HProp) (mU : measurable_R U)
  : is_vec_cylinder (fun x : Fin n -> R => U (x i)) := (i; (U; (mU; idpath))).

Example vec_unsnoc_at `{Univalence} (n : nat) (x : Fin n.+1 -> R)
  : vec_unsnoc x = (vec_init x, x (inr tt)) := idpath.
