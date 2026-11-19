(** [R]ⁿ⁺ᵐ split as [R]ⁿ × [R]ᵐ. [vec_append] joins [x : R]ⁿ and
    [y : R]ᵐ along Combinatorics/FinArith's [equiv_fin_add], and
    [vec_left], [vec_right] take a vector of [R]ⁿ⁺ᵐ apart; both
    directions are measurable. A box in [R]ⁿ⁺ᵐ is the product of a box
    in [R]ⁿ and one in [R]ᵐ, and its volume is the product of theirs
    ([prod_fin_add]), so the image of [lebesgue_vec n × lebesgue_vec m]
    under [vec_append] gives every box its volume and is
    [lebesgue_vec (n + m)] on the measurable sets, by Measure/
    VecBoxUnique's [measure_vec_unique] ([lebesgue_vec_append]). Hence
    [λⁿ⁺ᵐ(E ⋉ F) = λⁿ(E) λᵐ(F)] for measurable [E], [F]
    ([lebesgue_vec_rect]), and a measure with those values is
    [λⁿ⁺ᵐ] ([measure_vec_rect_unique]).

    Original; Tao, *An Introduction to Measure Theory* (2011), author's
    preliminary version, Proposition 1.7.11, p. 197, for the statement,
    at [X = R]ⁿ and [Y = R]ᵐ with their Borel σ-algebras, [R]ⁿ⁺ᵐ read as
    [X × Y] through [vec_left] and [vec_right]: existence is
    [lebesgue_vec_rect], uniqueness [measure_vec_rect_unique]. Tao's
    measure lives on [X × Y] itself; here it is [λⁿ⁺ᵐ], defined by
    recursion on the dimension (Measure/LebesgueVec), and the theorem
    says that this recursion splits at any [n].

    Contents:
    1. Joining and splitting vectors
    2. Boxes and their volumes
    3. Lebesgue measure on [R]ⁿ⁺ᵐ as a product
    4. Examples

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Fin Notations Subsets Projective CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FinArith.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Topology Require Import CompactBox.
From Quince.Measure Require Import SigmaAlgebra MeasurableMap Borel ProductSigma ExtendedReal
  ExtendedArith MeasurableExtended Measure ProductMeasure ProductSigmaFinite ChangeOfVariables
  SequenceSigma VecSigma LebesgueVec VecBoxUnique.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.
#[local] Existing Instance measurable_ennreal.
#[local] Existing Instance measurable_prod.
#[local] Existing Instance issigmaalgebra_prod.

(** * 1. Joining and splitting vectors *)

(** The coordinates of [Fin n] come before those of [Fin m] in the sum,
    and after them in [Fin (n + m)]: [equiv_fin_add] puts [inr] first. *)
Definition vec_append {n m : nat} (p : (Fin n -> R) * (Fin m -> R)) : Fin (n + m) -> R
  := fun k => sum_ind (fun _ => R) (fst p) (snd p) ((equiv_fin_add n m)^-1 k).

Definition vec_left {n m : nat} (z : Fin (n + m) -> R) : Fin n -> R
  := fun i => z (equiv_fin_add n m (inl i)).

Definition vec_right {n m : nat} (z : Fin (n + m) -> R) : Fin m -> R
  := fun j => z (equiv_fin_add n m (inr j)).

Section Split.

  Context `{Funext}.

  Lemma vec_append_inl {n m : nat} (x : Fin n -> R) (y : Fin m -> R) (i : Fin n)
    : vec_append (x, y) (equiv_fin_add n m (inl i)) = x i.
  Proof. exact (ap (sum_ind (fun _ => R) x y) (eissect (equiv_fin_add n m) (inl i))). Qed.

  Lemma vec_append_inr {n m : nat} (x : Fin n -> R) (y : Fin m -> R) (j : Fin m)
    : vec_append (x, y) (equiv_fin_add n m (inr j)) = y j.
  Proof. exact (ap (sum_ind (fun _ => R) x y) (eissect (equiv_fin_add n m) (inr j))). Qed.

  Lemma vec_left_append {n m : nat} (x : Fin n -> R) (y : Fin m -> R)
    : vec_left (vec_append (x, y)) = x.
  Proof. apply path_forall; intros i. exact (vec_append_inl x y i). Qed.

  Lemma vec_right_append {n m : nat} (x : Fin n -> R) (y : Fin m -> R)
    : vec_right (vec_append (x, y)) = y.
  Proof. apply path_forall; intros j. exact (vec_append_inr x y j). Qed.

  Lemma vec_append_split {n m : nat} (z : Fin (n + m) -> R)
    : vec_append (vec_left z, vec_right z) = z.
  Proof.
    apply path_forall; intros k.
    refine (_ @ ap z (eisretr (equiv_fin_add n m) k)).
    unfold vec_append, vec_left, vec_right; cbn.
    destruct ((equiv_fin_add n m)^-1 k); reflexivity.
  Qed.

End Split.

Section Measurable.


  Global Instance measurable_vec_append `{lem : ExcludedMiddle} `{ua : Univalence}
      (n m : nat) : IsMeasurableMap (@vec_append n m).
  Proof.
    apply measurable_into_vec. intros k. unfold vec_append.
    destruct ((equiv_fin_add n m)^-1 k) as [i | j]; cbn.
    - pose proof (measurable_vec_coord n i).
      pose proof (measurable_fst (X := (Fin n -> R)) (Y := (Fin m -> R))).
      exact (measurable_compose (@fst (Fin n -> R) (Fin m -> R)) (fun x : Fin n -> R => x i)).
    - pose proof (measurable_vec_coord m j).
      pose proof (measurable_snd (X := (Fin n -> R)) (Y := (Fin m -> R))).
      exact (measurable_compose (@snd (Fin n -> R) (Fin m -> R)) (fun y : Fin m -> R => y j)).
  Qed.

  Global Instance measurable_vec_left `{lem : ExcludedMiddle} `{ua : Univalence}
      (n m : nat) : IsMeasurableMap (@vec_left n m).
  Proof.
    apply measurable_into_vec. intros i. exact (measurable_vec_coord (n + m) _).
  Qed.

  Global Instance measurable_vec_right `{lem : ExcludedMiddle} `{ua : Univalence}
      (n m : nat) : IsMeasurableMap (@vec_right n m).
  Proof.
    apply measurable_into_vec. intros j. exact (measurable_vec_coord (n + m) _).
  Qed.

End Measurable.

(** * 2. Boxes and their volumes *)

(** The set of [z] whose halves lie in [E] and [F]: [E × F] read in
    [R]ⁿ⁺ᵐ. *)
Definition vec_rect {n m : nat} (E : (Fin n -> R) -> HProp) (F : (Fin m -> R) -> HProp)
  : (Fin (n + m) -> R) -> HProp
  := fun z => rect E F (vec_left z, vec_right z).

Section Boxes.


  Lemma vec_box_rect `{ua : Univalence} (n m : nat) (a b : Fin (n + m) -> R)
    : vec_box a b = vec_rect (vec_box (vec_left a) (vec_left b))
                      (vec_box (vec_right a) (vec_right b)).
  Proof.
    apply path_subset.
    - intros z h. exact ((fun i => h _), (fun j => h _)).
    - intros z [h k] l.
      rewrite <- (eisretr (equiv_fin_add n m) l).
      destruct ((equiv_fin_add n m)^-1 l) as [i | j]; [exact (h i) | exact (k j)].
  Qed.

  Lemma vec_append_rect `{ua : Univalence}
      (n m : nat) (E : (Fin n -> R) -> HProp) (F : (Fin m -> R) -> HProp)
    : preimage vec_append (vec_rect E F) = rect E F.
  Proof.
    apply path_forall; intros [x y]. unfold preimage, vec_rect.
    rewrite vec_left_append, vec_right_append. reflexivity.
  Qed.

  Lemma prod_fin_add `{ua : Univalence} (n m : nat) (f : Fin (n + m) -> R)
    : prod_fin (n + m) f
      = prod_fin n (fun i => f (equiv_fin_add n m (inl i)))
        * prod_fin m (fun j => f (equiv_fin_add n m (inr j))).
  Proof.
    induction n as [| n IH].
    - cbn. change (prod_fin m f = 1 * prod_fin m f). cring_paths.
    - refine (@idpath _ (prod_fin _ (fun k => f (inl k)) * f (inr tt)) @ _).
      rewrite (IH (fun k => f (inl k))).
      change ((prod_fin n (fun i => f (inl (equiv_fin_add n m (inl i))))
               * prod_fin m (fun j => f (inl (equiv_fin_add n m (inr j))))) * f (inr tt)
              = (prod_fin n (fun i => f (inl (equiv_fin_add n m (inl i)))) * f (inr tt))
                * prod_fin m (fun j => f (inl (equiv_fin_add n m (inr j))))).
      cring_paths.
  Qed.

End Boxes.

(** * 3. Lebesgue measure on [R]ⁿ⁺ᵐ as a product *)

Section Product.

  Context `{HasTrChoice 0 nat}.

  Local Instance ismeasure_prod_vec_vec `{lem : ExcludedMiddle} `{ua : Univalence} (n m : nat)
    : IsMeasure (prod_measure (lebesgue_vec n) (lebesgue_vec m))
    := ismeasure_prod_measure_sf (lebesgue_vec n) (lebesgue_vec m) (exhaustion_lebesgue_vec m).

  Lemma measurable_vec_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      (n m : nat) (E : (Fin n -> R) -> HProp) (F : (Fin m -> R) -> HProp)
    (mE : is_measurable E) (mF : is_measurable F)
    : is_measurable (vec_rect E F).
  Proof.
    exact (measurable_pair (@vec_left n m) (@vec_right n m) _ (measurable_rect E F mE mF)).
  Qed.

  (** The volume of a box in [R]ⁿ⁺ᵐ is the product of its halves'. *)
  Lemma lebesgue_vec_box_split `{lem : ExcludedMiddle} `{ua : Univalence}
      (n m : nat) (a b : Fin (n + m) -> R) (hab : forall k, a k ≤ b k)
    : lebesgue_vec (n + m) (vec_box a b)
      = lebesgue_vec n (vec_box (vec_left a) (vec_left b))
        * lebesgue_vec m (vec_box (vec_right a) (vec_right b)).
  Proof.
    rewrite (lebesgue_vec_box (n + m) a b hab),
      (lebesgue_vec_box n _ _ (fun i => hab _)), (lebesgue_vec_box m _ _ (fun j => hab _)).
    rewrite of_real_mult_nonneg.
    2: { apply prod_fin_nonneg. intros i. unfold vec_left.
         pose proof (hab (equiv_fin_add n m (inl i))). linarith. }
    apply ap. exact (prod_fin_add n m _).
  Qed.

  (** [λⁿ⁺ᵐ] is the image of [λⁿ × λᵐ] under [vec_append]. *)
  Theorem lebesgue_vec_append `{lem : ExcludedMiddle} `{ua : Univalence}
      (n m : nat) (E : (Fin (n + m) -> R) -> HProp)
    (mE : is_measurable E)
    : prod_measure (lebesgue_vec n) (lebesgue_vec m) (preimage vec_append E)
      = lebesgue_vec (n + m) E.
  Proof.
    refine (measure_vec_unique (n + m)
              (epushforward vec_append (prod_measure (lebesgue_vec n) (lebesgue_vec m)))
              (IsMeasure0 := ismeasure_epushforward vec_append _) _ E mE).
    intros a b hab. rewrite (lebesgue_vec_box_split n m a b hab).
    refine (_ @ prod_measure_rect_sf _ _ (exhaustion_lebesgue_vec m) _ _
                  (measurable_vec_box n _ _) (measurable_vec_box m _ _)).
    unfold epushforward. apply ap.
    exact (ap (preimage vec_append) (vec_box_rect n m a b) @ vec_append_rect n m _ _).
  Qed.

  (** Tao's Proposition 1.7.11, existence: [λⁿ⁺ᵐ(E × F) = λⁿ(E) λᵐ(F)]. *)
  Theorem lebesgue_vec_rect `{lem : ExcludedMiddle} `{ua : Univalence}
      (n m : nat) (E : (Fin n -> R) -> HProp) (F : (Fin m -> R) -> HProp)
    (mE : is_measurable E) (mF : is_measurable F)
    : lebesgue_vec (n + m) (vec_rect E F) = lebesgue_vec n E * lebesgue_vec m F.
  Proof.
    rewrite <- (lebesgue_vec_append n m _ (measurable_vec_rect n m E F mE mF)).
    rewrite vec_append_rect.
    exact (prod_measure_rect_sf _ _ (exhaustion_lebesgue_vec m) _ _ mE mF).
  Qed.

  (** Tao's Proposition 1.7.11, uniqueness: a measure on [R]ⁿ⁺ᵐ giving
      every [E × F] the value [λⁿ(E) λᵐ(F)] is [λⁿ⁺ᵐ]. *)
  Theorem measure_vec_rect_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (n m : nat) (rho : ((Fin (n + m) -> R) -> HProp) -> ennreal)
    `{!IsMeasure rho}
    (hrect : forall E F, is_measurable E -> is_measurable F
             -> rho (vec_rect E F) = lebesgue_vec n E * lebesgue_vec m F)
    (E : (Fin (n + m) -> R) -> HProp) (mE : is_measurable E)
    : rho E = lebesgue_vec (n + m) E.
  Proof.
    refine (measure_vec_unique (n + m) rho _ E mE).
    intros a b hab. rewrite (lebesgue_vec_box_split n m a b hab), vec_box_rect.
    exact (hrect _ _ (measurable_vec_box n _ _) (measurable_vec_box m _ _)).
  Qed.

End Product.

(** * 4. Examples *)

(** [equiv_fin_add] computes on constructors, so joining reads off the
    halves by [idpath]. *)
Example vec_append_first (x : Fin 1 -> R) (y : Fin 2 -> R)
  : vec_append (x, y) (equiv_fin_add 1 2 (inl fin_zero)) = x fin_zero
  := idpath.

Example vec_append_last (x : Fin 1 -> R) (y : Fin 2 -> R)
  : vec_append (x, y) (equiv_fin_add 1 2 (inr fin_last)) = y fin_last
  := idpath.

Example vec_left_at {n m : nat} (z : Fin (n + m) -> R) (i : Fin n)
  : vec_left z i = z (equiv_fin_add n m (inl i))
  := idpath.

Example vec_right_at {n m : nat} (z : Fin (n + m) -> R) (j : Fin m)
  : vec_right z j = z (equiv_fin_add n m (inr j))
  := idpath.

Example vec_rect_at {n m : nat} (E : (Fin n -> R) -> HProp) (F : (Fin m -> R) -> HProp)
  (z : Fin (n + m) -> R)
  : vec_rect E F z = E (vec_left z) ⊓ F (vec_right z)
  := idpath.

Example vec_left_append_at `{Funext} (x : Fin 1 -> R) (y : Fin 2 -> R)
  : vec_left (vec_append (x, y)) = x
  := vec_left_append x y.
