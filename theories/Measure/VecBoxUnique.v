(** Boxes determine Lebesgue measure on [R]ⁿ. The closed boxes
    [vec_box a b] with [a ≤ b], together with the empty set, form a
    π-system [is_vec_box]: two boxes meet in the box of the larger lower
    and smaller upper ends, which is empty unless those are ordered. They
    generate [measurable_vec]: the set [{x | x i ≤ t}] is the union of
    the boxes [[-(k+1), k+1]] in every coordinate but the [i]-th, where
    the box ends at [t], so every coordinate is measurable for the
    σ-algebra the boxes generate (MeasurableReal's
    [measurable_real_of_le]), and so is every cylinder. The cubes are
    boxes exhausting [lebesgue_vec n], so by Measure/SigmaFiniteUnique
    a measure giving every box the product of its side lengths is
    [lebesgue_vec n] on the measurable sets ([measure_vec_unique]).
    The σ-algebra the boxes generate is resized, as [measurable_vec] is,
    and read at two universes in [generated_vec_box]: where
    [lebesgue_vec] is a measure, the σ-algebras [vec_generated]
    quantifies over and those the Borel sets quantify over have their
    values in different universes.

    Original; Durrett, *Probability: Theory and Examples*, 5th edition
    (version of 11 January 2019), the paragraph after Theorem 1.7.1,
    p. 38, for the statement, there from the values on products of
    Borel sets, here on closed boxes, by Theorem A.1.5, p. 457; Tao,
    *An Introduction to Measure Theory* (2011, preliminary version),
    Proposition 1.7.11, p. 197, the uniqueness for two factors.

    Contents:
    1. Boxes, a π-system
    2. Boxes generate the σ-algebra
    3. Uniqueness

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Fin Operations Notations Orders HPropLattice Subsets
  Projective.
From Quince.Reals Require Import Axioms Derived Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import CompactBox DistSet.
From Quince.Measure Require Import SigmaAlgebra SigmaGenerated MeasurableMap Borel PiLambda
  ExtendedReal Measure MeasurableReal SigmaFinite VecSigma LebesgueVec SigmaFiniteUnique.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.
#[local] Existing Instance issigmaalgebra_R.

(** * 1. Boxes, a π-system *)

(** A box with ordered ends, or the empty set. *)
Definition is_vec_box `{ua : Univalence} `{Funext} {n : nat} (E : (Fin n -> R) -> HProp) : Type
  := ({a : Fin n -> R & {b : Fin n -> R & ((forall i, a i ≤ b i) * (vec_box a b = E))%type}}
      + (E = ⊥))%type.

Section VecBoxUnique.


  Example is_vec_box_bot `{ua : Univalence}
      (n : nat) : is_vec_box (⊥ : (Fin n -> R) -> HProp) := inr idpath.

  Lemma vec_box_empty `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (a b : Fin n -> R) (h : ~ (forall i, a i ≤ b i))
    : vec_box a b = ⊥.
  Proof.
    apply path_subset; intros x w; [| exact (Empty_rec w)].
    apply h. intros i. pose proof (fst (w i)). pose proof (snd (w i)). linarith.
  Qed.

  (** Every box is one, whatever its ends. *)
  Lemma is_vec_box_any `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (a b : Fin n -> R) : is_vec_box (vec_box a b).
  Proof.
    destruct (LEM (forall i, a i ≤ b i) _) as [h | h].
    - exact (inl (a; (b; (h, idpath)))).
    - exact (inr (vec_box_empty n a b h)).
  Qed.

  Lemma vec_box_meet `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (a b a' b' : Fin n -> R)
    : vec_box a b ⊓ vec_box a' b'
      = vec_box (fun i => Rmax (a i) (a' i)) (fun i => Rmin (b i) (b' i)).
  Proof.
    apply path_subset; intros x w.
    - intros i. destruct w as [w w']. destruct (w i) as [l u], (w' i) as [l' u'].
      exact (Rmax_lub _ _ _ l l', Rmin_glb _ _ _ u u').
    - split; intros i; destruct (w i) as [l u];
        pose proof (Rmax_l (a i) (a' i)); pose proof (Rmax_r (a i) (a' i));
        pose proof (Rmin_l (b i) (b' i)); pose proof (Rmin_r (b i) (b' i));
        split; linarith.
  Qed.

  Global Instance ispisystem_vec_box `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : IsPiSystem (@is_vec_box _ _ n).
  Proof.
    intros U V cU cV.
    destruct cU as [[a [b [_ p]]] | p]; [| rewrite p;
      exact (inr (path_subset _ _ (fun x w => fst w) (fun x e => Empty_rec e)))].
    destruct cV as [[a' [b' [_ q]]] | q]; [| rewrite q;
      exact (inr (path_subset _ _ (fun x w => snd w) (fun x e => Empty_rec e)))].
    destruct p, q. rewrite vec_box_meet. exact (is_vec_box_any n _ _).
  Qed.

  Lemma measurable_is_vec_box `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (E : (Fin n -> R) -> HProp) (c : is_vec_box E)
    : is_measurable E.
  Proof.
    destruct c as [[a [b [_ p]]] | p]; [destruct p; exact (measurable_vec_box n a b) |].
    rewrite p. apply measurable_bot.
  Qed.

  (** * 2. Boxes generate the σ-algebra *)

  (** The box [[-(k+1), k+1]] in every coordinate but the [i]-th, where it
      ends at [t]. *)
  Definition ray_box `{ua : Univalence}
      {n : nat} (i : Fin n) (t : R) (k : nat) : (Fin n -> R) -> HProp
    := vec_box (fun _ => - INR (S k))
         (fun j => match dec_paths j i with inl _ => t | inr _ => INR (S k) end).

  Example ray_box_at `{ua : Univalence} (n : nat) (i : Fin n) (t : R) (k : nat) (x : Fin n -> R)
    : ray_box i t k x
      = Build_HProp (forall j, (- INR (S k) ≤ x j)
                               * (x j ≤ match dec_paths j i with
                                        | inl _ => t | inr _ => INR (S k) end))%type
    := idpath.

  Lemma ray_box_sup `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (i : Fin n) (t : R)
    : preimage (fun x : Fin n -> R => x i) (ray_le t) = sup (ray_box i t).
  Proof.
    apply path_subset; intros x w.
    - pose proof (vec_nat_bound n x) as h. strip_truncations. destruct h as [N h].
      refine (tr (N; _)). intros j.
      destruct (nat_bound_weaken N (S N) (leq_succ_r (leq_refl _)) _ (h j)) as [l u].
      refine (l, _). destruct (dec_paths j i) as [p | _]; [destruct p; exact w | exact u].
    - strip_truncations. destruct w as [k w]. pose proof (snd (w i)) as u. cbn in u.
      destruct (dec_paths i i) as [_ | ne]; [exact u | exact (Empty_rec (ne idpath))].
  Qed.

  (** The σ-algebra the boxes generate, resized as [measurable_vec] is,
      so that [measurable_vec]'s generated σ-algebra reaches it at the
      universe [lebesgue_vec] fixes. *)
  Local Definition box_generated `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) : Measurable (Fin n -> R)
    := fun E => resize_hprop
                  (@Build_HProp (measurable_generated (@is_vec_box _ _ n) E)
                     (@measurable_hprop _ _ (issigmaalgebra_generated (@is_vec_box _ _ n)) E)).

  Local Lemma box_generated_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (E : (Fin n -> R) -> HProp)
    : box_generated n E <-> measurable_generated (@is_vec_box _ _ n) E.
  Proof. exact (resize_hprop_iff _). Qed.

  Local Definition issigmaalgebra_box_generated `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat)
    : @IsSigmaAlgebra (Fin n -> R) (box_generated n).
  Proof.
    pose (G := issigmaalgebra_generated (@is_vec_box _ _ n)).
    snapply Build_IsSigmaAlgebra.
    - intros U. exact (trunctype_istrunc (resize_hprop _)).
    - exact (snd (box_generated_iff n _) (@measurable_bot _ _ G)).
    - intros U V mU h. apply (snd (box_generated_iff n _)).
      exact (@measurable_complement_of _ _ G U V (fst (box_generated_iff n _) mU) h).
    - intros U mU. apply (snd (box_generated_iff n _)).
      exact (@measurable_sup _ _ G U (fun k => fst (box_generated_iff n _) (mU k))).
  Qed.

  Example box_generated_box `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (a b : Fin n -> R) : box_generated n (vec_box a b)
    := snd (box_generated_iff n _) (generated_base _ _ (is_vec_box_any n a b)).

  Lemma box_generated_coord `{lem : ExcludedMiddle} `{ua : Univalence} (n : nat) (i : Fin n)
    : @IsMeasurableMap _ _ (box_generated n) _ (fun x : Fin n -> R => x i).
  Proof.
    pose proof (issigmaalgebra_box_generated n).
    refine (@measurable_real_of_le _ _ _ (box_generated n) _ _ _). intros t.
    rewrite ray_box_sup. refine (@measurable_sup _ (box_generated n) _ _ _).
    intros k. exact (snd (box_generated_iff n _) (generated_base _ _ (is_vec_box_any n _ _))).
  Qed.

  (** The two [box_generated] below differ in the universe of their
      values: the first is the one [vec_generated] quantifies over, the
      second the one the Borel sets of [R] quantify over, and the two
      differ where [lebesgue_vec] is a measure. *)
  Theorem generated_vec_box `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (E : (Fin n -> R) -> HProp) (mE : vec_generated n E)
    : measurable_generated (@is_vec_box _ _ n) E.
  Proof.
    pose proof (issigmaalgebra_box_generated n).
    apply (fst (box_generated_iff n E)).
    refine (@generated_least _ _ (box_generated n) _ _ E mE).
    intros V [i [U [mU p]]]. destruct p.
    exact (snd (box_generated_iff n _) (fst (box_generated_iff n _) (box_generated_coord n i U mU))).
  Qed.

  (** * 3. Uniqueness *)

  Context `{HasTrChoice 0 nat}.

  Theorem measure_vec_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (n : nat) (rho : ((Fin n -> R) -> HProp) -> ennreal)
    `{!IsMeasure rho}
    (hbox : forall a b, (forall i, a i ≤ b i) -> rho (vec_box a b) = lebesgue_vec n (vec_box a b))
    (E : (Fin n -> R) -> HProp) (mE : is_measurable E)
    : rho E = lebesgue_vec n E.
  Proof.
    pose (ex := exhaustion_lebesgue_vec n).
    assert (cT : forall k, is_vec_box (exh_set ex k)).
    { intros k. refine (inl (_; (_; (_, idpath)))). intros i.
      pose proof (INR_nonneg (S k)). linarith. }
    assert (agree : forall U, is_vec_box U -> lebesgue_vec n U = rho U).
    { intros U [[a [b [h p]]] | p]; [destruct p; exact (hbox a b h)^ |].
      rewrite p. exact (emeasure_bot @ emeasure_bot^). }
    exact (measure_unique_sf (@is_vec_box _ _ n) (measurable_is_vec_box n)
             (fun U mU => generated_vec_box n U (fst (measurable_vec_iff n U) mU))
             (lebesgue_vec n) rho (exh_set ex) cT (exh_increasing ex) (exh_cover ex)
             (exh_finite ex) agree E mE)^.
  Qed.

End VecBoxUnique.
