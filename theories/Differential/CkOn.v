(** [Cᵏ] maps on an open subset [U] of [Rⁿ]. A map [f : Rⁿ → R] is
    [Cᴷ] on [U] when some family of iterated partials of [f] up to
    order [K] exists on [U] with its partials continuous there
    (Tensor/IteratedPartialsOpen's two predicates, under a truncated
    existential). It is smooth on [U] when one family serves for every
    order. A map into [Rᵐ] is [Cᴷ] or smooth when each coordinate is.
    At [K = 0] the predicate says nothing, so the theorems are stated
    at [S K].

    The recursion through first partials: [f] is [C^{K+1}] on [U] when
    its first partials [D j] exist and are continuous on [U] and each
    is [Cᴷ] there ([isckon_of_partials]); conversely the first partials
    of a [C^{K+1}] map are [Cᴷ] ([partials_isckon]) and exist and are
    continuous ([partials_of_isckon]). A family for [f] is built from
    families [Q j] for the [D j] by [P (w ++ [j]) = Q j w], since a word
    is read from its last letter (Hierarchy/ListSnoc's [snoc_family]). Constants,
    coordinates, sums and finite sums are [Cᴷ] for every [K], and a
    [C^{K+1}] map is [Cᴷ] with the same family. Products and
    composition are in Differential/CkOnCompose. Examples: the four
    predicates unfold to their statements.

    Original, following Lebl, *Basic Analysis II*, version 6.3,
    Definition 8.6.1 (p. 60), for the definition.

    Contents:
    1. [Cᴷ] and smooth maps on an open set
    2. The recursion through first partials
    3. Constants, coordinates and sums

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListSnoc FinSets Operations Notations Orders.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteDecidable.
From Quince.Algebra Require Import Module FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Analysis Require Import Derivatives FrechetDerivative OpenVec PartialIncrement
  Gradient DirectionalDerivative ContinuityVec.
From Quince.Tensor Require Import IteratedPartialsOpen.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. [Cᴷ] and smooth maps on an open set *)

(** [f] is [Cᴷ] on [U]: its iterated partials up to order [K] exist on
    [U] and are continuous there. *)
Definition IsCkOn `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> R) : Type
  := merely {P : list (Fin n) -> fvec (R := R) n -> R
             & prod (IsIteratedPartialsOn U K f P) (PartialsContinuousOn U K P)}.

(** [f] is smooth on [U]: one family of iterated partials serves for
    every order. *)
Definition IsSmoothOn `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R) : Type
  := merely {P : list (Fin n) -> fvec (R := R) n -> R
             & forall K, prod (IsIteratedPartialsOn U K f P) (PartialsContinuousOn U K P)}.

(** Maps into [Rᵐ], coordinate by coordinate. *)
Definition IsCkMapOn `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> fvec (R := R) m) : Type
  := forall i, IsCkOn U K (fun y => f y i).

Definition IsSmoothMapOn `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (U : fvec (R := R) n -> HProp)
  (f : fvec (R := R) n -> fvec (R := R) m) : Type
  := forall i, IsSmoothOn U (fun y => f y i).

Example isckon_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (K : nat) (f : fvec (R := R) n -> R)
  : IsCkOn U K f
    = merely {P : list (Fin n) -> fvec (R := R) n -> R
              & prod (IsIteratedPartialsOn U K f P) (PartialsContinuousOn U K P)}
  := idpath.

Example issmoothon_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
  : IsSmoothOn U f
    = merely {P : list (Fin n) -> fvec (R := R) n -> R
              & forall K, prod (IsIteratedPartialsOn U K f P) (PartialsContinuousOn U K P)}
  := idpath.

Example isckmapon_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (U : fvec (R := R) n -> HProp) (K : nat)
  (f : fvec (R := R) n -> fvec (R := R) m)
  : IsCkMapOn U K f = forall i, IsCkOn U K (fun y => f y i)
  := idpath.

Example issmoothmapon_at `{lem : ExcludedMiddle} `{ua : Univalence}
    {n m : nat} (U : fvec (R := R) n -> HProp)
  (f : fvec (R := R) n -> fvec (R := R) m)
  : IsSmoothMapOn U f = forall i, IsSmoothOn U (fun y => f y i)
  := idpath.

(** Every map is [C⁰]: the constant family serves. *)
Lemma isckon_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
  : IsCkOn U 0 f.
Proof.
  apply tr. exists (fun _ => f). split; [split|].
  - intros y _. reflexivity.
  - intros w hw. destruct (not_lt_zero_r _ hw).
  - intros w hw. destruct (not_lt_zero_r _ hw).
Qed.

(** A smooth map is [Cᴷ] for every [K]. *)
Lemma issmoothon_isckon `{lem : ExcludedMiddle} `{ua : Univalence}
    {n : nat} (U : fvec (R := R) n -> HProp) (f : fvec (R := R) n -> R)
  (hf : IsSmoothOn U f) (K : nat) : IsCkOn U K f.
Proof. strip_truncations. destruct hf as [P hP]. exact (tr (P; hP K)). Qed.

Section CkOn.

  (** * 2. The recursion through first partials *)

  (** The first partials of a [C^{K+1}] map exist and are continuous
      on [U]. *)
  Lemma partials_of_isckon `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
    (f : fvec (R := R) n -> R) (hf : IsCkOn U (S K) f)
    : merely {D : Fin n -> fvec (R := R) n -> R
              & prod (forall y, U y -> forall j, rpartial f y j (D j y))
                     (forall y, U y -> continuous_at_vec (fun z j => D j z) y)}.
  Proof.
    strip_truncations. destruct hf as [P [hP hc]].
    apply tr. exists (fun j => P [j]). split.
    - intros y u j. refine (Trunc_rec _ (oU y u)). intros [r [pr hr]].
      exact (rpartial_local (P nil) f y j _ r pr (fun k hk => fst hP (y + k) (hr k hk))
               (snd hP nil _ y u j)).
    - intros y u. exact (hc nil _ y u).
  Qed.

  (** Lebl's Definition 8.6.1 one order at a time, downwards: the first
      partials of a [C^{K+1}] map are [Cᴷ]. *)
  Lemma partials_isckon `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
    (f : fvec (R := R) n -> R) (hf : IsCkOn U (S K) f) (D : Fin n -> fvec (R := R) n -> R)
    (hD : forall y, U y -> forall j, rpartial f y j (D j y))
    : forall j, IsCkOn U K (D j).
  Proof.
    intro j. strip_truncations. destruct hf as [P [hP hc]].
    apply tr. exists (fun w => P (w ++ [j])). split; [split|].
    - intros y u. refine (Trunc_rec _ (oU y u)). intros [r [pr hr]].
      exact (uniqueness_limite _ _ _ _
               (rpartial_local (P nil) f y j _ r pr (fun k hk => fst hP (y + k) (hr k hk))
                  (snd hP nil _ y u j))
               (hD y u j)).
    - intros w hw y u i.
      refine (snd hP (w ++ [j]) _ y u i).
      rewrite length_snoc. exact (leq_succ hw).
    - intros w hw y u.
      refine (hc (w ++ [j]) _ y u).
      rewrite length_snoc. exact (leq_succ hw).
  Qed.

  (** A [C^{K+1}] map is [Cᴷ], with the same family. *)
  Lemma isckon_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (U : fvec (R := R) n -> HProp) (K : nat)
    (f : fvec (R := R) n -> R) (hf : IsCkOn U (S K) f) : IsCkOn U K f.
  Proof.
    strip_truncations. destruct hf as [P [hP hc]].
    apply tr. exists P. split; [split|].
    - exact (fst hP).
    - intros w hw. exact (snd hP w (leq_succ_r hw)).
    - intros w hw. exact (hc w (leq_succ_r hw)).
  Qed.

  Lemma isckmapon_le `{lem : ExcludedMiddle} `{ua : Univalence}
      {n m : nat} (U : fvec (R := R) n -> HProp) (K : nat)
    (f : fvec (R := R) n -> fvec (R := R) m) (hf : IsCkMapOn U (S K) f) : IsCkMapOn U K f.
  Proof. intro i. exact (isckon_le U K _ (hf i)). Qed.

  (** And upwards: a map whose first partials exist, are continuous and
      are [Cᴷ] on [U] is [C^{K+1}] there. *)
  Theorem isckon_of_partials `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (K : nat) (f : fvec (R := R) n -> R) (D : Fin n -> fvec (R := R) n -> R)
    (hD : forall y, U y -> forall j, rpartial f y j (D j y))
    (hc : forall y, U y -> continuous_at_vec (fun z j => D j z) y)
    (hk : forall j, IsCkOn U K (D j))
    : IsCkOn U (S K) f.
  Proof.
    pose proof (finite_choice _ (fun _ => tt) hk) as hQ. strip_truncations.
    set (Q := fun j => (hQ j).1).
    apply tr. exists (snoc_family f Q). split; [split|].
    - intros y _. reflexivity.
    - intros w hw y u i. destruct (nil_or_snoc w) as [e | [v [j e]]]; destruct e^.
      + change (rpartial f y i (Q i nil y)).
        exact (transport (rpartial f y i) (fst (fst (hQ i).2) y u)^ (hD y u i)).
      + rewrite (snoc_family_snoc f Q v j).
        rewrite (snoc_family_snoc f Q (i :: v) j).
        refine (snd (fst (hQ j).2) v _ y u i).
        rewrite length_snoc in hw. exact (leq_pred' hw).
    - intros w hw y u. destruct (nil_or_snoc w) as [e | [v [j e]]]; destruct e^.
      + refine (Trunc_rec _ (oU y u)). intros [r [pr hr]].
        refine (continuous_at_vec_local _ _ y r pr _ (hc y u)).
        intros k hkr. apply path_forall; intro i.
        exact (fst (fst (hQ i).2) (y + k) (hr k hkr))^.
      + assert (ef : (fun z i => snoc_family f Q (i :: v ++ [j]) z)
                    = (fun z i => Q j (i :: v) z)).
        { apply path_forall; intro z; apply path_forall; intro i.
          exact (ap10 (snoc_family_snoc f Q (i :: v) j) z). }
        rewrite ef. refine (snd (hQ j).2 v _ y u).
        rewrite length_snoc in hw. exact (leq_pred' hw).
  Qed.

  (** * 3. Constants, coordinates and sums *)

  Lemma isckon_const `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
    (c : R) : IsCkOn U K (fun _ : fvec (R := R) n => c).
  Proof.
    revert c. induction K as [| K IH]; intro c; [exact (isckon_zero U _)|].
    apply (isckon_of_partials U oU K _ (fun _ _ => 0)).
    - intros y _ j. exact (derivable_pt_lim_const c 0).
    - intros y _. exact (continuous_at_vec_const (fun _ => 0) y).
    - intros _. exact (IH 0).
  Qed.

  (** The [j]th partial of the [i]th coordinate is the constant
      [fbasis n i j]. *)
  Lemma rpartial_coord `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (i : Fin n) (y : fvec (R := R) n) (j : Fin n)
    : rpartial (fun z => z i) y j (fbasis n i j).
  Proof.
    rewrite rpartial_at.
    pose proof (grad_partial (dot (fbasis n i)) y (fbasis n i) (grad_dot (fbasis n i) y) j)
      as hp.
    refine (transport (fun g => partial g y j fin_last (fbasis n i j)) _ hp).
    apply path_forall; intro z. apply path_forall; intro t.
    change (dot (fbasis n i) z = z i). rewrite dot_comm. exact (dot_fbasis_r z i).
  Qed.

  Lemma isckon_coord `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
    (i : Fin n) : IsCkOn U K (fun y => y i).
  Proof.
    destruct K as [| K]; [exact (isckon_zero U _)|].
    apply (isckon_of_partials U oU K _ (fun j _ => fbasis n i j)).
    - intros y _ j. exact (rpartial_coord i y j).
    - intros y _. exact (continuous_at_vec_const (fbasis n i) y).
    - intro j. exact (isckon_const U oU K _).
  Qed.

  Lemma isckon_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
    (f g : fvec (R := R) n -> R) (hf : IsCkOn U K f) (hg : IsCkOn U K g)
    : IsCkOn U K (fun y => f y + g y).
  Proof.
    revert f g hf hg. induction K as [| K IH]; intros f g hf hg; [exact (isckon_zero U _)|].
    pose proof (partials_of_isckon U oU K f hf) as hDf.
    pose proof (partials_of_isckon U oU K g hg) as hDg.
    strip_truncations. destruct hDf as [Df [hDf cf]], hDg as [Dg [hDg cg]].
    apply (isckon_of_partials U oU K _ (fun j z => Df j z + Dg j z)).
    - intros y u j. exact (derivable_pt_lim_plus _ _ 0 _ _ (hDf y u j) (hDg y u j)).
    - intros y u. exact (continuous_at_vec_plus _ _ y (cf y u) (cg y u)).
    - intro j. exact (IH _ _ (partials_isckon U oU K f (tr hf) Df hDf j)
                       (partials_isckon U oU K g (tr hg) Dg hDg j)).
  Qed.

  Lemma isckon_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U) (K : nat)
    {k : nat} (F : Fin k -> fvec (R := R) n -> R) (hF : forall l, IsCkOn U K (F l))
    : IsCkOn U K (fun y => sum_fin k (fun l => F l y)).
  Proof.
    induction k as [| k IH]; [exact (isckon_const U oU K 0)|].
    exact (isckon_plus U oU K _ (F (inr tt)) (IH (fun l => F (inl l)) (fun l => hF (inl l)))
             (hF (inr tt))).
  Qed.

End CkOn.
