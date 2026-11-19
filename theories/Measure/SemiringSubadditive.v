(** A pre-measure on a semiring of sets is countably subadditive, so the
    Carathéodory extension of [SemiringExtension] applies to every
    pre-measure on a semiring. Three steps, in a semiring [C] whose
    differences split into disjoint sequences of members:

    - Disjoint members [Dₖ] inside a member [F] have [Σₖ μ₀ Dₖ ≤ μ₀ F]
      ([premeasure_disjoint_esum_le]), by induction on the number of
      terms: [F] is [D₀] and the pieces [Rⱼ] of [F \ D₀], the later [Dₖ]
      lie in the union of the [Rⱼ], and the induction applies inside
      each [Rⱼ].
    - A member minus finitely many members splits into a disjoint
      sequence of members ([semiring_diff_upto]): split each piece of
      the step before, choose the splits, and list them along
      [diag_pair], which is injective.
    - When [⋃ₙ Fₙ] is a member, the pieces of the disjoint differences
      [Fₙ \ (F₀ ∪ ... ∪ Fₙ₋₁)], listed along [diag_pair], are disjoint
      members with union [⋃ₙ Fₙ], and the pieces of each [Fₙ] sum to
      at most [μ₀ Fₙ] ([premeasure_sigma_subadditive]).

    Original, following Durrett, *Probability: Theory and Examples*
    (5th edition, version of 11 January 2019), Lemma 1.1.10 (b), p. 5,
    read on the rendered page, which bounds a set of the algebra of
    finite disjoint unions by finitely many covering sets, assuming only
    finite additivity; here countably many members, assuming countable
    additivity. [premeasure_disjoint_esum_le] is the inequality of
    appendix A.1, p. 456, proved there on that algebra; here the pieces
    stay sequences of members. Countable choice
    ([HasTrChoice 0 nat]) picks the splits.

    Contents:
    1. Sums of finite sums
    2. Disjoint members inside a member
    3. A member minus finitely many members
    4. Countable subadditivity, and the extension

    Layer: Measure.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Universes.TruncType ExcludedMiddle
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Monoid RangeSum DiagonalSum
  Projective HPropLattice CompleteLattice Subsets.
From Quince.Measure Require Import SigmaAlgebra FiniteMeasure ExtendedReal ExtendedSup
  ExtendedSeries Measure SigmaGenerated Caratheodory MeasureLimits DisjointDifferences
  SetAlgebra HahnKolmogorov SetSemiring SemiringExtension.

Local Open Scope hierarchy_scope.

(** * 1. Sums of finite sums *)

Lemma esum_sum_range `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (u : nat -> nat -> ennreal) (N : nat)
  : esum (fun j => sum_range (fun k => u k j) N) = sum_range (fun k => esum (u k)) N.
Proof.
  induction N as [| N IH]; [exact esum_zero |].
  exact (esum_plus _ _ @ ap (fun w => w + esum (u N)) IH).
Qed.

(** A double sequence listed along [diag_pair]. *)
Definition diag_flat {X : Type} (E : nat -> nat -> X -> HProp) : nat -> X -> HProp
  := fun m => E (fst (diag_pair m)) (snd (diag_pair m)).

Example diag_flat_five {X : Type} (E : nat -> nat -> X -> HProp)
  : diag_flat E 5 = E 2%nat 0%nat := idpath.

Lemma disjoint_diag_flat {X : Type} (E : nat -> nat -> X -> HProp)
  (dE : forall k, Disjoint (E k))
  (dk : forall k k' j j' x, E k j x -> E k' j' x -> k = k')
  : Disjoint (diag_flat E).
Proof.
  intros a b x u v. apply diag_pair_injective. unfold diag_flat in u, v.
  destruct (diag_pair a) as [k j], (diag_pair b) as [k' j']. cbn in u, v.
  destruct (dk k k' j j' x u v). exact (ap (pair k) (dE k j j' x u v)).
Qed.

Lemma sup_diag_flat {X : Type} (E : nat -> nat -> X -> HProp) (x : X)
  : sup (diag_flat E) x <-> merely {k : nat & sup (E k) x}.
Proof.
  split.
  - intro w. strip_truncations. exact (tr (fst (diag_pair w.1); tr (snd (diag_pair w.1); w.2))).
  - intro w. strip_truncations. destruct w as [k w]. strip_truncations. destruct w as [j u].
    refine (tr ((k + tri (k + j))%nat; _)). unfold diag_flat.
    rewrite (diag_pair_surjective k j). exact u.
Qed.

Section Subadditive.

  Context {X : Type} (C : (X -> HProp) -> Type) `{!IsSetSemiring C} (mu0 : (X -> HProp) -> ennreal).

  (** * 2. Disjoint members inside a member *)

  (** A member inside the union of disjoint members [Rⱼ] is the sum of
      its meets with them. *)
  Lemma premeasure_restrict `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} (U : X -> HProp) (sU : C U) (R : nat -> X -> HProp)
    (sR : forall j, C (R j)) (dR : Disjoint R) (c : subset U (sup R))
    : mu0 U = esum (fun j => mu0 (U ⊓ R j)).
  Proof.
    assert (e : sup (fun j => U ⊓ R j) = U).
    { apply path_subset; [intros x w; strip_truncations; exact (fst w.2) |].
      intros x u. pose proof (c x u) as w. strip_truncations. exact (tr (w.1; (u, w.2))). }
    pose proof (premeasure_sigma_additive (fun j => U ⊓ R j)
                  (fun j => setsemi_meet U (R j) sU (sR j))
                  (fun m n x u v => dR m n x (snd u) (snd v)) (transport C e^ sU)) as s.
    rewrite e in s. exact (sup_seq_of_is_sup _ _ s)^.
  Qed.

  Theorem premeasure_disjoint_sum_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} (N : nat)
    : forall (F : X -> HProp) (D : nat -> X -> HProp), C F -> (forall k, C (D k)) -> Disjoint D
      -> (forall k, subset (D k) F) -> sum_range (fun k => mu0 (D k)) N ≤ mu0 F.
  Proof.
    induction N as [| N IH]; intros F D sF sD dD p; [exact (zero_le _) |].
    refine (Trunc_rec (fun R => _) (setsemi_diff F (D 0%nat) sF (sD 0%nat))).
    destruct R as [R [[sR dR] eR]].
    rewrite (premeasure_split_seq C mu0 F (D 0%nat) sF (sD 0%nat) R (sR, dR, eR)).
    refine (transport (fun w => w ≤ _) (fold_range_shift _ N)^ _).
    assert (e0 : mu0 (F ⊓ D 0%nat) = mu0 (D 0%nat)).
    { apply ap, path_subset; [intros x w; exact (snd w) | intros x u; exact (p 0%nat x u, u)]. }
    rewrite e0. refine (ennreal_plus_le_compat _ _ _ _ (reflexivity _) _).
    assert (cR : forall k, subset (D (S k)) (sup R)).
    { intros k x u. apply (snd (eR x)).
      exact (p (S k) x u, fun v => neq_nat_zero_succ k (dD _ _ x v u)). }
    refine (transport (fun w => w ≤ _)
              (ap (fun f => sum_range f N)
                 (path_forall _ _ (fun k => premeasure_restrict _ (sD (S k)) R sR dR (cR k))))^ _).
    rewrite <- esum_sum_range. apply esum_mono. intro j.
    exact (IH (R j) (fun k => D (S k) ⊓ R j) (sR j)
             (fun k => setsemi_meet _ _ (sD (S k)) (sR j))
             (fun m n x u v => path_nat_succ _ _ (dD (S m) (S n) x (fst u) (fst v)))
             (fun k x w => snd w)).
  Qed.

  Corollary premeasure_disjoint_esum_le `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} (F : X -> HProp) (D : nat -> X -> HProp) (sF : C F)
    (sD : forall k, C (D k)) (dD : Disjoint D) (p : forall k, subset (D k) F)
    : esum (fun k => mu0 (D k)) ≤ mu0 F.
  Proof. exact (esum_le _ _ (fun N => premeasure_disjoint_sum_le N F D sF sD dD p)). Qed.

  (** * 3. A member minus finitely many members *)

  Context `{HasTrChoice 0 nat}.

  Theorem semiring_diff_upto `{ua : Univalence} (U : X -> HProp) (sU : C U) (V : nat -> X -> HProp)
    (sV : forall n, C (V n)) (m : nat)
    : merely {D : nat -> X -> HProp & IsSemiringSplit C U (union_upto V m) D}.
  Proof.
    induction m as [| m IH]; [exact (setsemi_diff U (V 0%nat) sU (sV 0%nat)) |].
    refine (Trunc_rec (fun D => _) IH). destruct D as [D [[sD dD] eD]].
    pose (B := fun k => {E : nat -> X -> HProp & IsSemiringSplit C (D k) (V (S m)) E}).
    assert (hB : forall k, IsHSet (B k)) by (intro k; exact _).
    refine (Trunc_rec (fun E : forall k, B k => _)
              (hasochoice B hB (fun k => setsemi_diff (D k) (V (S m)) (sD k) (sV (S m))))).
    refine (tr (diag_flat (fun k => (E k).1); (_, _, _))).
    - intro n. exact (fst (fst (E (fst (diag_pair n))).2) (snd (diag_pair n))).
    - apply disjoint_diag_flat; [intro k; exact (snd (fst (E k).2)) |].
      intros k k' j j' x u v.
      exact (dD k k' x (fst (fst (snd (E k).2 x) (tr (j; u))))
                       (fst (fst (snd (E k').2 x) (tr (j'; v))))).
    - intro x. refine (iff_compose (sup_diag_flat _ x) _). split.
      + intro w. strip_truncations. destruct w as [k w].
        destruct (fst (snd (E k).2 x) w) as [d nv].
        destruct (fst (eD x) (tr (k; d))) as [u nu].
        refine (u, fun z => _). strip_truncations. destruct z as [z | z]; [exact (nu z) | exact (nv z)].
      + intros [u nu]. pose proof (snd (eD x) (u, fun z => nu (tr (inl z)))) as w.
        strip_truncations. destruct w as [k d].
        exact (tr (k; snd (snd (E k).2 x) (d, fun z => nu (tr (inr z))))).
  Qed.

  (** The disjoint differences of the unions [F₀ ∪ ... ∪ Fₙ] split
      into disjoint members. *)
  Lemma semiring_seq_diff_split `{ua : Univalence}
      (F : nat -> X -> HProp) (sF : forall n, C (F n)) (n : nat)
    : merely {D : nat -> X -> HProp & ((forall j, C (D j)) * Disjoint D
                * (forall x, sup D x <-> seq_diff (union_upto F) n x))%type}.
  Proof.
    destruct n as [| k].
    - refine (Trunc_rec (fun D => tr (D.1; (fst D.2, fun x => iff_compose (snd D.2 x) _)))
                (setsemi_diff (F 0%nat) ⊥ (sF 0%nat) setsemi_bot)).
      exact (fun w => fst w, fun u => (u, fun b => b)).
    - refine (Trunc_rec (fun D => tr (D.1; (fst D.2, fun x => iff_compose (snd D.2 x) _)))
                (semiring_diff_upto (F (S k)) (sF (S k)) F sF k)).
      split.
      + intros [f nu]. exact (tr (inr f), nu).
      + intros [w nu]. refine (_, nu). strip_truncations.
        destruct w as [w | f]; [destruct (nu w) | exact f].
  Qed.

  (** * 4. Countable subadditivity, and the extension *)

  Theorem premeasure_sigma_subadditive `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0} : SigmaSubadditive C mu0.
  Proof.
    intros F sF sE.
    pose (B := fun n => {D : nat -> X -> HProp & ((forall j, C (D j)) * Disjoint D
                * (forall x, sup D x <-> seq_diff (union_upto F) n x))%type}).
    assert (hB : forall n, IsHSet (B n)) by (intro n; exact _).
    refine (Trunc_rec (fun D : forall n, B n => _)
              (hasochoice B hB (semiring_seq_diff_split F sF))).
    pose (G := diag_flat (fun n => (D n).1)).
    assert (inc : forall n, subset (union_upto F n) (union_upto F (S n)))
      by exact (fun n x w => tr (inl w)).
    assert (pD : forall k j, subset ((D k).1 j) (F k))
      by exact (fun k j x u => subset_seq_diff_union_upto F k x (fst (snd (D k).2 x) (tr (j; u)))).
    assert (sG : forall m, C (G m))
      by exact (fun m => fst (fst (D (fst (diag_pair m))).2) (snd (diag_pair m))).
    assert (dG : Disjoint G).
    { apply disjoint_diag_flat; [exact (fun n => snd (fst (D n).2)) |].
      intros k k' j j' x u v.
      exact (disjoint_seq_diff _ inc k k' x (fst (snd (D k).2 x) (tr (j; u)))
               (fst (snd (D k').2 x) (tr (j'; v)))). }
    assert (e : sup G = sup F).
    { apply path_subset; intros x w.
      - pose proof (fst (sup_diag_flat _ x) w) as z. strip_truncations. destruct z as [k z].
        strip_truncations. exact (tr (k; pD k z.1 x z.2)).
      - strip_truncations. destruct w as [n f].
        pose proof (seq_diff_cover _ n x (subset_union_upto_in F n x f)) as s. strip_truncations.
        exact (snd (sup_diag_flat _ x) (tr (s.1; snd (snd (D s.1).2 x) s.2))). }
    pose proof (premeasure_sigma_additive G sG dG (transport C e^ sE)) as s. rewrite e in s.
    refine (transport (fun w => w ≤ _) (sup_seq_of_is_sup _ _ s) (esum_le _ _ (fun N => _))).
    refine (transitivity (diag_partial_le (fun k j => mu0 ((D k).1 j)) (fun k => mu0 (F k)) _ N)
              (le_esum _ _)).
    intro k. exact (premeasure_disjoint_esum_le (F k) (D k).1 (sF k) (fst (fst (D k).2))
                      (snd (fst (D k).2)) (pD k)).
  Qed.

  (** The Carathéodory extension of every pre-measure on a semiring. *)
  Theorem semiring_extension_premeasure `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0}
    : (IsMeasure (X := X) (H := (caratheodory (hk_outer C mu0))) (hk_outer C mu0)
       * (forall E, C E -> caratheodory (hk_outer C mu0) E * (hk_outer C mu0 E = mu0 E)))%type.
  Proof. exact (semiring_extension C mu0 premeasure_sigma_subadditive). Qed.

  (** A measure on the σ-algebra [C] generates that extends [μ₀]. *)
  Corollary ismeasure_semiring_generated `{lem : ExcludedMiddle} `{ua : Univalence}
      `{IsPreMeasure0 : !IsPreMeasure C mu0}
    : (IsMeasure (X := X) (H := (measurable_generated C)) (hk_outer C mu0)
       * (forall E, C E -> hk_outer C mu0 E = mu0 E))%type.
  Proof.
    exact (ismeasure_hk_semiring_generated C mu0,
           hk_outer_semiring C mu0 premeasure_sigma_subadditive).
  Qed.

End Subadditive.
