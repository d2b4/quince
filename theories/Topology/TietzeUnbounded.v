(** Tietze's extension theorem, unbounded case (Badzioch's Theorem 11.8).
    In a normal space [X] with a closed subset [A], a continuous
    [f : A -> R] extends to a continuous [F : X -> R] ([tietze]).

    [squash t = t / (1 + |t|)] maps [R] into [(-1, 1)], and
    [unsquash s = s / (1 - |s|)] undoes it ([unsquash_squash]). The
    bounded theorem extends [squash o f] to [g1 : X -> [-1, 1]]; the set
    [B] where [|g1| = 1] is closed and misses [A], so Urysohn's lemma
    gives [k], [0] on [B] and [1] on [A], and [k g1] extends
    [squash o f] with values in [(-1, 1)] ([tietze_open_interval]).
    Then [unsquash o (k g1)] extends [f]. Badzioch composes with an
    arbitrary homeomorphism of [R] with [(-1, 1)]; here it is [squash].
    The hypotheses are TietzeStep's and Tietze's: [PropResizing],
    [Univalence], [ExcludedMiddle], and dependent choice on
    [nat * dyadic_stage X] (Urysohn's lemma) and on [nat * (X -> R)].

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07): Theorem
    11.8 and its proof (p. 73).

    Contents:
    1. A homeomorphism of [R] with [(-1, 1)]
    2. Extending into [(-1, 1)]
    3. Tietze's theorem, unbounded case

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Notations DependentChoice CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Compact Metric RealMetric Normal UrysohnStages Urysohn
  RealSpace RealSpaceMult Subspace Tietze.

Local Open Scope hierarchy_scope.

(** * 1. A homeomorphism of [R] with [(-1, 1)] *)

Definition squash `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : R := t / (1 + Rabs t).

Definition unsquash `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) : R := s / (1 - Rabs s).

Example squash_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : squash 0 = 0 / (1 + Rabs 0) := idpath.

Example unsquash_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    : unsquash 0 = 0 / (1 - Rabs 0) := idpath.

Lemma squash_denom_pos `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : 0 < 1 + Rabs t.
Proof. pose proof (Rabs_pos t). linarith. Qed.

(** [1 - |squash t| = 1 / (1 + |t|)]. *)
Lemma squash_compl `{lem : ExcludedMiddle} `{ua : Univalence}
    (t : R) : 1 - Rabs (squash t) = / (1 + Rabs t).
Proof.
  pose proof (squash_denom_pos t) as d.
  unfold squash. rewrite Rabs_mult, (Rabs_pos_eq (/ _) (Rlt_le_incl _ _ (Rinv_pos _ d))).
  cfield_paths. exact (Rlt_neq _ d).
Qed.

Lemma squash_lt_one `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : Rabs (squash t) < 1.
Proof.
  pose proof (squash_compl t) as e. pose proof (Rinv_pos _ (squash_denom_pos t)). linarith.
Qed.

Lemma unsquash_squash `{lem : ExcludedMiddle} `{ua : Univalence} (t : R) : unsquash (squash t) = t.
Proof.
  pose proof (squash_denom_pos t) as d.
  unfold unsquash. rewrite squash_compl. unfold squash.
  cfield_paths. exact (Rlt_neq _ d).
Qed.

Section Squash.


  #[local] Existing Instance open_R.
  #[local] Instance istopology_R `{lem : ExcludedMiddle} `{ua : Univalence}
      : IsTopology R := istopology_metric Rdist.

  Lemma continuous_squash `{lem : ExcludedMiddle} `{ua : Univalence} : IsContinuous squash.
  Proof.
    exact (continuous_space_div idmap (fun t => 1 + Rabs t) continuous_idmap
             (continuous_space_plus _ _ (continuous_space_const 1)
                (continuous_space_abs idmap continuous_idmap))
             (fun t => Rlt_neq _ (squash_denom_pos t))).
  Qed.

End Squash.

Section TietzeUnbounded.

  #[local] Instance open_A
      {X : Type} {H0 : Open X} (A : X -> HProp) : Open {x : X & A x} := open_sub A.
  #[local] Instance istopology_A `{ua : Univalence}
      {X : Type} {H0 : Open X} `{H1 : !IsTopology X} (A : X -> HProp)
      : IsTopology {x : X & A x} := istopology_sub A.
  #[local] Existing Instance open_R.

  (** * 2. Extending into [(-1, 1)] *)

  (** The second paragraph of Badzioch's proof of 11.8. *)
  Lemma tietze_open_interval `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {X : Type} {H0 : Open X} `{H1 : !IsTopology X} `{IsNormal0 : !IsNormal X}
      `{H2 : !HasDependentChoice (nat * dyadic_stage X)}
      `{H3 : !HasDependentChoice (nat * (X -> R))} (A : X -> HProp) (cA : closed A)
      (g : {x : X & A x} -> R) (cg : IsContinuous g)
    (hg : forall p, Rabs (g p) < 1)
    : merely {G : X -> R & IsContinuous G * (forall x, Rabs (G x) < 1)
                           * (forall p, G p.1 = g p)}%type.
  Proof.
    assert (hg' : forall p, Rabs (g p) ≤ 1) by (intros p; exact (Rlt_le_incl _ _ (hg p))).
    pose proof (tietze_bounded A cA g cg hg') as h. strip_truncations.
    destruct h as [g1 [[c1 b1] e1]].
    pose (B := (fun x => Build_HProp (1 ≤ Rabs (g1 x))) : X -> HProp).
    assert (cB : closed B).
    { refine (open_ext _ _ (fun x l => _) (fun x n => _)
                (open_level_lt _ (continuous_space_abs g1 c1) 1)); cbn in *.
      - intros le. exact (Rlt_not_le _ _ l le).
      - destruct (Rle_lt_dec 1 (Rabs (g1 x))) as [le | lt]; [elim (n le) | exact lt]. }
    assert (disj : forall x, B x -> A x -> Empty).
    { intros x b a. cbn in b. pose proof (e1 (x; a)) as e. cbn in e. rewrite e in b.
      pose proof (hg (x; a)). linarith. }
    pose proof (urysohn B A cB cA disj) as u. strip_truncations.
    destruct u as [k [[[ck bk] k0] k1]].
    assert (bd : forall x, Rabs (k x * g1 x) < 1).
    { intros x. rewrite Rabs_mult, (Rabs_pos_eq (k x) (fst (bk x))).
      destruct (Rle_lt_dec 1 (Rabs (g1 x))) as [l | l].
      - rewrite (k0 x l). assert (z : 0 * Rabs (g1 x) = 0) by cring_paths. rewrite z. linarith.
      - pose proof (Rmult_le_compat_r _ _ _ (Rabs_pos (g1 x)) (snd (bk x))) as m.
        assert (e1x : 1 * Rabs (g1 x) = Rabs (g1 x)) by cring_paths. rewrite e1x in m. linarith. }
    assert (eq : forall p, k p.1 * g1 p.1 = g p).
    { intros p. rewrite (k1 p.1 p.2), (e1 p). cring_paths. }
    exact (tr ((fun x => k x * g1 x); ((continuous_space_mult k g1 ck c1, bd), eq))).
  Qed.

  (** * 3. Tietze's theorem, unbounded case *)

  (** Badzioch's Theorem 11.8. *)
  Theorem tietze `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : !PropResizing} {X : Type} {H0 : Open X} `{H1 : !IsTopology X} `{IsNormal0 : !IsNormal X}
      `{H2 : !HasDependentChoice (nat * dyadic_stage X)}
      `{H3 : !HasDependentChoice (nat * (X -> R))} (A : X -> HProp) (cA : closed A)
      (f : {x : X & A x} -> R) (cf : IsContinuous f)
    : merely {F : X -> R & IsContinuous F * (forall p, F p.1 = f p)}%type.
  Proof.
    pose proof (continuous_squash) as cs.
    pose proof (tietze_open_interval A cA (fun p => squash (f p)) (continuous_compose f squash)
                  (fun p => squash_lt_one (f p))) as h.
    strip_truncations. destruct h as [G [[cG bG] eG]].
    assert (cF : IsContinuous (fun x => unsquash (G x))).
    { refine (continuous_space_div G (fun x => 1 - Rabs (G x)) cG
                (continuous_space_minus _ _ (continuous_space_const 1)
                   (continuous_space_abs G cG)) (fun x => _)).
      apply Rlt_neq. pose proof (bG x). linarith. }
    refine (tr ((fun x => unsquash (G x)); (cF, fun p => _))).
    cbn. rewrite (eG p). exact (unsquash_squash (f p)).
  Qed.

End TietzeUnbounded.
