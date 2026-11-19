(** The two-point bound averaged over the models of
    Probability/PairHistory. Averaged over the [2^|Z|] models, the
    probability that an estimator of all the draws hits every pair is
    at most [Π_z (1 - exp (-4 t_z h)/4)], [h] the two-point rate of
    [p₀ ≤ p₁], when the targets of the two laws are more than [2ε]
    apart: summing over the models first, the hits of the pairs factor,
    at most one of the two laws hits each pair, and the sum over one
    pair's histories of the larger of its two masses is at most
    [2 - exp (-4 t_z h)/2] by the two-point bound. The estimator may read
    every pair's draws; the bound needs no independence of its
    estimates. So an estimator hitting every pair with probability at
    least [1 - δ] under every model has
    [1 - δ ≤ exp (-Σ_z exp (-4 t_z h)/4)].

    Original; nothing copied. This is the step from lemma 16 to lemma 17
    of Azar, Munos and Kappen (2013), "Minimax PAC bounds on the sample
    complexity of reinforcement learning with a generative model",
    authors' manuscript hal-00831875v1, pp. 23-24, for draws counted in
    advance. The paper takes two models, all pairs at [p₀] or all at
    [p₁], and multiplies the pairs' failure probabilities under one of
    them, for estimators that read each pair's own draws only; here the
    models choose per pair and are averaged, as in Assouad's lemma.

    Contents:
    1. The larger of two masses
    2. The averaged bound
    3. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Exp.
From Quince.Combinatorics Require Import FiniteTypes FiniteClosure FiniteSum FiniteSumTypes
  FiniteSumRing FiniteProduct.
From Quince.Probability Require Import FiniteSpace BernoulliHistory TwoPointBound PairHistory.
Local Open Scope hierarchy_scope.

(** The side conditions of [cfield_paths] here, where [4] reads as [2 * 2]. *)
Local Ltac nonzero := repeat split; apply Rlt_neq; linarith.

Section PairAverage.

  Context `{Funext} {Z : Type} `{Finite Z} (t : Z -> nat)
    (p0 p1 : R) (hp00 : 0 ≤ p0) (hp01 : p0 ≤ 1) (hp10 : 0 ≤ p1) (hp11 : p1 ≤ 1).

  (** * 1. The larger of two masses *)

  (** The larger of the two masses of one pair's history. *)
  Definition mass_max `{lem : ExcludedMiddle} `{ua : Univalence} (s : nat) (v : hist s) : R
    := if Rle_lt_dec (hist_mass p1 s v) (hist_mass p0 s v) then hist_mass p0 s v
       else hist_mass p1 s v.

  Lemma mass_max_ge `{lem : ExcludedMiddle} `{ua : Univalence} (s : nat) (v : hist s)
    : (hist_mass p0 s v ≤ mass_max s v) * (hist_mass p1 s v ≤ mass_max s v).
  Proof.
    unfold mass_max. destruct (Rle_lt_dec (hist_mass p1 s v) (hist_mass p0 s v)) as [l | l].
    - split; linarith.
    - split; linarith.
  Qed.

  Section MassMax.

    Context (hp : 0 < p0) (hpq : p0 ≤ p1) (hq : p1 < 1).

    (** Summed over the histories, the larger mass is at most
        [2 - exp (-4sh)/2]: it is one mass on the event where the other
        is larger, and the two-point bound bounds what is left out. *)
    Theorem mass_max_sum `{lem : ExcludedMiddle} `{ua : Univalence}
        (hh : two_point_rate p0 p1 ≤ / 2) (s : nat)
      : fsum (mass_max s) ≤ 2 - exp (- (4 * INR s * two_point_rate p0 p1)) / 2.
    Proof.
      set (P := hist_space p0 hp00 hp01 s). set (Q := hist_space p1 hp10 hp11 s).
      set (A := fun v : hist s =>
                  if Rle_lt_dec (hist_mass p1 s v) (hist_mass p0 s v) then false else true).
      assert (e : fsum (mass_max s) = prob Q (A : event Q) + prob P (ev_not P A)).
      { refine (_ @ fsum_plus _ _). apply fsum_ext; intro v.
        unfold mass_max, A, ev_not. cbn.
        destruct (Rle_lt_dec (hist_mass p1 s v) (hist_mass p0 s v)); cbn; cring_paths. }
      pose proof (two_point_exp p0 p1 hp00 hp01 hp10 hp11 s hp hpq hq hh (ev_not P A)) as b.
      rewrite prob_not, prob_not in b.
      rewrite prob_not in e. pose proof (prob_not Q A) as nq.
      change (prob Q (ev_not Q A)) with (prob Q (ev_not P A)) in nq.
      change (prob (hist_space p1 hp10 hp11 s) (ev_not P A)) with (prob Q (ev_not P A)) in b.
      rewrite nq in b. rewrite e. linarith.
    Qed.

  End MassMax.


  (** * 2. The averaged bound *)

  Section Averaged.

    Context (hp : 0 < p0) (hpq : p0 ≤ p1) (hq : p1 < 1) (f : pair_hist t -> Z -> R) (c : Bool -> R)
      (ε : R) (gap : c false + 2 * ε < c true).

    (** Pair [z]'s mass under law [b], kept where [f] hits [c b] there. *)
    Local Definition hit_mass `{lem : ExcludedMiddle} `{ua : Univalence}
        (w : pair_hist t) (z : Z) (b : Bool) : R
      := hist_mass (if b then p1 else p0) (t z) (w z)
         * (if Rle_lt_dec (Rabs (c b - f w z)) ε then 1 else 0).

    Local Lemma hit_mass_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
        (hh : two_point_rate p0 p1 ≤ / 2) (w : pair_hist t) (z : Z) (b : Bool) : 0 ≤ hit_mass w z b.
    Proof.
      unfold hit_mass. apply Rmult_le_pos.
      - destruct b; [exact (hist_mass_nonneg _ hp10 hp11 _ _) | exact (hist_mass_nonneg _ hp00 hp01 _ _)].
      - destruct (Rle_lt_dec (Rabs (c b - f w z)) ε); cbn; linarith.
    Qed.

    (** At most one of the two laws is hit, so the kept masses sum to at
        most the larger mass. *)
    Local Lemma hit_mass_le `{lem : ExcludedMiddle} `{ua : Univalence}
        (hh : two_point_rate p0 p1 ≤ / 2) (w : pair_hist t) (z : Z)
      : fsum (hit_mass w z) ≤ mass_max (t z) (w z).
    Proof.
      rewrite fsum_bool. unfold hit_mass.
      pose proof (mass_max_ge (t z) (w z)) as [m0 m1].
      pose proof (hist_mass_nonneg _ hp00 hp01 (t z) (w z)).
      pose proof (hist_mass_nonneg _ hp10 hp11 (t z) (w z)).
      destruct (Rle_lt_dec (Rabs (c true - f w z)) ε) as [l1 | l1];
        destruct (Rle_lt_dec (Rabs (c false - f w z)) ε) as [l0 | l0]; cbn.
      - pose proof (Rle_abs (c true - f w z)). pose proof (Rle_abs (- (c false - f w z))).
        rewrite Rabs_Ropp in *. assert (Empty) by linarith. contradiction.
      - linarith.
      - linarith.
      - linarith.
    Qed.

    Local Lemma prob_all_hit `{lem : ExcludedMiddle} `{ua : Univalence} (m : Z -> Bool)
      : prob (pair_space t p0 p1 hp00 hp01 hp10 hp11 m) (all_hit t f (fun z => c (m z)) ε)
        = fsum (fun w => fprod (fun z => hit_mass w z (m z))).
    Proof.
      unfold prob. apply fsum_ext; intro w.
      refine (_ @ ap (fun u => pair_mass t (model_law p0 p1 m) w * u)
                    (all_hit_indicator t f (fun z => c (m z)) ε w) @ _).
      - change (fp_mass (pair_space t p0 p1 hp00 hp01 hp10 hp11 m) w) with (pair_mass t (model_law p0 p1 m) w).
        destruct (all_hit t f (fun z => c (m z)) ε w); cring_paths.
      - unfold pair_mass. refine ((fprod_mult _ _)^ @ _). reflexivity.
    Qed.

    (** Averaged over the models, every pair is hit with probability at
        most [Π_z (1 - exp (-4 t_z h)/4)]. *)
    Theorem pair_average_hit `{lem : ExcludedMiddle} `{ua : Univalence}
        (hh : two_point_rate p0 p1 ≤ / 2)
      : fsum (fun m : Z -> Bool => fprod (fun _ : Z => / 2)
                                   * prob (pair_space t p0 p1 hp00 hp01 hp10 hp11 m) (all_hit t f (fun z => c (m z)) ε))
        ≤ fprod (fun z => 1 - exp (- (4 * INR (t z) * two_point_rate p0 p1)) / 4).
    Proof.
      set (e := fun z => exp (- (4 * INR (t z) * two_point_rate p0 p1))).
      assert (h2 : 0 ≤ fprod (fun _ : Z => / 2 : R)).
      { apply fprod_nonneg_R. intros _. apply Rlt_le_incl, Rinv_pos. linarith. }
      refine (Rle_trans _ (fprod (fun _ : Z => / 2) * fprod (fun z => 2 - e z / 2)) _ _ _).
      - rewrite (fsum_ext _ _ (fun m => ap (mult _) (prob_all_hit m))).
        rewrite <- fsum_mult_l. apply Rmult_le_compat_l; [exact h2 |].
        rewrite fsum_swap.
        refine (Rle_trans _ _ _
                  (Rle_of_eq _ _ (fsum_ext _ _ (fun w => fsum_fprod (fun _ => Bool) (hit_mass w)))) _).
        refine (Rle_trans _ (fsum (fun w : pair_hist t => fprod (fun z => mass_max (t z) (w z)))) _ _ _).
        + apply fsum_le; intro w. apply fprod_le_R.
          * intro z. exact (fsum_nonneg (H5 := R_ordered_ring) _ (hit_mass_nonneg hh w z)).
          * exact (hit_mass_le hh w).
        + refine (Rle_trans _ _ _ (Rle_of_eq _ _ (@fsum_fprod R _ _ _ _ _ _ _ Z _ (fun z => hist (t z))
                                                  _ (finite_pair_hist t) (fun z => mass_max (t z)))) _).
          apply fprod_le_R.
          * intro z. apply (fsum_nonneg (H5 := R_ordered_ring)). intro v. pose proof (mass_max_ge (t z) v) as [m0 _].
            pose proof (hist_mass_nonneg _ hp00 hp01 (t z) v). linarith.
          * intro z. exact (mass_max_sum hp hpq hq hh (t z)).
      - rewrite <- fprod_mult. apply Rle_of_eq. apply fprod_ext; intro z.
        unfold e. cfield_paths. nonzero.
    Qed.

    (** So if every model has every pair hit with probability at least
        [1 - δ], then [1 - δ ≤ exp (-Σ_z exp (-4 t_z h)/4)]. *)
    Corollary pair_hit_bound `{lem : ExcludedMiddle} `{ua : Univalence}
        (hh : two_point_rate p0 p1 ≤ / 2) (δ : R)
      (hδ : forall m : Z -> Bool, 1 - δ ≤ prob (pair_space t p0 p1 hp00 hp01 hp10 hp11 m) (all_hit t f (fun z => c (m z)) ε))
      : 1 - δ ≤ exp (- fsum (fun z => exp (- (4 * INR (t z) * two_point_rate p0 p1)) / 4)).
    Proof.
      refine (Rle_trans _ _ _ _ (fprod_one_minus_le _ _)).
      - refine (Rle_trans _ _ _ _ (pair_average_hit hh)).
        assert (w : fsum (fun m : Z -> Bool => fprod (fun _ : Z => / 2 : R)) = 1).
        { refine (fsum_fprod (fun _ => Bool) (fun _ _ => / 2) @ _).
          refine (_ @ fprod_one (A := R) (X := Z)). apply fprod_ext; intro z.
          rewrite fsum_bool. cfield_paths. nonzero. }
        refine (Rle_trans _ (fsum (fun m : Z -> Bool => fprod (fun _ : Z => / 2) * (1 - δ))) _ _ _).
        + rewrite <- fsum_mult_r, w. apply Rle_of_eq. cring_paths.
        + apply fsum_le; intro m. apply Rmult_le_compat_l; [| exact (hδ m)].
          apply fprod_nonneg_R. intros _. apply Rlt_le_incl, Rinv_pos. linarith.
      - intro z. pose proof (exp_pos (- (4 * INR (t z) * two_point_rate p0 p1))).
        pose proof (two_point_exp p0 p1 hp00 hp01 hp10 hp11 (t z) hp hpq hq hh (fun _ => false)) as b.
        rewrite prob_not, !prob_empty in b. linarith.
    Qed.

  End Averaged.

End PairAverage.

(** * 3. Examples *)

Example mass_max_no_draws `{lem : ExcludedMiddle} `{ua : Univalence} (p0 p1 : R)
  : mass_max p0 p1 0 tt = (if Rle_lt_dec 1 1 then 1 else 1) := idpath.
