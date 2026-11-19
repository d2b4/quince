(** The unnormalised empirical Rademacher complexity of a set of vectors:
    for [V ⊆ Rⁿ], [URad(V) = E_σ sup_{u ∈ V} Σ_i σ_i u_i], the average
    over the [2ⁿ] sign vectors of the supremum of the correlations. As
    the supremum need not exist, it is a relation, [IsURad V r]: a
    least upper bound [S σ] for each sign vector, and [r = E_σ S σ].
    A bounded inhabited set has one ([urad_exists]), and only one
    ([urad_unique]); it grows with the set ([urad_mono]) and is
    nonnegative ([urad_nonneg]). Flipping every sign preserves the
    uniform average ([expect_sign_flip]), so each signed sum averages
    to [0] ([expect_signed_sum]).

    Original, following Telgarsky, "Deep learning theory lecture
    notes", version 2021-10-27 v0.0-e7150f2d, Definition 13.1, p. 90:
    [URad(V) = E_ε sup_{u ∈ V} ⟨ε, u⟩], a relation here since the
    supremum need not exist; the sanity check [V ⊆ V'] of p. 90; and
    Lemma 14.1 (1), p. 100, [URad(V) ≥ 0], read on the rendered
    pages. The signs are those of
    Learning/SignAverage, as for [RademacherMassart.rad_fin], which is
    the case of a finite [V] (with [0] added) divided by [n].

    Contents:
    1. Flipping every sign
    2. The complexity of a set
    3. Existence, uniqueness, monotonicity
    4. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Notations CompleteField CRingTactic.
From Quince.Reals Require Import Axioms Derived Abs AbsTriangle
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteSumRing FiniteSumTypes ListSum.
From Quince.Probability Require Import FiniteSpace Expectation.
From Quince.Learning Require Import SignAverage.

Local Open Scope hierarchy_scope.

Section RademacherSet.

  (** * 1. Flipping every sign *)

  Definition sign_flip {n : nat} (s : Fin n -> Bool) : Fin n -> Bool := fun i => negb (s i).

  Lemma rsign_negb `{ua : Univalence} (b : Bool) : rsign (negb b) = - rsign b.
  Proof. destruct b; cbn; cring_paths. Qed.

  Lemma signed_sum_flip `{ua : Univalence} {n : nat} (s : Fin n -> Bool) (u : Fin n -> R)
    : signed_sum (sign_flip s) u = - signed_sum s u.
  Proof.
    unfold signed_sum. rewrite <- sum_fin_neg. apply sum_fin_ext. intro i.
    unfold sign_flip. rewrite rsign_negb. cring_paths.
  Qed.

  Definition equiv_sign_flip `{H : Funext} {n : nat} : (Fin n -> Bool) <~> (Fin n -> Bool)
    := equiv_functor_forall_id (fun _ => equiv_negb).

  Lemma expect_sign_flip `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (g : (Fin n -> Bool) -> R)
    : expect (sign_space n) (fun s => g (sign_flip s)) = expect (sign_space n) g.
  Proof.
    unfold expect. exact (fsum_equiv equiv_sign_flip (fun s => g s * fp_mass (sign_space n) s)).
  Qed.

  Lemma expect_signed_sum `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (u : Fin n -> R)
    : expect (sign_space n) (fun s => signed_sum s u) = 0.
  Proof.
    pose proof (expect_sign_flip (fun s => signed_sum s u)) as e. cbn beta in e.
    assert (e2 : expect (sign_space n) (fun s => signed_sum (sign_flip s) u)
                 = - expect (sign_space n) (fun s => signed_sum s u)).
    { refine (_ @ expect_scal (sign_space n) (- 1) (fun s => signed_sum s u) @ _);
        [| cring_paths].
      apply ap. apply path_forall. intro s. cbn beta. rewrite signed_sum_flip. cring_paths. }
    rewrite e2 in e.
    set (x := expect (sign_space n) (fun s : fp_outcome (sign_space n) => signed_sum s u)) in *.
    change (- x = x) in e. apply Rle_antisym; linarith.
  Qed.

  Lemma rsign_mult_le_abs `{lem : ExcludedMiddle} `{ua : Univalence}
      (b : Bool) (x : R) : rsign b * x ≤ Rabs x.
  Proof.
    destruct b; cbn.
    - rewrite Rmult_1_l. exact (Rle_abs x).
    - pose proof (Rabs_opp_le x). assert (e : - (1 : R) * x = - x) by cring_paths.
      rewrite e. linarith.
  Qed.

  (** * 2. The complexity of a set *)

  (** The correlations [Σ_i σ_i u_i] of the vectors [u ∈ V] with [σ]. *)
  Definition corr_set {n : nat} (V : (Fin n -> R) -> HProp) (s : Fin n -> Bool) : R -> HProp
    := fun t => merely {u : Fin n -> R & (V u * (t = signed_sum s u))%type}.

  Definition IsURad `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (r : R) : Type
    := {S : (Fin n -> Bool) -> R & (forall s, is_lub_pred (corr_set V s) (S s))
          * (r = expect (sign_space n) S)}%type.

  (** A bound on each correlation bounds the complexity. *)
  Lemma urad_le_of `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (r : R) (hr : IsURad V r)
    (G : (Fin n -> Bool) -> R) (hG : forall s u, V u -> signed_sum s u ≤ G s)
    : r ≤ expect (sign_space n) G.
  Proof.
    destruct hr as [S [hS e]]. rewrite e. apply expect_le. intro s.
    apply (snd (hS s)). intros t ht. strip_truncations. destruct ht as [u [hu p]].
    rewrite p. exact (hG s u hu).
  Qed.

  (** A vector of [V] for each sign vector bounds it from below. *)
  Lemma urad_ge_of `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (r : R) (hr : IsURad V r)
    (pick : (Fin n -> Bool) -> Fin n -> R) (hp : forall s, V (pick s))
    : expect (sign_space n) (fun s => signed_sum s (pick s)) ≤ r.
  Proof.
    destruct hr as [S [hS e]]. rewrite e. apply expect_le. intro s.
    exact (fst (hS s) _ (tr (pick s; (hp s, idpath)))).
  Qed.

  (** * 3. Existence, uniqueness, monotonicity *)

  Theorem urad_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (M : R)
    (hV : forall u, V u -> forall i, Rabs (u i) ≤ M) (h0 : merely {u : Fin n -> R & V u})
    : {r : R & IsURad V r}.
  Proof.
    assert (lub : forall s, {m : R & is_lub_pred (corr_set V s) m}).
    { intro s. apply completeness.
      - refine (tr (sum_fin n (fun _ => M); _)). intros t ht. strip_truncations.
        destruct ht as [u [hu p]]. rewrite p. apply sum_fin_le. intro i.
        exact (Rle_trans _ _ _ (rsign_mult_le_abs _ _) (hV u hu i)).
      - exact (Trunc_functor (-1) (fun w => (signed_sum s w.1; tr (w.1; (w.2, idpath)))) h0). }
    exact (expect (sign_space n) (fun s => (lub s).1);
           ((fun s => (lub s).1); (fun s => (lub s).2, idpath))).
  Qed.

  Theorem urad_mono `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V V' : (Fin n -> R) -> HProp) (h : forall u, V u -> V' u) (r r' : R)
    (hr : IsURad V r) (hr' : IsURad V' r')
    : r ≤ r'.
  Proof.
    pose proof hr' as [S' [hS' e']]. rewrite e'.
    apply (urad_le_of V r hr). intros s u hu. exact (fst (hS' s) _ (tr (u; (h u hu, idpath)))).
  Qed.

  Corollary urad_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (r r' : R) (hr : IsURad V r)
    (hr' : IsURad V r')
    : r = r'.
  Proof.
    apply Rle_antisym.
    - exact (urad_mono V V (fun _ x => x) r r' hr hr').
    - exact (urad_mono V V (fun _ x => x) r' r hr' hr).
  Qed.

  (** Telgarsky's Lemma 14.1 (1). *)
  Theorem urad_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat}
      (V : (Fin n -> R) -> HProp) (h0 : merely {u : Fin n -> R & V u}) (r : R)
    (hr : IsURad V r)
    : 0 ≤ r.
  Proof.
    strip_truncations. destruct h0 as [u0 hu0].
    rewrite <- (expect_signed_sum u0). exact (urad_ge_of V r hr (fun _ => u0) (fun _ => hu0)).
  Qed.

End RademacherSet.

(** * 4. Examples *)

Example sign_flip_one : sign_flip (n := 1) (fun _ => true) (inr tt) = false := idpath.

Example equiv_sign_flip_one `{Funext}
  : equiv_sign_flip (n := 1) (fun _ => false) (inr tt) = true := idpath.

(** A vector of [V] gives each sign vector its correlation. *)
Example corr_set_member `{Funext} {n : nat} (V : (Fin n -> R) -> HProp) (u : Fin n -> R)
  (hu : V u) (s : Fin n -> Bool)
  : corr_set V s (signed_sum s u)
  := tr (u; (hu, idpath)).

(** One vector has complexity [0]. *)
Example urad_singleton `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (u : Fin n -> R)
  : IsURad (fun v => merely (v = u)) 0.
Proof.
  refine ((fun s => signed_sum s u); (fun s => (_, _), (expect_signed_sum u)^)).
  - intros t ht. strip_truncations. destruct ht as [v [hv p]]. strip_truncations.
    rewrite p, hv. exact (Rle_refl _).
  - intros b hb. exact (hb _ (tr (u; (tr idpath, idpath)))).
Qed.
