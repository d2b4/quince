(** Structural facts about the unnormalised empirical Rademacher
    complexity of Learning/RademacherSet: negating every vector leaves
    it unchanged ([urad_neg]), and so does translating by a fixed vector
    ([urad_shift]); scaling by [c > 0] scales it by [c] ([urad_scale]);
    and the [ℓ¹] hull of radius [B] of a set containing [0] has at most
    [2 B] times its complexity ([urad_l1_hull]).

    For the hull: a combination [Σ_j w_j u_j] with [Σ_j |w_j| ≤ B]
    correlates with [σ] as [Σ_j w_j ⟨σ, u_j⟩], at most
    [B max_j |⟨σ, u_j⟩|]; and [|⟨σ, u⟩| ≤ S(σ) + S(-σ)], the two
    suprema being nonnegative because [0 ∈ V]. Averaging, and
    [E S(-σ) = E S(σ)], gives [2 B URad(V)].

    Original, following Telgarsky, "Deep learning theory lecture
    notes", version 2021-10-27 v0.0-e7150f2d, Lemma 14.1, p. 100,
    read on the rendered page: (2) [URad(cV + {u}) = |c| URad(V)],
    here for [c > 0] and the shift separately; (5)
    [URad(V) = URad(-V)]; and, in place of (3) and (4), the convex hull
    and the union, the bound for the [ℓ¹] hull that the proof of
    Theorem 14.1 (p. 101) draws from them.

    Contents:
    1. Images of a set
    2. Negation, translation and scaling
    3. The [ℓ¹] hull
    4. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Notations CompleteField CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteSum FiniteSumRing ListSum.
From Quince.Probability Require Import Expectation.
From Quince.Learning Require Import SignAverage RademacherSet.

Local Open Scope hierarchy_scope.

Section RademacherSetOps.

  (** * 1. Images of a set *)

  Definition image_set {n : nat} (f : (Fin n -> R) -> Fin n -> R) (V : (Fin n -> R) -> HProp)
    : (Fin n -> R) -> HProp
    := fun v => merely {u : Fin n -> R & (V u * (v = f u))%type}.

  (** Two sets with the same members have the same least upper bound. *)
  Lemma is_lub_same (A B : R -> HProp) (hAB : forall t, A t -> B t)
    (hBA : forall t, B t -> A t) (m : R) (h : is_lub_pred A m)
    : is_lub_pred B m.
  Proof.
    split.
    - intros t ht. exact (fst h t (hBA t ht)).
    - intros b hb. apply (snd h). intros t ht. exact (hb t (hAB t ht)).
  Qed.

  Lemma signed_sum_neg `{ua : Univalence} {n : nat} (s : Fin n -> Bool) (u : Fin n -> R)
    : signed_sum s (fun i => - u i) = signed_sum (sign_flip s) u.
  Proof.
    rewrite signed_sum_flip. unfold signed_sum. rewrite <- sum_fin_neg. apply sum_fin_ext.
    intro i. cring_paths.
  Qed.

  Lemma signed_sum_plus `{ua : Univalence} {n : nat} (s : Fin n -> Bool) (u a : Fin n -> R)
    : signed_sum s (fun i => u i + a i) = signed_sum s u + signed_sum s a.
  Proof.
    unfold signed_sum. rewrite <- sum_fin_plus. apply sum_fin_ext. intro i. cring_paths.
  Qed.

  Lemma signed_sum_scale `{ua : Univalence} {n : nat} (s : Fin n -> Bool) (c : R) (u : Fin n -> R)
    : signed_sum s (fun i => c * u i) = c * signed_sum s u.
  Proof.
    unfold signed_sum. rewrite sum_fin_mult_l. apply sum_fin_ext. intro i. cring_paths.
  Qed.

  Lemma signed_sum_zero `{ua : Univalence}
      {n : nat} (s : Fin n -> Bool) : signed_sum s (fun _ => 0) = 0.
  Proof. unfold signed_sum. refine (_ @ sum_fin_zero n). apply sum_fin_ext. intro i. cring_paths. Qed.

  (** * 2. Negation, translation and scaling *)

  (** Telgarsky's Lemma 14.1 (5): the supremum at [σ] over [-V] is the
      supremum at [-σ] over [V]. *)
  Theorem urad_neg `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (r : R) (hr : IsURad V r)
    : IsURad (image_set (fun u i => - u i) V) r.
  Proof.
    destruct hr as [S [hS e]].
    refine ((fun s => S (sign_flip s)); (fun s => _, e @ (expect_sign_flip S)^)).
    apply (is_lub_same (corr_set V (sign_flip s))); [| | exact (hS _)].
    - intros t ht. strip_truncations. destruct ht as [u [hu p]].
      refine (tr ((fun i => - u i); (tr (u; (hu, idpath)), p @ (signed_sum_neg s u)^))).
    - intros t ht. strip_truncations. destruct ht as [v [hv p]]. strip_truncations.
      destruct hv as [u [hu q]].
      refine (tr (u; (hu, p @ ap (signed_sum s) q @ signed_sum_neg s u))).
  Qed.

  (** Translation adds [⟨σ, a⟩], which averages to [0]. *)
  Theorem urad_shift `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (a : Fin n -> R) (r : R) (hr : IsURad V r)
    : IsURad (image_set (fun u i => u i + a i) V) r.
  Proof.
    destruct hr as [S [hS e]].
    refine ((fun s => S s + signed_sum s a); (fun s => (_, _), _)).
    - intros t ht. strip_truncations. destruct ht as [v [hv p]]. strip_truncations.
      destruct hv as [u [hu q]]. rewrite p, q, signed_sum_plus.
      pose proof (fst (hS s) _ (tr (u; (hu, idpath)))). linarith.
    - intros b hb.
      assert (k : S s ≤ b - signed_sum s a).
      { apply (snd (hS s)). intros t ht. strip_truncations. destruct ht as [u [hu p]].
        pose proof (hb (t + signed_sum s a)
                      (tr ((fun i => u i + a i); (tr (u; (hu, idpath)),
                                                  ap (fun x => x + signed_sum s a) p
                                                  @ (signed_sum_plus s u a)^)))).
        linarith. }
      linarith.
    - rewrite expect_plus, expect_signed_sum, e. cring_paths.
  Qed.

  Theorem urad_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (c : R) (hc : 0 < c) (r : R)
    (hr : IsURad V r)
    : IsURad (image_set (fun u i => c * u i) V) (c * r).
  Proof.
    destruct hr as [S [hS e]].
    assert (cb : forall b, c * (/ c * b) = b).
    { intro b. cfield_paths. repeat split; positivity. }
    refine ((fun s => c * S s); (fun s => (_, _), _)).
    - intros t ht. strip_truncations. destruct ht as [v [hv p]]. strip_truncations.
      destruct hv as [u [hu q]]. rewrite p, q, signed_sum_scale.
      exact (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hc)
               (fst (hS s) _ (tr (u; (hu, idpath))))).
    - intros b hb.
      assert (k : S s ≤ / c * b).
      { apply (snd (hS s)). intros t ht. strip_truncations. destruct ht as [u [hu p]].
        apply (Rmult_le_reg_l c); [exact hc |].
        rewrite cb. refine (hb _ (tr ((fun i => c * u i); (tr (u; (hu, idpath)), _)))).
        rewrite signed_sum_scale, p. reflexivity. }
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (Rlt_le_incl _ _ hc) k) _).
      rewrite cb. exact (Rle_refl _).
    - rewrite (expect_scal (sign_space n) c S), e. reflexivity.
  Qed.

  (** * 3. The [ℓ¹] hull *)

  (** The combinations [Σ_j w_j u_j] of finitely many [u_j ∈ V] with
      [Σ_j |w_j| ≤ B]. *)
  Definition l1_hull `{lem : ExcludedMiddle} `{ua : Univalence}
      {n : nat} (B : R) (V : (Fin n -> R) -> HProp) : (Fin n -> R) -> HProp
    := fun v => merely {m : nat & {w : Fin m -> R & {us : Fin m -> Fin n -> R &
         prod (prod (sum_fin m (fun j => Rabs (w j)) ≤ B) (forall j, V (us j)))
           (v = fun i => sum_fin m (fun j => w j * us j i))}}}.

  Lemma signed_sum_comb `{ua : Univalence} {n : nat} (s : Fin n -> Bool) (m : nat) (w : Fin m -> R)
    (us : Fin m -> Fin n -> R)
    : signed_sum s (fun i => sum_fin m (fun j => w j * us j i))
      = sum_fin m (fun j => w j * signed_sum s (us j)).
  Proof.
    unfold signed_sum.
    transitivity (sum_fin n (fun i => sum_fin m (fun j => w j * (rsign (s i) * us j i)))).
    { apply sum_fin_ext. intro i. rewrite sum_fin_mult_l. apply sum_fin_ext. intro j.
      cring_paths. }
    rewrite sum_fin_swap. apply sum_fin_ext. intro j. rewrite sum_fin_mult_l. reflexivity.
  Qed.

  Theorem urad_l1_hull `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (B : R) (hB : 0 ≤ B) (V : (Fin n -> R) -> HProp)
    (h0 : V (fun _ => 0)) (r r' : R) (hr : IsURad V r) (hr' : IsURad (l1_hull B V) r')
    : r' ≤ 2 * B * r.
  Proof.
    pose proof hr as [S [hS e]].
    assert (Snn : forall s, 0 ≤ S s).
    { intro s. refine (fst (hS s) 0 (tr ((fun _ => 0); (h0, (signed_sum_zero s)^)))). }
    assert (habs : forall s u, V u -> Rabs (signed_sum s u) ≤ S s + S (sign_flip s)).
    { intros s u hu. pose proof (fst (hS s) _ (tr (u; (hu, idpath)))) as a1.
      pose proof (fst (hS (sign_flip s)) _ (tr (u; (hu, idpath)))) as a2.
      rewrite signed_sum_flip in a2. pose proof (Snn s). pose proof (Snn (sign_flip s)).
      apply Rabs_le; linarith. }
    refine (Rle_trans _ _ _ (urad_le_of _ r' hr' (fun s => B * (S s + S (sign_flip s))) _) _).
    - intros s v hv. strip_truncations. destruct hv as [m [w [us [[hw hus] p]]]].
      rewrite p, signed_sum_comb.
      pose proof (Snn s). pose proof (Snn (sign_flip s)).
      refine (Rle_trans _ (sum_fin m (fun j => Rabs (w j) * (S s + S (sign_flip s)))) _
                (sum_fin_le _ _ _ (fun j => _)) _).
      + refine (Rle_trans _ _ _ (Rle_abs _) _). rewrite Rabs_mult.
        exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) (habs s _ (hus j))).
      + rewrite <- sum_fin_mult_r.
        assert (k : 0 ≤ S s + S (sign_flip s)) by linarith.
        exact (Rmult_le_compat_r _ _ _ k hw).
    - rewrite expect_scal, expect_plus, (expect_sign_flip S), <- e.
      assert (q : B * (r + r) = 2 * B * r) by cring_paths. rewrite q. exact (Rle_refl _).
  Qed.

End RademacherSetOps.

(** * 4. Examples *)

Example image_set_member `{Funext} {n : nat} (f : (Fin n -> R) -> Fin n -> R)
  (V : (Fin n -> R) -> HProp) (u : Fin n -> R) (hu : V u)
  : image_set f V (f u)
  := tr (u; (hu, idpath)).

(** The empty combination puts [0] in every hull of radius [B ≥ 0]. *)
Example l1_hull_zero `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} {n : nat} (B : R) (hB : 0 ≤ B) (V : (Fin n -> R) -> HProp)
  : l1_hull B V (fun _ => 0).
Proof.
  refine (tr (0%nat; (Empty_rec; (Empty_rec; ((_, Empty_ind _), idpath))))).
  exact hB.
Qed.
