(** The Rademacher complexity of deep networks whose nodes have
    [ℓ¹]-bounded weights: on a sample [X₁, ..., Xₙ ∈ Rᵈ] whose columns
    have norm at most [r], the functions computed by the nodes of layer
    [k] have [URad ≤ r (2ρB)ᵏ √(2 ln (d + 1))] ([urad_layer_class]).
    A node of layer [0] is a coordinate [x ↦ x_j]; a node of layer
    [k + 1] is [x ↦ σ (Σ_j w_j g_j x)] for nodes [g_j] of layer [k] and
    [Σ_j |w_j| ≤ B]. The classes are peeled one layer at a time: with
    [0] added, the restriction of layer [k + 1] lies in [σ] applied to
    the [ℓ¹] hull of radius [B] of layer [k] ([restrict_succ_sub]),
    so the contraction lemma and the hull bound give the factor [2ρB];
    at layer [0], Massart's lemma bounds the [d] columns.

    Original, following Telgarsky, "Deep learning theory lecture
    notes", version 2021-10-27 v0.0-e7150f2d, Theorem 14.1, pp. 99–100,
    read on the rendered page, and its proof, p. 101: activations
    [ρ]-Lipschitz with [σ(0) = 0], weights with [‖Wᵢᵀ‖_{1,∞} ≤ B], that
    is, each node's weights of [ℓ¹] norm at most [B], and
    [URad(F|_S) ≤ ‖X‖_{2,∞} (2ρB)^L √(2 ln d)]. Here [r] bounds each
    column's norm, so [‖X‖_{2,∞} ≤ r], and the class of a layer is the
    set of its nodes, as in the notes' proof, with one activation for
    all layers where the notes have [σ_i], under [ExcludedMiddle] (for
    Massart's lemma). The base case has
    [ln (d + 1)] for the notes' [ln d]: the bound is for each class
    with [0] added, as [RademacherMassart.massart] is, and the notes'
    peeling step needs [0] in the class, which the coordinates of
    layer [0] do not supply.

    Contents:
    1. The nodes of each layer
    2. Bounded classes
    3. Layer zero
    4. Peeling one layer
    5. The bound
    6. Examples

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Inequalities Abs AbsTriangle Pow
  Archimedean.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Ln Sqrt FiniteMax AbsoluteSeries.
From Quince.Combinatorics Require Import FiniteTypes FiniteSumRing ListSum.
From Quince.Probability Require Import Expectation.
From Quince.Learning Require Import SignAverage RademacherSet RademacherSetOps
  RademacherContract RademacherMassart.

Local Open Scope hierarchy_scope.

(** * 1. The nodes of each layer *)

(** The functions computed by the nodes of layer [k]. *)
Fixpoint layer_class `{lem : ExcludedMiddle} `{ua : Univalence}
    {d : nat} (sigma : R -> R) (B : R) (k : nat)
  : ((Fin d -> R) -> R) -> HProp
  := match k with
     | O => fun g => merely {j : Fin d & g = fun x => x j}
     | S k' => fun g => merely {m : nat & {w : Fin m -> R &
         {gs : Fin m -> (Fin d -> R) -> R &
           prod (prod (sum_fin m (fun j => Rabs (w j)) ≤ B)
                      (forall j, layer_class sigma B k' (gs j)))
             (g = fun x => sigma (sum_fin m (fun j => w j * gs j x)))}}}
     end.

Section NetworkRademacher.

  Context `{Funext} {d n : nat} (X : Fin n -> Fin d -> R).

  (** The values of the functions of [C] on the sample. *)
  Definition restrict_sample (C : ((Fin d -> R) -> R) -> HProp) : (Fin n -> R) -> HProp
    := fun u => merely {g : (Fin d -> R) -> R & (C g * (u = fun i => g (X i)))%type}.

  (** A set with the zero vector added. *)
  Definition add_zero (V : (Fin n -> R) -> HProp) : (Fin n -> R) -> HProp
    := fun u => merely (V u + (u = fun _ => 0))%type.

  (** * 2. Bounded classes *)

  Lemma l1_hull_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (B M : R) (hB : 0 ≤ B) (hM : 0 ≤ M) (V : (Fin n -> R) -> HProp)
    (hV : forall u, V u -> forall i, Rabs (u i) ≤ M)
    : forall v, l1_hull B V v -> forall i, Rabs (v i) ≤ B * M.
  Proof.
    intros v hv i. strip_truncations. destruct hv as [m [w [us [[hw hus] p]]]]. rewrite p.
    refine (Rle_trans _ _ _ (Rabs_sum_fin_le _ _) _).
    refine (Rle_trans _ (sum_fin m (fun j => M * Rabs (w j))) _ (sum_fin_le _ _ _ _) _).
    - intro j. rewrite Rabs_mult.
      assert (e : M * Rabs (w j) = Rabs (w j) * M) by cring_paths. rewrite e.
      exact (Rmult_le_compat_l _ _ _ (Rabs_pos _) (hV _ (hus j) i)).
    - rewrite <- sum_fin_mult_l.
      assert (e : B * M = M * B) by cring_paths. rewrite e.
      exact (Rmult_le_compat_l _ _ _ hM hw).
  Qed.

  (** * 3. Layer zero *)

  (** The complexity of the coordinates with [0] added: the average of
      the largest correlation of a column, taken with [0]. *)
  Lemma urad_layer_zero `{lem : ExcludedMiddle} `{ua : Univalence} (sigma : R -> R) (B : R)
    : IsURad (add_zero (restrict_sample (layer_class sigma B 0)))
        (expect (sign_space n) (fun s => fmax (fun j => signed_sum s (fun i => X i j)))).
  Proof.
    refine ((fun s => fmax (fun j => signed_sum s (fun i => X i j))); (fun s => (_, _), idpath)).
    - intros t ht. strip_truncations. destruct ht as [u [hu p]]. rewrite p.
      strip_truncations. destruct hu as [hu | hu].
      + strip_truncations. destruct hu as [g [hg q]]. strip_truncations. destruct hg as [j hj].
        rewrite q, hj. exact (fmax_ge (fun j => signed_sum s (fun i => X i j)) j).
      + rewrite hu, signed_sum_zero. exact (fmax_nonneg _).
    - intros b hb. apply fmax_le.
      + refine (hb 0 (tr ((fun _ => 0); (tr (inr idpath), (signed_sum_zero s)^)))).
      + intro j. refine (hb _ (tr ((fun i => X i j); (tr (inl (tr ((fun x => x j);
          (tr (j; idpath), idpath)))), idpath)))).
  Qed.

  (** * 4. Peeling one layer *)

  Lemma restrict_succ_sub `{lem : ExcludedMiddle} `{ua : Univalence}
      (sigma : R -> R) (hs0 : sigma 0 = 0) (B : R) (hB : 0 ≤ B) (k : nat)
    (u : Fin n -> R) (hu : add_zero (restrict_sample (layer_class sigma B (S k))) u)
    : image_set (fun v i => sigma (v i)) (l1_hull B (add_zero (restrict_sample (layer_class sigma B k))))
        u.
  Proof.
    strip_truncations. destruct hu as [hu | hu].
    - strip_truncations. destruct hu as [g [hg q]]. strip_truncations.
      destruct hg as [m [w [gs [[hw hgs] p]]]].
      refine (tr ((fun i => sum_fin m (fun j => w j * gs j (X i))); (_, _))).
      + exact (tr (m; (w; ((fun j i => gs j (X i)); ((hw, fun j => tr (inl (tr (gs j;
          (hgs j, idpath))))), idpath))))).
      + rewrite q, p. reflexivity.
    - refine (tr ((fun _ => 0); (l1_hull_zero B hB _, _))).
      rewrite hu. apply path_forall. intro i. exact hs0^.
  Qed.

  (** * 5. The bound *)

  Context (sigma : R -> R) (rho B r : R) (hrho : 0 ≤ rho) (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hs0 : sigma 0 = 0)
    (hX : forall j, sum_fin n (fun i => X i j * X i j) ≤ r * r).

  Let V `{lem : ExcludedMiddle} `{ua : Univalence} (k : nat) := add_zero (restrict_sample (layer_class sigma B k)).

  Lemma sigma_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (hs : forall y z, Rabs (sigma y - sigma z) ≤ rho * Rabs (y - z))
      (y : R) : Rabs (sigma y) ≤ rho * Rabs y.
  Proof.
    pose proof (hs y 0) as h. rewrite hs0 in h.
    assert (e : y - 0 = y) by cring_paths. rewrite e in h.
    assert (e' : sigma y - 0 = sigma y) by cring_paths. rewrite e' in h. exact h.
  Qed.

  Lemma layer_bounded `{lem : ExcludedMiddle} `{ua : Univalence}
      (hs : forall y z, Rabs (sigma y - sigma z) ≤ rho * Rabs (y - z)) (k : nat)
    : {M : R & ((0 ≤ M) * (forall u, V k u -> forall i, Rabs (u i) ≤ M))%type}.
  Proof.
    induction k as [| k [M [hM hb]]].
    - refine (r; (hr0, _)). intros u hu i. strip_truncations. destruct hu as [hu | hu].
      + strip_truncations. destruct hu as [g [hg q]]. strip_truncations. destruct hg as [j hj].
        rewrite q, hj. rewrite <- (sqrt_square r hr0). apply abs_le_sqrt.
        refine (Rle_trans _ _ _ (sum_fin_term_le n (fun i => X i j * X i j) _ i) (hX j)).
        intro i'. exact (Rle_0_sqr _).
      + rewrite hu, Rabs_R0. exact hr0.
    - refine (rho * (B * M); (Rmult_le_pos _ _ hrho (Rmult_le_pos _ _ hB hM), _)).
      intros u hu i. pose proof (restrict_succ_sub sigma hs0 B hB k u hu) as hi.
      strip_truncations. destruct hi as [v [hv p]]. rewrite p. cbn.
      exact (Rle_trans _ _ _ (sigma_abs_le hs (v i))
               (Rmult_le_compat_l _ _ _ hrho (l1_hull_bounded B M hB hM _ hb v hv i))).
  Qed.

  Lemma layer_urad_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (hs : forall y z, Rabs (sigma y - sigma z) ≤ rho * Rabs (y - z))
      (k : nat) : {q : R & IsURad (V k) q}.
  Proof.
    destruct (layer_bounded hs k) as [M [_ hb]].
    exact (urad_exists (V k) M hb (tr ((fun _ => 0); tr (inr idpath)))).
  Qed.

  (** Telgarsky's Theorem 14.1, for each class with [0] added. *)
  Theorem urad_layer_class_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (hs : forall y z, Rabs (sigma y - sigma z) ≤ rho * Rabs (y - z))
      (hd : (0 < d)%nat) (k : nat) (q : R)
    (hq : IsURad (V k) q)
    : q ≤ r * pow (2 * rho * B) k * sqrt (2 * ln (INR d + 1)).
  Proof.
    revert q hq. induction k as [| k IH]; intros q hq.
    - rewrite (urad_unique _ q _ hq (urad_layer_zero sigma B)), pow_0.
      assert (e : r * 1 = r) by cring_paths. rewrite e.
      apply bound_of_lam; [| exact hr0 |].
      + rewrite <- ln_1. apply ln_increasing; [exact Rlt_0_1 |].
        pose proof (INR_lt 0 _ hd) as h. cbn in h. linarith.
      + intros lam hl. exact (massart_lam n (fun j i => X i j) r lam hl hX).
    - destruct (layer_bounded hs k) as [M [hM hb]].
      set (W := l1_hull B (V k)).
      assert (hW : forall v, W v -> forall i, Rabs (v i) ≤ B * M)
        by exact (l1_hull_bounded B M hB hM _ hb).
      destruct (urad_exists W (B * M) hW (tr ((fun _ => 0); l1_hull_zero B hB _))) as [q2 hq2].
      destruct (layer_urad_exists hs k) as [q3 hq3].
      destruct (urad_exists (image_set (fun v i => sigma (v i)) W) (rho * (B * M)))
        as [q1 hq1].
      + intros u hu i. strip_truncations. destruct hu as [v [hv p]]. rewrite p. cbn.
        exact (Rle_trans _ _ _ (sigma_abs_le hs (v i)) (Rmult_le_compat_l _ _ _ hrho (hW v hv i))).
      + exact (tr (_; tr ((fun _ => 0); (l1_hull_zero B hB _, idpath)))).
      + pose proof (urad_mono _ _ (restrict_succ_sub sigma hs0 B hB k) q q1 hq hq1) as a1.
        pose proof (urad_contract W (B * M) hW (tr ((fun _ => 0); l1_hull_zero B hB _))
                      (fun _ => sigma) rho hrho (fun _ => hs) q2 q1 hq2 hq1) as a2.
        pose proof (urad_l1_hull B hB (V k) (tr (inr idpath)) q3 q2 hq3 hq2) as a3.
        pose proof (IH q3 hq3) as a4.
        rewrite pow_S.
        set (P := r * pow (2 * rho * B) k * sqrt (2 * ln (INR d + 1))) in *.
        assert (e : r * (2 * rho * B * pow (2 * rho * B) k) * sqrt (2 * ln (INR d + 1))
                    = rho * (2 * B * P)) by (unfold P; cring_paths).
        rewrite e.
        refine (Rle_trans _ _ _ a1 (Rle_trans _ _ _ a2 (Rmult_le_compat_l _ _ _ hrho _))).
        refine (Rle_trans _ _ _ a3 (Rmult_le_compat_l _ _ _ _ a4)). linarith.
  Qed.

  (** Telgarsky's Theorem 14.1: [URad ≤ r (2ρB)ᵏ √(2 ln (d + 1))]. *)
  Theorem urad_layer_class `{lem : ExcludedMiddle} `{ua : Univalence}
      (hs : forall y z, Rabs (sigma y - sigma z) ≤ rho * Rabs (y - z))
      (hd : (0 < d)%nat) (k : nat) (q : R)
    (hq : IsURad (restrict_sample (layer_class sigma B k)) q)
    : q ≤ r * pow (2 * rho * B) k * sqrt (2 * ln (INR d + 1)).
  Proof.
    destruct (layer_urad_exists hs k) as [q' hq'].
    refine (Rle_trans _ _ _ (urad_mono _ (V k) _ q q' hq hq') (urad_layer_class_zero hs hd k q' hq')).
    intros u hu. exact (tr (inl hu)).
  Qed.

End NetworkRademacher.

(** * 6. Examples *)

(** The first coordinate is a node of layer [0]. *)
Example layer_class_coord `{lem : ExcludedMiddle} `{ua : Univalence} (sigma : R -> R) (B : R)
  : layer_class (d := 2) sigma B 0 (fun x => x (inr tt))
  := tr (inr tt; idpath).

(** The node with no inputs, [σ 0], is in every layer above [0]. *)
Example layer_class_empty `{lem : ExcludedMiddle} `{ua : Univalence}
    (sigma : R -> R) (B : R) (hB : 0 ≤ B) (k : nat)
  : layer_class (d := 2) sigma B (S k) (fun _ => sigma 0)
  := tr (0%nat; ((fun _ => 0); ((fun _ _ => 0); ((hB, fun j : Fin 0 => Empty_rec j), idpath)))).

Example restrict_coord `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (X : Fin 3 -> Fin 2 -> R) (sigma : R -> R) (B : R)
  : restrict_sample X (layer_class sigma B 0) (fun i => X i (inr tt))
  := tr ((fun x => x (inr tt)); (tr (inr tt; idpath), idpath)).

Example add_zero_zero `{Funext} (V : (Fin 3 -> R) -> HProp) : add_zero V (fun _ => 0)
  := tr (inr idpath).
