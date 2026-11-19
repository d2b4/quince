(** The contraction lemma for the unnormalised empirical Rademacher
    complexity: if each [φᵢ] is [ρ]-Lipschitz, then
    [URad(φ ∘ V) ≤ ρ URad(V)] ([urad_contract]). It follows from a
    comparison of two maps [F], [F'] on a set [V]: if every coordinate
    of [F] moves no more than the same coordinate of [F'],
    [|F u i - F w i| ≤ |F' u i - F' w i|], then
    [URad(F V) ≤ URad(F' V)] ([urad_compare]). One coordinate is
    replaced at a time ([urad_coord_step]): each sign vector is paired
    with the one that differs from it at that coordinate
    ([equiv_flip_at]), and for the pair the sum of the two suprema is
    a supremum over pairs [u, w], where the coordinate enters as a
    difference.

    Original, following Telgarsky, "Deep learning theory lecture
    notes", version 2021-10-27 v0.0-e7150f2d, Lemma 13.3, p. 95:
    [URad(ℓ ∘ V) ≤ L · URad(V)] for univariate [L]-Lipschitz [ℓᵢ],
    read on the rendered page; its proof removes the first coordinate
    by the same pairing. Bartlett and Mendelson, "Rademacher and
    Gaussian complexities", JMLR 3 (2002), Theorem 12 (4), p. 469
    (rendered), state the form with absolute values, [φ(0) = 0] and
    the factor [2L]. Here [V] is bounded and inhabited, so that the
    complexity of each intermediate set exists.

    Contents:
    1. Flipping one sign
    2. Replacing one coordinate
    3. Replacing every coordinate
    4. The contraction lemma
    5. Examples

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import List FinSets Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteSumRing FiniteSumTypes ListSum FinMember.
From Quince.Probability Require Import FiniteSpace Expectation.
From Quince.Learning Require Import SignAverage RademacherSet RademacherSetOps.

Local Open Scope hierarchy_scope.

Section RademacherContract.

  (** * 1. Flipping one sign *)

  (** The sign vector [s] with its sign at [k] flipped. *)
  Definition equiv_flip_at `{H : Funext} {n : nat} (k : Fin n) : (Fin n -> Bool) <~> (Fin n -> Bool)
    := equiv_functor_forall_id
         (fun i => match dec_paths i k with inl _ => equiv_negb | inr _ => equiv_idmap end).

  Lemma flip_at_at
      `{H : Funext} {n : nat} (k : Fin n) (s : Fin n -> Bool) : equiv_flip_at k s k = negb (s k).
  Proof.
    change ((match dec_paths k k with inl _ => equiv_negb | inr _ => equiv_idmap end
             : Bool <~> Bool) (s k) = negb (s k)).
    destruct (dec_paths k k) as [_ | ne]; [reflexivity | elim (ne idpath)].
  Qed.

  Lemma flip_at_ne `{H : Funext} {n : nat} (k i : Fin n) (s : Fin n -> Bool) (h : i <> k)
    : equiv_flip_at k s i = s i.
  Proof.
    change ((match dec_paths i k with inl _ => equiv_negb | inr _ => equiv_idmap end
             : Bool <~> Bool) (s i) = s i).
    destruct (dec_paths i k) as [e | _]; [elim (h e) | reflexivity].
  Qed.

  Lemma expect_flip_at `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (k : Fin n) (g : (Fin n -> Bool) -> R)
    : expect (sign_space n) (fun s => g (equiv_flip_at k s)) = expect (sign_space n) g.
  Proof.
    unfold expect. exact (fsum_equiv (equiv_flip_at k) (fun s => g s * fp_mass (sign_space n) s)).
  Qed.

  (** The signed sum without its term at [k]. *)
  Definition signed_rest {n : nat} (k : Fin n) (s : Fin n -> Bool) (u : Fin n -> R) : R
    := sum_fin_rest n (fun i => rsign (s i) * u i) k.

  Lemma signed_sum_pick `{ua : Univalence}
      {n : nat} (k : Fin n) (s : Fin n -> Bool) (u : Fin n -> R)
    : signed_sum s u = rsign (s k) * u k + signed_rest k s u.
  Proof. exact (sum_fin_pick n _ k). Qed.

  Lemma signed_rest_flip `{H : Funext} {n : nat} (k : Fin n) (s : Fin n -> Bool) (u : Fin n -> R)
    : signed_rest k (equiv_flip_at k s) u = signed_rest k s u.
  Proof.
    apply sum_fin_rest_ext. intros i h. rewrite (flip_at_ne k i s h). reflexivity.
  Qed.

  Lemma signed_rest_ext {n : nat} (k : Fin n) (s : Fin n -> Bool) (u v : Fin n -> R)
    (h : forall i, i <> k -> u i = v i)
    : signed_rest k s u = signed_rest k s v.
  Proof.
    apply sum_fin_rest_ext. intros i hi. rewrite (h i hi). reflexivity.
  Qed.

  Lemma signed_sum_flip_at `{ua : Univalence}
      `{H : Funext} {n : nat} (k : Fin n) (s : Fin n -> Bool) (u : Fin n -> R)
    : signed_sum (equiv_flip_at k s) u = - rsign (s k) * u k + signed_rest k s u.
  Proof.
    rewrite (signed_sum_pick k), flip_at_at, rsign_negb, signed_rest_flip. reflexivity.
  Qed.

  (** * 2. Replacing one coordinate *)

  (** [F] and [F'] agree off [k], and at [k] [F] moves no more than [F']. *)
  Theorem urad_coord_step `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (F F' : (Fin n -> R) -> Fin n -> R)
    (k : Fin n) (hk : forall u i, i <> k -> F u i = F' u i)
    (hL : forall u w, V u -> V w -> Rabs (F u k - F w k) ≤ Rabs (F' u k - F' w k))
    (r r' : R) (hr : IsURad (image_set F V) r) (hr' : IsURad (image_set F' V) r')
    : r ≤ r'.
  Proof.
    destruct hr as [S [hS e]], hr' as [S' [hS' e']].
    set (fl := equiv_flip_at k).
    assert (up : forall s u, V u -> signed_sum s (F' u) ≤ S' s).
    { intros s u hu. exact (fst (hS' s) _ (tr (F' u; (tr (u; (hu, idpath)), idpath)))). }
    assert (key : forall s u w, V u -> V w
                  -> signed_sum s (F u) + signed_sum (fl s) (F w) ≤ S' s + S' (fl s)).
    { intros s u w hu hw.
      rewrite (signed_sum_pick k s (F u)), (signed_sum_flip_at k s (F w)).
      rewrite (signed_rest_ext k s (F u) (F' u) (hk u)),
        (signed_rest_ext k s (F w) (F' w) (hk w)).
      pose proof (up s u hu) as b1. pose proof (up (fl s) w hw) as b2.
      pose proof (up (fl s) u hu) as b3. pose proof (up s w hw) as b4.
      rewrite (signed_sum_pick k s (F' u)) in b1. rewrite (signed_sum_flip_at k s (F' w)) in b2.
      rewrite (signed_sum_flip_at k s (F' u)) in b3. rewrite (signed_sum_pick k s (F' w)) in b4.
      pose proof (hL u w hu hw) as hl.
      pose proof (rsign_mult_le_abs (s k) (F u k - F w k)) as c.
      assert (d : Rabs (F' u k - F' w k)
                  ≤ S' s + S' (fl s) - signed_rest k s (F' u) - signed_rest k s (F' w)).
      { apply Rabs_le; destruct (s k); cbn in *; linarith. }
      assert (ex : rsign (s k) * F u k + - rsign (s k) * F w k
                   = rsign (s k) * (F u k - F w k)) by cring_paths.
      linarith. }
    assert (pt : forall s, S s + S (fl s) ≤ S' s + S' (fl s)).
    { intro s. assert (h1 : S s ≤ S' s + S' (fl s) - S (fl s)).
      { apply (snd (hS s)). intros t ht. strip_truncations. destruct ht as [v [hv p]].
        strip_truncations. destruct hv as [u [hu q]]. rewrite p, q.
        assert (h2 : S (fl s) ≤ S' s + S' (fl s) - signed_sum s (F u)).
        { apply (snd (hS (fl s))). intros t' ht'. strip_truncations. destruct ht' as [v' [hv' p']].
          strip_truncations. destruct hv' as [w [hw q']]. rewrite p', q'.
          pose proof (key s u w hu hw). linarith. }
        linarith. }
      linarith. }
    pose proof (expect_le (sign_space n) _ _ pt) as hE.
    rewrite !expect_plus in hE.
    rewrite (expect_flip_at k S), (expect_flip_at k S') in hE.
    rewrite e, e'. linarith.
  Qed.

  (** * 3. Replacing every coordinate *)

  (** [F'] on the coordinates in [l], [F] on the others. *)
  Definition coord_hybrid {n : nat} (F F' : (Fin n -> R) -> Fin n -> R) (l : list (Fin n))
    : (Fin n -> R) -> Fin n -> R
    := fun u i => if fin_memb i l then F' u i else F u i.

  Theorem urad_compare `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (F F' : (Fin n -> R) -> Fin n -> R)
    (M : R) (hF : forall u, V u -> forall i, Rabs (F u i) ≤ M)
    (hF' : forall u, V u -> forall i, Rabs (F' u i) ≤ M)
    (h0 : merely {u : Fin n -> R & V u})
    (hL : forall i u w, V u -> V w -> Rabs (F u i - F w i) ≤ Rabs (F' u i - F' w i))
    (r r' : R) (hr : IsURad (image_set F V) r) (hr' : IsURad (image_set F' V) r')
    : r ≤ r'.
  Proof.
    assert (ex : forall l, {q : R & IsURad (image_set (coord_hybrid F F' l) V) q}).
    { intro l. apply (urad_exists _ M).
      - intros v hv i. strip_truncations. destruct hv as [u [hu p]]. rewrite p.
        unfold coord_hybrid. destruct (fin_memb i l); [exact (hF' u hu i) | exact (hF u hu i)].
      - strip_truncations. destruct h0 as [u hu].
        exact (tr (coord_hybrid F F' l u; tr (u; (hu, idpath)))). }
    assert (ind : forall l q, IsURad (image_set (coord_hybrid F F' l) V) q -> r ≤ q).
    { intro l. induction l as [| k l IH]; intros q hq.
      - exact (Rle_of_eq _ _ (urad_unique _ r q hr hq)).
      - destruct (ex l) as [q0 hq0].
        refine (Rle_trans _ _ _ (IH q0 hq0) _).
        refine (urad_coord_step V _ _ k _ _ q0 q hq0 hq).
        + intros u i h. unfold coord_hybrid. cbn.
          destruct (dec_paths i k) as [e | _]; [elim (h e) | reflexivity].
        + intros u w hu hw. unfold coord_hybrid. cbn.
          destruct (dec_paths k k) as [_ | ne]; [| elim (ne idpath)].
          destruct (fin_memb k l); [exact (Rle_refl _) | exact (hL k u w hu hw)]. }
    destruct (ex (fin_all n)) as [q hq].
    refine (Rle_trans _ _ _ (ind _ q hq) (Rle_of_eq _ _ _)).
    apply (urad_unique (image_set F' V)); [| exact hr'].
    assert (p : coord_hybrid F F' (fin_all n) = F').
    { apply path_forall. intro u. apply path_forall. intro i.
      unfold coord_hybrid. rewrite fin_memb_all. reflexivity. }
    rewrite <- p. exact hq.
  Qed.

  (** * 4. The contraction lemma *)

  (** Telgarsky's Lemma 13.3: [URad(φ ∘ V) ≤ ρ URad(V)]. *)
  Theorem urad_contract `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} {n : nat} (V : (Fin n -> R) -> HProp) (M : R)
    (hV : forall u, V u -> forall i, Rabs (u i) ≤ M) (h0 : merely {u : Fin n -> R & V u})
    (phi : Fin n -> R -> R) (rho : R) (hrho : 0 ≤ rho)
    (hphi : forall i y z, Rabs (phi i y - phi i z) ≤ rho * Rabs (y - z))
    (r r' : R) (hr : IsURad V r) (hr' : IsURad (image_set (fun u i => phi i (u i)) V) r')
    : r' ≤ rho * r.
  Proof.
    set (K := sum_fin n (fun j => Rabs (phi j 0))).
    assert (hK : forall i, Rabs (phi i 0) ≤ K).
    { intro i. unfold K. rewrite (sum_fin_pick n _ i).
      assert (0 ≤ sum_fin_rest n (fun j => Rabs (phi j 0)) i).
      { apply sum_fin_nonneg. intro j.
        destruct (dec_paths j i); [exact (Rle_refl _) | exact (Rabs_pos _)]. }
      linarith. }
    assert (hK0 : 0 ≤ K).
    { apply sum_fin_nonneg. intro j. exact (Rabs_pos _). }
    assert (habs : forall y, Rabs (rho * y) = rho * Rabs y).
    { intro y. rewrite Rabs_mult, (Rabs_pos_eq rho hrho). reflexivity. }
    destruct (urad_exists (image_set (fun u i => rho * u i) V) (rho * M)) as [q hq].
    - intros v hv i. strip_truncations. destruct hv as [u [hu p]]. rewrite p. cbn.
      rewrite habs. exact (Rmult_le_compat_l _ _ _ hrho (hV u hu i)).
    - strip_truncations. destruct h0 as [u hu]. exact (tr (_; tr (u; (hu, idpath)))).
    - refine (Rle_trans _ _ _ (urad_compare V _ (fun u i => rho * u i) (K + rho * M)
                                 _ _ h0 _ r' q hr' hq) _).
      + intros u hu i. cbn.
        pose proof (hphi i (u i) 0) as h1. pose proof (Rabs_triang_inv (phi i (u i)) (phi i 0)).
        pose proof (Rmult_le_compat_l _ _ _ hrho (hV u hu i)).
        assert (e : u i - 0 = u i) by cring_paths. rewrite e in h1. pose proof (hK i). linarith.
      + intros u hu i. cbn. rewrite habs.
        pose proof (Rmult_le_compat_l _ _ _ hrho (hV u hu i)). linarith.
      + intros i u w hu hw. cbn.
        assert (e : rho * u i - rho * w i = rho * (u i - w i)) by cring_paths.
        rewrite e, habs. exact (hphi i (u i) (w i)).
      + destruct hr as [S [hS e]]. rewrite e, <- expect_scal.
        apply (urad_le_of _ q hq). intros s v hv. strip_truncations.
        destruct hv as [u [hu p]]. rewrite p, signed_sum_scale.
        exact (Rmult_le_compat_l _ _ _ hrho (fst (hS s) _ (tr (u; (hu, idpath))))).
  Qed.

End RademacherContract.

(** * 5. Examples *)

Example equiv_flip_at_last `{Funext}
  : equiv_flip_at (n := 2) (inr tt) (fun _ => true) (inr tt) = false := idpath.

Example equiv_flip_at_other `{Funext}
  : equiv_flip_at (n := 2) (inr tt) (fun _ => true) (inl (inr tt)) = true := idpath.

Example signed_rest_one `{Funext} (u : Fin 1 -> R)
  : signed_rest (n := 1) (inr tt) (fun _ => true) u = 0 + 0 := idpath.

(** On no coordinates the coord_hybrid is the first map. *)
Example coord_hybrid_nil `{Funext} {n : nat} (F F' : (Fin n -> R) -> Fin n -> R) (u : Fin n -> R)
  (i : Fin n) : coord_hybrid F F' nil u i = F u i := idpath.
