(** The contraction lemma inside a convex nondecreasing function. For
    [G : R -> R] convex and nondecreasing, [IsGRad G V r] says
    [r = E_σ sup_{u ∈ V} G (Σ_i σ_i u_i)]; for [G] the identity it is
    [RademacherSet.IsURad]. If each [φᵢ] is [ρ]-Lipschitz with
    [φᵢ(0) = 0], then
    [E sup G(Σ σᵢ φᵢ(uᵢ)) ≤ E sup G(Σ σᵢ ρ uᵢ)] ([gurad_contract]).

    It follows, as [RademacherContract.urad_compare] does, from a
    comparison of two maps [F], [F'] on a set [V], one coordinate at a
    time ([gurad_coord_step], [gurad_compare]); here each coordinate of
    [F] must also be no larger in absolute value than the same
    coordinate of [F']. For one coordinate, a sign vector and the one
    that differs from it there are paired, and the pair is handled by
    a two-point inequality ([two_point_pairs]): for [|p| ≤ |x|], [|q| ≤ |y|]
    and [|p - q| ≤ |x - y|], [G (a + p) + G (b - q)] is at most one of
    [G (a + x) + G (b - y)], [G (a - x) + G (b + y)],
    [G (a + x) + G (a - x)] and [G (b + y) + G (b - y)]. Each case is
    the two-point form of weak majorisation ([two_point_maj]).

    Original, following Golowich, Rakhlin and Shamir, "Size-independent
    sample complexity of neural networks", arXiv 1712.06541v5, Lemma 1,
    p. 6, and its proof, pp. 6-7, read on the rendered pages, whose
    last step is this comparison with [G = g] and
    [φ = σ], citing Ledoux and Talagrand, eq. (4.20), which was not
    read. The two-point inequality
    and its case analysis are this file's own. Here [V] is bounded, so
    that each intermediate supremum exists.

    Contents:
    1. Two-point inequalities
    2. The complexity inside [G]
    3. Replacing one coordinate
    4. Replacing every coordinate
    5. The contraction lemma

    Layer: Learning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Notations
  Subsets CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle
  Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import ConvexFunction.
From Quince.Combinatorics Require Import FiniteSumRing ListSum FinMember.
From Quince.Probability Require Import Expectation.
From Quince.Learning Require Import SignAverage RademacherSet RademacherSetOps
  RademacherContract.

Local Open Scope hierarchy_scope.

(** * 1. Two-point inequalities *)

Section TwoPoint.

  Context (G : R -> R) (hc : IsConvexOn ⊤ G)
    (hm : forall y z, y ≤ z -> G y ≤ G z).

  (** The chord: [G t ≤ θ G u + (1 - θ) G l] for [t = θ u + (1 - θ) l]. *)
  Lemma convex_chord_le `{lem : ExcludedMiddle} `{ua : Univalence}
      (l u t : R) (hlu : l < u) (hl : l ≤ t) (hu : t ≤ u)
    : G t ≤ (t - l) / (u - l) * G u + (1 - (t - l) / (u - l)) * G l.
  Proof.
    assert (hd : 0 < u - l) by linarith.
    assert (hne : u - l <> 0) by exact (Rlt_neq _ hd).
    set (th := (t - l) / (u - l)).
    assert (h0 : 0 ≤ th)
      by exact (Rmult_le_pos _ _ (ltac:(linarith) : 0 ≤ t - l) (Rlt_le_incl _ _ (Rinv_pos _ hd))).
    assert (h1 : th ≤ 1).
    { assert (e : 1 = (u - l) / (u - l)) by (cfield_paths; exact hne).
      rewrite e. apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ hd)) | linarith]. }
    assert (et : t = th * u + (1 - th) * l) by (unfold th; cfield_paths; exact hne).
    exact (Rle_rewrite_l (ap G et^) (hc u l th tt tt h0 h1)).
  Qed.

  (** Two-point weak majorisation: if [P, Q ≤ u], [l ≤ u] and
      [P + Q ≤ u + l], then [G P + G Q ≤ G u + G l]. *)
  Lemma two_point_maj `{lem : ExcludedMiddle} `{ua : Univalence}
      (P Q u l : R) (hlu : l ≤ u) (hP : P ≤ u) (hQ : Q ≤ u)
    (hs : P + Q ≤ u + l)
    : G P + G Q ≤ G u + G l.
  Proof.
    destruct (Rle_lt_dec Q l) as [hQl | hQl].
    { pose proof (hm _ _ hQl). pose proof (hm _ _ hP). linarith. }
    destruct (Rle_lt_dec P l) as [hPl | hPl].
    { pose proof (hm _ _ hPl). pose proof (hm _ _ hQ). linarith. }
    assert (hlu' : l < u) by linarith.
    pose proof (convex_chord_le l u P hlu' (Rlt_le_incl _ _ hPl) hP) as cP.
    pose proof (convex_chord_le l u Q hlu' (Rlt_le_incl _ _ hQl) hQ) as cQ.
    set (a := (P - l) / (u - l)) in cP. set (b := (Q - l) / (u - l)) in cQ.
    assert (hd : 0 < u - l) by linarith.
    assert (hab : a + b ≤ 1).
    { assert (e : a + b = (P + Q - 2 * l) / (u - l))
        by (unfold a, b; cfield_paths; repeat split; positivity).
      assert (e1 : 1 = (u - l) / (u - l)) by (cfield_paths; repeat split; positivity).
      rewrite e. refine (Rle_rewrite_r e1^ _).
      apply Rmult_le_compat_r; [exact (Rlt_le_incl _ _ (Rinv_pos _ hd)) | linarith]. }
    assert (hg : 0 ≤ (1 - (a + b)) * (G u - G l)).
    { apply Rmult_le_pos; [linarith |]. pose proof (hm _ _ hlu). linarith. }
    assert (e : G u + G l - (a * G u + (1 - a) * G l + (b * G u + (1 - b) * G l))
                = (1 - (a + b)) * (G u - G l)) by cring_paths.
    linarith.
  Qed.

  (** The same, without knowing which of [u], [l] is larger. *)
  Lemma two_point_maj_any `{lem : ExcludedMiddle} `{ua : Univalence}
      (P Q u l : R) (hs : P + Q ≤ u + l)
    (hP : (P ≤ u) + (P ≤ l)) (hQ : (Q ≤ u) + (Q ≤ l))
    : G P + G Q ≤ G u + G l.
  Proof.
    destruct (Rle_lt_dec l u) as [h | h].
    - apply two_point_maj; [exact h | destruct hP; linarith | destruct hQ; linarith | exact hs].
    - refine (Rle_rewrite_r (y := G l + G u) _ _); [cring_paths |].
      apply two_point_maj; [linarith | destruct hP; linarith | destruct hQ; linarith | linarith].
  Qed.

  Local Ltac tp_pair u l cP cQ :=
    refine (Rle_trans _ _ _ (two_point_maj_any _ _ u l _ _ _) _);
    [ linarith | cP; linarith | cQ; linarith | linarith ].

  (** The two-point inequality for the pairing of two sign vectors. *)
  Theorem two_point_pairs `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b x y p q U L : R) (hp : Rabs p ≤ Rabs x) (hq : Rabs q ≤ Rabs y)
    (hpq : Rabs (p - q) ≤ Rabs (x - y))
    (h1 : G (a + x) ≤ U) (h2 : G (b + y) ≤ U) (h3 : G (a - x) ≤ L) (h4 : G (b - y) ≤ L)
    : G (a + p) + G (b - q) ≤ U + L.
  Proof.
    destruct (Rabs_le_bounds _ _ hp) as [p1 p2].
    destruct (Rabs_le_bounds _ _ hq) as [q1 q2].
    destruct (Rabs_le_bounds _ _ hpq) as [d1 d2].
    destruct (Rle_lt_dec 0 x) as [sx | sx];
      [pose proof (Rabs_right x sx) as ex | pose proof (Rabs_left1 x (Rlt_le_incl _ _ sx)) as ex];
      (destruct (Rle_lt_dec 0 y) as [sy | sy];
       [pose proof (Rabs_right y sy) as ey | pose proof (Rabs_left1 y (Rlt_le_incl _ _ sy)) as ey]);
      (destruct (Rle_lt_dec y x) as [sxy | sxy];
       [pose proof (Rabs_right (x - y) (ltac:(linarith) : 0 ≤ x - y)) as exy
       | pose proof (Rabs_left1 (x - y) (ltac:(linarith) : x - y ≤ 0)) as exy]).
    (* When [x] and [y] have opposite signs, a cross pair. When they
       have the same sign, a cross pair, or, if the larger of [a + p]
       and [b - q] exceeds it, the pair at [a] or at [b]. *)
    - destruct (Rle_lt_dec (b - q) (a + x));
        [tp_pair (a + x) (b - y) left left | tp_pair (b + y) (b - y) left left].
    - destruct (Rle_lt_dec (a + p) (b + y));
        [tp_pair (a - x) (b + y) right right | tp_pair (a + x) (a - x) left left].
    - tp_pair (a + x) (b - y) left right.
    - linarith.
    - linarith.
    - tp_pair (a - x) (b + y) left right.
    - destruct (Rle_lt_dec (a + p) (b - y));
        [tp_pair (a + x) (b - y) right right | tp_pair (a + x) (a - x) right right].
    - destruct (Rle_lt_dec (b - q) (a - x));
        [tp_pair (a - x) (b + y) left left | tp_pair (b + y) (b - y) right right].
  Qed.

  Local Ltac fix_arg h := refine (Rle_rewrite_l (ap G _) h); cring_paths.

  (** The same, for the sign [c = ±1] of the coordinate. *)
  Corollary two_point_sign `{lem : ExcludedMiddle} `{ua : Univalence}
      (e : Bool) (a b x y p q U L : R) (hp : Rabs p ≤ Rabs x)
    (hq : Rabs q ≤ Rabs y) (hpq : Rabs (p - q) ≤ Rabs (x - y))
    (h1 : G (rsign e * x + a) ≤ U) (h2 : G (rsign e * y + b) ≤ U)
    (h3 : G (- rsign e * x + a) ≤ L) (h4 : G (- rsign e * y + b) ≤ L)
    : G (rsign e * p + a) + G (- rsign e * q + b) ≤ U + L.
  Proof.
    destruct e; cbn in h1, h2, h3, h4 |- *.
    - refine (Rle_rewrite_l (x := G (a + p) + G (b - q)) _ _).
      { apply ap011; apply ap; cring_paths. }
      apply (two_point_pairs a b x y p q U L hp hq hpq); [fix_arg h1 | fix_arg h2 | fix_arg h3 | fix_arg h4].
    - refine (Rle_rewrite_l (x := G (a + - p) + G (b - - q)) _ _).
      { apply ap011; apply ap; cring_paths. }
      apply (two_point_pairs a b (- x) (- y) (- p) (- q) U L);
        [| | | fix_arg h1 | fix_arg h2 | fix_arg h3 | fix_arg h4].
      + rewrite !Rabs_Ropp. exact hp.
      + rewrite !Rabs_Ropp. exact hq.
      + rewrite (ap Rabs (ltac:(cring_paths) : - p - - q = - (p - q))),
          (ap Rabs (ltac:(cring_paths) : - x - - y = - (x - y))), !Rabs_Ropp.
        exact hpq.
  Qed.

End TwoPoint.

(** * 2. The complexity inside [G] *)

Section ConvexRad.

  Context `{Funext} {n : nat}.

  (** The values [G (Σ_i σ_i u_i)] for [u ∈ V]. *)
  Definition gcorr_set (G : R -> R) (V : (Fin n -> R) -> HProp) (s : Fin n -> Bool)
    : R -> HProp
    := fun t => merely {u : Fin n -> R & (V u * (t = G (signed_sum s u)))%type}.

  Example gcorr_set_id (V : (Fin n -> R) -> HProp) (s : Fin n -> Bool)
    : gcorr_set idmap V s = corr_set V s
    := idpath.

  (** [r = E_σ sup_{u ∈ V} G (Σ_i σ_i u_i)]. *)
  Definition IsGRad `{lem : ExcludedMiddle} `{ua : Univalence}
      (G : R -> R) (V : (Fin n -> R) -> HProp) (r : R) : Type
    := {S : (Fin n -> Bool) -> R & (forall s, is_lub (gcorr_set G V s) (S s))
          * (r = expect (sign_space n) S)}%type.

  (** For [G] the identity it is the unnormalised Rademacher complexity. *)
  Example isgrad_id `{lem : ExcludedMiddle} `{ua : Univalence}
      (V : (Fin n -> R) -> HProp) (r : R) : IsGRad idmap V r = IsURad V r
    := idpath.

  (** A bound on each value bounds the complexity. *)
  Lemma gurad_le_of `{lem : ExcludedMiddle} `{ua : Univalence}
      (G : R -> R) (V : (Fin n -> R) -> HProp) (r : R) (hr : IsGRad G V r)
    (B : (Fin n -> Bool) -> R) (hB : forall s u, V u -> G (signed_sum s u) ≤ B s)
    : r ≤ expect (sign_space n) B.
  Proof.
    destruct hr as [S [hS e]]. rewrite e. apply expect_le. intro s.
    apply (snd (hS s)). intros t ht. strip_truncations. destruct ht as [u [hu p]].
    rewrite p. exact (hB s u hu).
  Qed.

  Corollary gurad_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (G : R -> R) (V : (Fin n -> R) -> HProp) (r r' : R)
    (hr : IsGRad G V r) (hr' : IsGRad G V r')
    : r = r'.
  Proof.
    assert (le : forall q q', IsGRad G V q -> IsGRad G V q' -> q ≤ q').
    { intros q q' hq hq'. pose proof hq' as [S' [hS' e']]. rewrite e'.
      apply (gurad_le_of G V q hq). intros s u hu. exact (fst (hS' s) _ (tr (u; (hu, idpath)))). }
    exact (Rle_antisym _ _ (le r r' hr hr') (le r' r hr' hr)).
  Qed.

  (** For nondecreasing [G], a bounded inhabited set has a complexity. *)
  Theorem gurad_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (G : R -> R) (hm : forall y z, y ≤ z -> G y ≤ G z)
    (V : (Fin n -> R) -> HProp) (M : R)
    (hV : forall u, V u -> forall i, Rabs (u i) ≤ M) (h0 : merely {u : Fin n -> R & V u})
    : {r : R & IsGRad G V r}.
  Proof.
    assert (lub : forall s, {m : R & is_lub (gcorr_set G V s) m}).
    { intro s. apply completeness.
      - refine (tr (G (sum_fin n (fun _ => M)); _)). intros t ht. strip_truncations.
        destruct ht as [u [hu p]]. rewrite p. apply hm. apply sum_fin_le. intro i.
        exact (Rle_trans _ _ _ (rsign_mult_le_abs _ _) (hV u hu i)).
      - exact (Trunc_functor (-1)
                 (fun w => (G (signed_sum s w.1); tr (w.1; (w.2, idpath)))) h0). }
    exact (expect (sign_space n) (fun s => (lub s).1);
           ((fun s => (lub s).1); (fun s => (lub s).2, idpath))).
  Qed.

  (** * 3. Replacing one coordinate *)

  Context (G : R -> R) (hc : IsConvexOn ⊤ G) (hm : forall y z, y ≤ z -> G y ≤ G z).

  (** [F] and [F'] agree off [k], and at [k] [F] is no larger and moves
      no more than [F']. *)
  Theorem gurad_coord_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (V : (Fin n -> R) -> HProp) (F F' : (Fin n -> R) -> Fin n -> R)
    (k : Fin n) (hk : forall u i, i <> k -> F u i = F' u i)
    (hA : forall u, V u -> Rabs (F u k) ≤ Rabs (F' u k))
    (hL : forall u w, V u -> V w -> Rabs (F u k - F w k) ≤ Rabs (F' u k - F' w k))
    (r r' : R) (hr : IsGRad G (image_set F V) r) (hr' : IsGRad G (image_set F' V) r')
    : r ≤ r'.
  Proof.
    destruct hr as [S [hS e]], hr' as [S' [hS' e']].
    set (fl := equiv_flip_at k).
    assert (up : forall s u, V u -> G (signed_sum s (F' u)) ≤ S' s).
    { intros s u hu. exact (fst (hS' s) _ (tr (F' u; (tr (u; (hu, idpath)), idpath)))). }
    assert (key : forall s u w, V u -> V w
                  -> G (signed_sum s (F u)) + G (signed_sum (fl s) (F w)) ≤ S' s + S' (fl s)).
    { intros s u w hu hw.
      rewrite (signed_sum_pick k s (F u)), (signed_sum_flip_at k s (F w)).
      rewrite (signed_rest_ext k s (F u) (F' u) (hk u)),
        (signed_rest_ext k s (F w) (F' w) (hk w)).
      pose proof (up s u hu) as b1. pose proof (up s w hw) as b2.
      pose proof (up (fl s) u hu) as b3. pose proof (up (fl s) w hw) as b4.
      rewrite (signed_sum_pick k s (F' u)) in b1. rewrite (signed_sum_pick k s (F' w)) in b2.
      rewrite (signed_sum_flip_at k s (F' u)) in b3. rewrite (signed_sum_flip_at k s (F' w)) in b4.
      exact (two_point_sign G hc hm (s k) _ _ _ _ _ _ _ _ (hA u hu) (hA w hw) (hL u w hu hw)
               b1 b2 b3 b4). }
    assert (pt : forall s, S s + S (fl s) ≤ S' s + S' (fl s)).
    { intro s. assert (h1 : S s ≤ S' s + S' (fl s) - S (fl s)).
      { apply (snd (hS s)). intros t ht. strip_truncations. destruct ht as [v [hv p]].
        strip_truncations. destruct hv as [u [hu q]]. rewrite p, q.
        assert (h2 : S (fl s) ≤ S' s + S' (fl s) - G (signed_sum s (F u))).
        { apply (snd (hS (fl s))). intros t' ht'. strip_truncations.
          destruct ht' as [v' [hv' p']].
          strip_truncations. destruct hv' as [w [hw q']]. rewrite p', q'.
          pose proof (key s u w hu hw). linarith. }
        linarith. }
      linarith. }
    pose proof (expect_le (sign_space n) _ _ pt) as hE.
    rewrite !expect_plus in hE.
    rewrite (expect_flip_at k S), (expect_flip_at k S') in hE.
    rewrite e, e'. linarith.
  Qed.

  (** * 4. Replacing every coordinate *)

  Theorem gurad_compare `{lem : ExcludedMiddle} `{ua : Univalence}
      (V : (Fin n -> R) -> HProp) (F F' : (Fin n -> R) -> Fin n -> R)
    (M : R) (hF : forall u, V u -> forall i, Rabs (F u i) ≤ M)
    (hF' : forall u, V u -> forall i, Rabs (F' u i) ≤ M)
    (h0 : merely {u : Fin n -> R & V u})
    (hA : forall i u, V u -> Rabs (F u i) ≤ Rabs (F' u i))
    (hL : forall i u w, V u -> V w -> Rabs (F u i - F w i) ≤ Rabs (F' u i - F' w i))
    (r r' : R) (hr : IsGRad G (image_set F V) r) (hr' : IsGRad G (image_set F' V) r')
    : r ≤ r'.
  Proof.
    assert (ex : forall l, {q : R & IsGRad G (image_set (coord_hybrid F F' l) V) q}).
    { intro l. apply (gurad_exists G hm _ M).
      - intros v hv i. strip_truncations. destruct hv as [u [hu p]]. rewrite p.
        unfold coord_hybrid. destruct (fin_memb i l); [exact (hF' u hu i) | exact (hF u hu i)].
      - strip_truncations. destruct h0 as [u hu].
        exact (tr (coord_hybrid F F' l u; tr (u; (hu, idpath)))). }
    assert (ind : forall l q, IsGRad G (image_set (coord_hybrid F F' l) V) q -> r ≤ q).
    { intro l. induction l as [| k l IH]; intros q hq.
      - exact (Rle_of_eq _ _ (gurad_unique G _ r q hr hq)).
      - destruct (ex l) as [q0 hq0].
        refine (Rle_trans _ _ _ (IH q0 hq0) _).
        refine (gurad_coord_step V _ _ k _ _ _ q0 q hq0 hq).
        + intros u i h. unfold coord_hybrid. cbn.
          destruct (dec_paths i k) as [e | _]; [elim (h e) | reflexivity].
        + intros u hu. unfold coord_hybrid. cbn.
          destruct (dec_paths k k) as [_ | ne]; [| elim (ne idpath)].
          destruct (fin_memb k l); [exact (Rle_refl _) | exact (hA k u hu)].
        + intros u w hu hw. unfold coord_hybrid. cbn.
          destruct (dec_paths k k) as [_ | ne]; [| elim (ne idpath)].
          destruct (fin_memb k l); [exact (Rle_refl _) | exact (hL k u w hu hw)]. }
    destruct (ex (fin_all n)) as [q hq].
    refine (Rle_trans _ _ _ (ind _ q hq) (Rle_of_eq _ _ _)).
    apply (gurad_unique G (image_set F' V)); [| exact hr'].
    assert (p : coord_hybrid F F' (fin_all n) = F').
    { apply path_forall. intro u. apply path_forall. intro i.
      unfold coord_hybrid. rewrite fin_memb_all. reflexivity. }
    rewrite <- p. exact hq.
  Qed.

  (** * 5. The contraction lemma *)

  (** [E sup G(Σ σᵢ φᵢ(uᵢ)) ≤ E sup G(Σ σᵢ ρ uᵢ)] for [ρ]-Lipschitz [φᵢ]
      with [φᵢ(0) = 0]: Ledoux and Talagrand's comparison, as Golowich,
      Rakhlin and Shamir use it in Lemma 1. *)
  Theorem gurad_contract `{lem : ExcludedMiddle} `{ua : Univalence}
      (V : (Fin n -> R) -> HProp) (M : R)
    (hV : forall u, V u -> forall i, Rabs (u i) ≤ M) (h0 : merely {u : Fin n -> R & V u})
    (phi : Fin n -> R -> R) (rho : R) (hrho : 0 ≤ rho) (hphi0 : forall i, phi i 0 = 0)
    (hphi : forall i y z, Rabs (phi i y - phi i z) ≤ rho * Rabs (y - z))
    (r r' : R) (hr : IsGRad G (image_set (fun u i => rho * u i) V) r)
    (hr' : IsGRad G (image_set (fun u i => phi i (u i)) V) r')
    : r' ≤ r.
  Proof.
    assert (habs : forall y, Rabs (rho * y) = rho * Rabs y).
    { intro y. rewrite Rabs_mult, (Rabs_pos_eq rho hrho). reflexivity. }
    assert (hA : forall i y, Rabs (phi i y) ≤ Rabs (rho * y)).
    { intros i y. pose proof (hphi i y 0) as h. rewrite hphi0 in h.
      rewrite (ap Rabs (ltac:(cring_paths) : phi i y - 0 = phi i y)),
        (ap Rabs (ltac:(cring_paths) : y - 0 = y)) in h.
      rewrite habs. exact h. }
    refine (gurad_compare V _ (fun u i => rho * u i) (rho * M) _ _ h0 _ _ r' r hr' hr).
    - intros u hu i. cbn. refine (Rle_trans _ _ _ (hA i (u i)) _).
      rewrite habs. exact (Rmult_le_compat_l _ _ _ hrho (hV u hu i)).
    - intros u hu i. cbn. rewrite habs. exact (Rmult_le_compat_l _ _ _ hrho (hV u hu i)).
    - intros i u hu. exact (hA i (u i)).
    - intros i u w hu hw. cbn.
      rewrite (ap Rabs (ltac:(cring_paths) : rho * u i - rho * w i = rho * (u i - w i))), habs.
      exact (hphi i (u i) (w i)).
  Qed.

End ConvexRad.
