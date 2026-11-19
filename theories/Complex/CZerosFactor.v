(** A holomorphic function on a disc with no zero on a circle has finitely many zeros
    in a closed disc ([zeros_finite]), and is a product of linear factors and a function
    with no zero near the circle's disc ([zeros_factor]). The number of factors
    ([IsZeroCount]) is therefore the integral of [f'/f] over [2πi]
    ([zero_count_integral], [zero_count_unique]), and Rouché's theorem holds for it
    ([rouche_circle]).

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course in
    Complex Analysis, edition 1.6 (August 2025), the proof of Theorem 9.3.2 and
    Theorem 9.3.3 (pp. 148-149), read in the authors' PDF on the rendered pages. Beck
    says "You may meditate about the fact why there can be only finitely many zeros".
    Here the closed disc is covered by balls that each hold at most one zero
    (Complex/CDiscCompact, Complex/CZeroOrder), and the zeros are divided out down a
    list that contains them. The hypotheses on the circle are stated for every point of
    modulus [r], since no lemma puts such a point on the parametrized circle.

    Layer: Complex/ (above Analysis/ and Topology/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List ListLength Notations Field DecField
  Power CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences RatioTest Pi Complex ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CDerivativeRational CIntegral CPathIntegral
  CCircle CWinding CResidue CArgument CRouche CDiscCompact CZeroOrder.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** [f] has [n] zeros inside the circle of radius [r] about [c], counted by repetition. *)
Definition IsZeroCount `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : C -> C) (c : C) (r : R) (n : nat) : Type
  := merely {zs : list C & {r' : R & {g : C -> C & {g' : C -> C &
       ((r < r') * (length zs = n) * (forall a, InList a zs -> Cmod (a - c) < r)
        * holomorphic_on (Cdisc c r') g g' * (forall z, Cdisc c r' z -> g z <> 0)
        * (forall z, Cdisc c r' z -> f z = (zero_poly_fun zs z * g z)%hierarchy))%type}}}}.

(** A constant [1] has no zeros. *)
Example zero_count_one_fun `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r : R) : IsZeroCount (fun _ => 1) c r 0.
Proof.
  assert (lt : r < r + 1) by (pose proof Rlt_0_1; linarith).
  refine (tr (nil; (r + 1; (fun _ => 1; (fun _ => 0; (lt, idpath, fun a ia => _,
            fun z _ => C_derivable_pt_lim_const 1 z, fun z _ e => _, fun z _ => _)))))).
  - destruct ia.
  - exact (R1_neq_R0 (ap Re e)).
  - cbn. cring_paths.
Qed.

(** One linear factor is one zero. *)
Example zero_count_linear `{lem : ExcludedMiddle} `{ua : Univalence}
    (c a : C) (r : R) (ha : Cmod (a - c) < r)
  : IsZeroCount (fun z => z - a) c r 1.
Proof.
  assert (lt : r < r + 1) by (pose proof Rlt_0_1; linarith).
  refine (tr (a :: nil; (r + 1; (fun _ => 1; (fun _ => 0; (lt, idpath, fun b ib => _,
            fun z _ => C_derivable_pt_lim_const 1 z, fun z _ e => _, fun z _ => _)))))).
  - destruct ib as [e | []]. destruct e. exact ha.
  - exact (R1_neq_R0 (ap Re e)).
  - cbn. cring_paths.
Qed.

(** Linear factors at [a], [k] of them, in front of those of a list. *)
Lemma zero_poly_npow `{lem : ExcludedMiddle} `{ua : Univalence} (a : C) (k : nat) (l : list C)
  : {zs : list C & ((forall b, InList b zs -> (a = b) + InList b l)
       * forall z, zero_poly_fun zs z = (npow (z - a) k * zero_poly_fun l z)%hierarchy)%type}.
Proof.
  induction k as [|k [zs [i e]]].
  - refine (l; (fun b hb => inr hb, fun z => _)). cbn. cring_paths.
  - refine (a :: zs; (fun b hb => _, fun z => _)).
    + destruct hb as [p | q].
      * exact (inl p).
      * exact (i b q).
    + change (zero_poly_fun (a :: zs) z) with ((z - a) * zero_poly_fun zs z).
      rewrite (e z). change (npow (z - a) (S k)) with ((z - a) * npow (z - a) k).
      cring_paths.
Qed.

(** A radius past [r], and below every listed modulus past [r]. *)
Lemma radius_gap `{lem : ExcludedMiddle} `{ua : Univalence}
    (c : C) (r r2 : R) (hr : r < r2) (L : list C)
  : {r' : R & ((r < r') * (r' ≤ r2)
       * forall a, InList a L -> (Cmod (a - c) ≤ r) + (r' ≤ Cmod (a - c)))%type}.
Proof.
  induction L as [|a l [r' [[h1 h2] h3]]].
  - exact (r2; (hr, Rle_refl _, fun a ia => Empty_rec ia)).
  - destruct (Rle_lt_dec (Cmod (a - c)) r) as [q | q].
    + refine (r'; (h1, h2, fun b ib => _)).
      destruct ib as [p | i].
      * destruct p. exact (inl q).
      * exact (h3 b i).
    + pose proof (Rmin_l r' (Cmod (a - c))) as m1.
      pose proof (Rmin_r r' (Cmod (a - c))) as m2.
      refine (Rmin r' (Cmod (a - c)); (Rmin_glb_lt _ _ _ h1 q, Rle_trans _ _ _ m1 h2,
                fun b ib => _)).
      destruct ib as [p | i].
      * destruct p. exact (inr m2).
      * destruct (h3 b i) as [u | u].
        -- exact (inl u).
        -- exact (inr (Rle_trans _ _ _ m1 u)).
Qed.

Section ZerosFactor.

  (** The zeros in a closed disc lie in a finite list. *)
  Theorem zeros_finite `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (f f' : C -> C) (c w : C) (R0 r : R) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f') (hw : Cdisc c R0 w) (nw : f w <> 0)
    : merely {L : list C & forall z, Cmod (z - c) ≤ r -> f z = 0 -> merely (InList z L)}.
  Proof.
    set (I := {a : C & {rho : R & ((0 < rho)
                  * forall z, Cmod (z - a) < rho -> f z = 0 -> z = a)%type}}).
    assert (cov : forall z, Cmod (z - c) ≤ r
                  -> merely {i : I & Cmod (z - i.1) < i.2.1}).
    { intros z hz.
      assert (dz : Cdisc c R0 z) by exact (Rle_lt_trans _ _ _ hz hrR).
      pose proof (zero_isolated f f' c z w R0 hf dz hw nw) as Z.
      strip_truncations. destruct Z as [rho [p h]].
      refine (tr ((z; (rho; (p, h))); _)). cbn. rewrite Cmod_sub_self. exact p. }
    pose proof (Cdisc_cover c r I (fun i => i.1) (fun i => i.2.1) cov) as S.
    strip_truncations. destruct S as [l hl].
    refine (tr (list_map pr1 l; fun z hz e => _)).
    pose proof (hl z hz) as W. strip_truncations. destruct W as [i [ii hi]].
    pose proof (snd i.2.2 z hi e) as q.
    apply tr. rewrite q. exact (inlist_map pr1 l i ii).
  Qed.

  (** Divide out the zeros, down a list that contains them. *)
  Lemma zeros_divide `{lem : ExcludedMiddle} `{ua : Univalence}
      (c : C) (R0 r1 : R) (hr1 : r1 ≤ R0) (L : list C)
    : forall (f f' : C -> C) (w : C), holomorphic_on (Cdisc c R0) f f' -> Cdisc c R0 w -> f w <> 0
      -> (forall z, Cmod (z - c) < r1 -> f z = 0 -> merely (InList z L))
      -> merely {zs : list C & {g : C -> C & {g' : C -> C &
           (holomorphic_on (Cdisc c R0) g g'
            * (forall z, f z = (zero_poly_fun zs z * g z)%hierarchy)
            * (forall z, Cmod (z - c) < r1 -> g z <> 0)
            * (forall a, InList a zs -> (Cmod (a - c) < r1) * (f a = 0)))%type}}}.
  Proof.
    induction L as [|a l IH]; intros f f' w hf hw nw hL.
    - refine (tr (nil; (f; (f'; (hf, fun z => _, fun z hz e => _, fun a ia => Empty_rec ia))))).
      + cbn. cring_paths.
      + pose proof (hL z hz e) as Q. strip_truncations. exact Q.
    - assert (rest : (forall z, Cmod (z - c) < r1 -> f z = 0 -> a <> z)
              -> merely {zs : list C & {g : C -> C & {g' : C -> C &
                   (holomorphic_on (Cdisc c R0) g g'
                    * (forall z, f z = (zero_poly_fun zs z * g z)%hierarchy)
                    * (forall z, Cmod (z - c) < r1 -> g z <> 0)
                    * (forall a, InList a zs -> (Cmod (a - c) < r1) * (f a = 0)))%type}}}).
      { intro nz. refine (IH f f' w hf hw nw (fun z hz e => _)).
        pose proof (hL z hz e) as Q. strip_truncations. destruct Q as [p | q].
        - destruct (nz z hz e p).
        - exact (tr q). }
      destruct (Rle_lt_dec r1 (Cmod (a - c))) as [out | ina].
      { refine (rest (fun z hz _ p => _)). destruct p.
        exact (Rlt_not_le _ _ hz out). }
      destruct (C_decpaths (f a) 0) as [fa | nfa].
      2: { refine (rest (fun z _ e p => _)). destruct p. exact (nfa e). }
      assert (ha : Cdisc c R0 a) by exact (Rlt_le_trans _ _ _ ina hr1).
      pose proof (zero_order f f' c a w R0 hf ha hw nw) as O.
      strip_truncations. destruct O as [k [g [g' [[hg eg] na]]]].
      assert (hLg : forall z, Cmod (z - c) < r1 -> g z = 0 -> merely (InList z l)).
      { intros z hz gz.
        assert (fz : f z = 0) by (rewrite (eg z), gz; cring_paths).
        pose proof (hL z hz fz) as Q. strip_truncations. destruct Q as [p | q].
        - destruct p. destruct (na gz).
        - exact (tr q). }
      pose proof (IH g g' a hg ha na hLg) as R.
      strip_truncations. destruct R as [zs1 [g1 [g1' [[[hg1 e1] n1] i1]]]].
      destruct (zero_poly_npow a k zs1) as [zs [izs ezs]].
      refine (tr (zs; (g1; (g1'; (hg1, fun z => _, n1, fun b hb => _))))).
      + rewrite (eg z), (e1 z), (ezs z). cring_paths.
      + destruct (izs b hb) as [p | q].
        * destruct p. exact (ina, fa).
        * destruct (i1 b q) as [lb gb].
          refine (lb, _). rewrite (eg b), gb. cring_paths.
  Qed.

  (** With no zero on the circle, the zeros inside it can be counted. *)
  Theorem zeros_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f')
    (hcirc : forall z, Cmod (z - c) = r -> f z <> 0)
    : merely {n : nat & IsZeroCount f c r n}.
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    pose proof (Rmid_gt _ _ hrR) as m1. pose proof (Rmid_lt _ _ hrR) as m2.
    set (r2 := (r + R0) / 2) in *.
    pose proof (Cdisc_circle c R0 r 0 hr0 hrR) as hw.
    pose proof (hcirc _ (Ccircle_dist c r 0 hr0)) as nw.
    pose proof (zeros_finite f f' c _ R0 r2 m2 hf hw nw) as Fin.
    strip_truncations. destruct Fin as [L hL].
    destruct (radius_gap c r r2 m1 L) as [r' [[h1 h2] h3]].
    assert (h4 : r' ≤ R0) by exact (Rle_trans _ _ _ h2 (Rlt_le_incl _ _ m2)).
    assert (h5 : r' < R0) by exact (Rle_lt_trans _ _ _ h2 m2).
    assert (sub : forall z, Cmod (z - c) < r' -> Cmod (z - c) ≤ r2)
      by exact (fun z hz => Rlt_le_incl _ _ (Rlt_le_trans _ _ _ hz h2)).
    pose proof (zeros_divide c R0 r' h4 L f f' _ hf hw nw (fun z hz e => hL z (sub z hz) e)) as D.
    strip_truncations. destruct D as [zs [g [g' [[[hg e] n] i]]]].
    refine (tr (length zs; tr (zs; (r'; (g; (g'; (h1, idpath, fun a ia => _,
              fun z hz => hg z (Rlt_trans _ _ _ hz h5), n, fun z _ => e z))))))).
    destruct (i a ia) as [la fa].
    pose proof (hL a (sub a la) fa) as Q. strip_truncations.
    destruct (h3 a Q) as [u | u].
    - destruct (Rle_lt_dec r (Cmod (a - c))) as [v | v].
      + destruct (hcirc a (Rle_antisym _ _ u v) fa).
      + exact v.
    - destruct (Rlt_not_le _ _ la u).
  Qed.

  (** The count is the integral of [f'/f] over [2πi]: Beck, Theorem 9.3.2. *)
  Theorem zero_count_integral `{lem : ExcludedMiddle} `{ua : Univalence}
      (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f') (n : nat) (hn : IsZeroCount f c r n)
    : merely (has_path_integral (fun z => f' z / f z) (Ccircle c r) (Ccircle' r) 0 (2 * pi)
                (C_of_R (2 * pi) * Ci * C_of_R (INR n))).
  Proof.
    unfold IsZeroCount in hn. strip_truncations.
    destruct hn as [zs [r' [g [g' [[[[[h1 h2] h3] h4] h5] h6]]]]].
    pose proof (Rmin_l r' R0) as m1. pose proof (Rmin_r r' R0) as m2.
    pose proof (Rmin_glb_lt _ _ _ h1 hrR) as m3.
    set (r3 := Rmin r' R0) in *.
    assert (s1 : forall z, Cdisc c r3 z -> Cdisc c r' z)
      by exact (fun z hz => Rlt_le_trans _ _ _ hz m1).
    assert (s2 : forall z, Cdisc c r3 z -> Cdisc c R0 z)
      by exact (fun z hz => Rlt_le_trans _ _ _ hz m2).
    apply tr. destruct h2.
    exact (argument_principle_circle g g' c r3 r hr m3 (fun z hz => h4 z (s1 z hz))
             (fun z hz => h5 z (s1 z hz)) zs h3 f f' (fun z hz => h6 z (s1 z hz))
             (fun z hz => hf z (s2 z hz))).
  Qed.

  Theorem zero_count_unique `{lem : ExcludedMiddle} `{ua : Univalence}
      (f f' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f') (n m : nat)
    (hn : IsZeroCount f c r n) (hm : IsZeroCount f c r m)
    : n = m.
  Proof.
    pose proof (zero_count_integral f f' c R0 r hr hrR hf n hn) as I1.
    pose proof (zero_count_integral f f' c R0 r hr hrR hf m hm) as I2.
    strip_truncations.
    exact (winding_count_inj _ _ (C_has_integral_unique _ _ _ _ _ I1 I2)).
  Qed.

  (** Beck, Theorem 9.3.3, on a circle. *)
  Theorem rouche_circle `{lem : ExcludedMiddle} `{ua : Univalence}
      `{H : Funext} (f f' g g' : C -> C) (c : C) (R0 r : R) (hr : 0 < r) (hrR : r < R0)
    (hf : holomorphic_on (Cdisc c R0) f f') (hg : holomorphic_on (Cdisc c R0) g g')
    (hlt : forall z, Cmod (z - c) = r -> Cmod (g z) < Cmod (f z)) (n : nat)
    (hn : IsZeroCount f c r n)
    : IsZeroCount (fun z => f z + g z) c r n.
  Proof.
    pose proof (Rlt_le_incl _ _ hr) as hr0.
    assert (hh : holomorphic_on (Cdisc c R0) (fun z => f z + g z) (fun z => f' z + g' z))
      by exact (fun z dz => C_derivable_pt_lim_plus _ _ _ _ _ (hf z dz) (hg z dz)).
    pose proof (zeros_factor _ _ c R0 r hr hrR hh
                  (fun z hz => snd (rouche_nonzero _ _ (hlt z hz)))) as Z.
    pose proof (zero_count_integral f f' c R0 r hr hrR hf n hn) as I1.
    unfold IsZeroCount at 1. strip_truncations. destruct Z as [m hm].
    pose proof (zero_count_integral _ _ c R0 r hr hrR hh m hm) as I2.
    strip_truncations.
    pose proof (rouche_integral f f' g g' c R0 r hr hrR hf hg
                  (fun t => hlt _ (Ccircle_dist c r t hr0)) _ I1) as I3.
    pose proof (winding_count_inj _ _ (C_has_integral_unique _ _ _ _ _ I2 I3)) as e.
    destruct e. exact (tr hm).
  Qed.

End ZerosFactor.

(** Beck, Example 9.3.4: [z⁵ + z⁴ + z³ + z² + z + 1] has five zeros of modulus below [2]. *)
Example zero_count_beck `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext}
  : IsZeroCount (fun z => npow z 5 + (npow z 4 + npow z 3 + npow z 2 + z + 1)) 0 2 5.
Proof.
  assert (lt23 : (2 : R) < 2 + 1) by (pose proof Rlt_0_1; linarith).
  assert (hzero : (0 : R) < 2) by exact Rlt_0_2.
  refine (rouche_circle (fun z => npow z 5) _
            (fun z => npow z 4 + npow z 3 + npow z 2 + z + 1) _ 0 (2 + 1) 2 hzero lt23
            (fun z _ => C_derivable_pt_lim_npow 4 z) _ _ 5 _).
  - intros z _.
    exact (C_derivable_pt_lim_plus _ _ _ _ _
             (C_derivable_pt_lim_plus _ _ _ _ _
                (C_derivable_pt_lim_plus _ _ _ _ _
                   (C_derivable_pt_lim_plus _ _ _ _ _ (C_derivable_pt_lim_npow 3 z)
                      (C_derivable_pt_lim_npow 2 z))
                   (C_derivable_pt_lim_npow 1 z))
                (C_derivable_pt_lim_id z))
             (C_derivable_pt_lim_const 1 z)).
  - intros z hz.
    assert (ez : Cmod z = 2).
    { refine (_ @ hz). apply ap. cring_paths. }
    assert (P : forall k, Cmod (npow z k) = npow (2 : R) k).
    { intro k. induction k as [|k IH].
      - exact Cmod_1.
      - change (npow z (S k)) with (z * npow z k).
        change (npow (2 : R) (S k)) with (2 * npow (2 : R) k).
        rewrite Cmod_mult, ez, IH. reflexivity. }
    pose proof (Cmod_triangle (npow z 4 + npow z 3 + npow z 2 + z) 1) as T1.
    pose proof (Cmod_triangle (npow z 4 + npow z 3 + npow z 2) z) as T2.
    pose proof (Cmod_triangle (npow z 4 + npow z 3) (npow z 2)) as T3.
    pose proof (Cmod_triangle (npow z 4) (npow z 3)) as T4.
    rewrite Cmod_1 in T1. rewrite ez in T2. rewrite (P 2%nat) in T3. rewrite (P 3%nat), (P 4%nat) in T4.
    rewrite (P 5%nat).
    cbn in T1, T2, T3, T4 |- *.
    linarith.
  - refine (tr (0 :: 0 :: 0 :: 0 :: 0 :: nil; (2 + 1; (fun _ => 1; (fun _ => 0; (lt23, idpath,
              fun a ia => _, fun z _ => C_derivable_pt_lim_const 1 z, fun z _ e => _,
              fun z _ => _)))))).
    + assert (a0 : a = 0).
      { destruct ia as [e | [e | [e | [e | [e | []]]]]]; exact e^. }
      rewrite a0. rewrite Cmod_sub_self. exact hzero.
    + exact (R1_neq_R0 (ap Re e)).
    + cbn. cring_paths.
Qed.
