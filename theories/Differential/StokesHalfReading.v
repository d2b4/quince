(** Stokes's theorem in one chart with boundary, for any reading with smooth coefficients that
    vanishes off a compact subset of [A] ([stokes_half_reading]). [StokesHalfChart] asks one
    extension on a ball; here extensions exist only near each point, so the reading is split by
    plateaus on [Rⁿ⁺¹], which are smooth everywhere: [σ a] has the one extension [σ F] on the ball
    that holds [σ]'s support ([stokes_reading_ball]). The sum is additive in the reading
    ([stokes_reading_plus]), and both sides of it are integrable.

    Original. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017), Theorem 9.9, step
    2 (p. 120), third equality, and Michor, *Topics in Differential Geometry* (2008), author's PDF,
    10.11 (pp. 129-130), reduce to one chart; the second split here is what "smooth on a half-open set"
    costs when it means a local restriction.

    Contents:
    1. Sums and multiples of readings
    2. The statement in one chart
    3. Integrability
    4. Additivity
    5. One ball
    6. The theorem

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Operations Notations Subsets List Projective CRingTactic.
From Quince.Combinatorics Require Import ListSum.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.Algebra Require Import FreeModule.
From Quince.LinearAlgebra Require Import DotProduct.
From Quince.Tensor Require Import WedgeOne.
From Quince.Analysis Require Import OpenVec OpenSubsets.
From Quince.Topology Require Import Space Compact EuclideanCompact.
From Quince.Measure Require Import SigmaAlgebra Borel IndicatorReal Integrable IntegralLinear VecSigma LebesgueVec.
From Quince.Differential Require Import CkOn CkOnCompose SmoothOn SmoothLocal Chart Atlas Forms ChartExtDeriv VecPrepend
  CompactIntegrable SmoothPlateau HalfSpace HalfForm HalfFormDeriv HalfInterior
  HalfNull LabelSum HalfPartition BoundaryChart BoundaryAtlas StokesHalfChart.

Local Open Scope hierarchy_scope.

#[local] Existing Instance measurable_R.

Local Notation full := (fun _ : fvec (R := R) _ => Build_HProp Unit).

(** * 1. Sums and multiples of readings *)

Section Readings.

  Context `{Funext} {n k : nat} (A : fvec (R := R) n.+1 -> HProp).

  Local Notation vec := (fvec (R := R) n.+1).

  Lemma issmoothhalfreading_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (a b : form n.+1 k) (ha : IsSmoothHalfReading A a)
    (hb : IsSmoothHalfReading A b) : IsSmoothHalfReading A (fun y v => a y v + b y v).
  Proof.
    intros y ay. pose proof (ha y ay) as c1. pose proof (hb y ay) as c2. strip_truncations.
    destruct c1 as [W [F [[oW wy] [[fF sF] eF]]]], c2 as [W' [F' [[oW' wy'] [[fF' sF'] eF']]]].
    pose proof (isopenvec_meet W W' oW oW') as oU.
    refine (tr (W ⊓ W'; (fun z v => F z v + F' z v; ((oU, (wy, wy')), ((_, fun v => _), _))))).
    - exact (isformon_sum _ F F' (fun z uz => fF z (fst uz)) (fun z uz => fF' z (snd uz))).
    - exact (issmoothon_plus _ oU _ _ (issmoothon_subset W _ (fun z uz => fst uz) _ (sF v))
               (issmoothon_subset W' _ (fun z uz => snd uz) _ (sF' v))).
    - intros z v [wz wz'] az. rewrite (eF z v wz az), (eF' z v wz' az). reflexivity.
  Qed.

  Lemma issmoothhalfreading_scale `{lem : ExcludedMiddle} `{ua : Univalence}
      (f : vec -> R) (hf : IsSmoothOn full f) (a : form n.+1 k)
    (ha : IsSmoothHalfReading A a) : IsSmoothHalfReading A (fun y v => f y * a y v).
  Proof.
    intros y ay. refine (Trunc_functor (-1) _ (ha y ay)).
    intros [W [F [[oW wy] [[fF sF] eF]]]].
    refine (W; (fun z v => f z * F z v; ((oW, wy), ((_, fun v => _), _)))).
    - exact (isformon_scale W f F fF).
    - exact (issmoothon_mult W oW _ _ (issmoothon_subset _ W (fun _ _ => tt) f hf) (sF v)).
    - intros z v wz az. rewrite (eF z v wz az). reflexivity.
  Qed.

End Readings.

Section StokesReading.

  Context `{HasTrChoice 0 nat} {n : nat} (A : fvec (R := R) n.+1 -> HProp).

  Local Notation vec := (fvec (R := R) n.+1).
  Local Notation slice := (fun t : fvec (R := R) n => A (fprepend 0 t)).
  Local Notation etop := (fun i : Fin n.+1 => fbasis n.+1 i).
  Local Notation ebdy := (fun q : Fin n => fbasis n.+1 (fskip n fin_zero q)).

  (** * 2. The statement in one chart *)

  Definition StokesReading `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (a : form n.+1 n) (ha : IsSmoothHalfReading A a) : Type
    := integral (lebesgue_vec n.+1)
         (fun x => rind (half_interior A) x * half_ext_deriv A oA a ha x etop)
       = integral (lebesgue_vec n) (fun t => rind slice t * a (fprepend 0 t) ebdy).

  Example stokesreading_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (a : form n.+1 n) (ha : IsSmoothHalfReading A a)
    : StokesReading oA a ha
      = (integral (lebesgue_vec n.+1)
           (fun x => rind (half_interior A) x * half_ext_deriv A oA a ha x etop)
         = integral (lebesgue_vec n) (fun t => rind slice t * a (fprepend 0 t) ebdy))
    := idpath.

  (** * 3. Integrability *)

  Section Integrability.

    Context (C : vec -> HProp) (cC : @IsCompact _ (open_fvec n.+1) C) (sC : subset C A) (a : form n.+1 n)
      (hz : forall x v, A x -> ~ C x -> a x v = 0).

    Lemma half_ext_deriv_off_compact `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a)
        (x : vec) (ax : A x) (nc : ~ C x) (v : Fin n.+1 -> vec)
      : half_ext_deriv A oA a ha x v = 0.
    Proof.
      pose proof (fst (fst (heine_borel_euclid n.+1 C) (compact_euclid C cC))) as cl.
      pose proof (snd (isopenvec_iff_open _) cl x nc) as b.
      strip_truncations. destruct b as [r [pr hr]].
      exact (half_ext_deriv_vanish A a oA ha x ax r pr
               (fun h u hh ah => hz _ u ah (hr h hh)) v).
    Qed.

    Lemma integrable_stokes_lhs `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a)
      : IsIntegrable (lebesgue_vec n.+1)
          (fun x => rind (half_interior A) x * half_ext_deriv A oA a ha x etop).
    Proof.
      refine (integrable_half_compact A oA _ _ C cC sC
                (fun x ax nc => (half_ext_deriv_off_compact oA ha) x ax nc etop)).
      intros y ay. refine (Trunc_functor (-1) _ (issmoothhalfreading_half_ext_deriv A a oA ha y ay)).
      intros [W [F [[oW wy] [[_ sF] eF]]]].
      exact (W; (fun z => F z etop; ((oW, wy), (sF etop, fun z wz az => eF z etop wz az)))).
    Qed.

    (** The part of [C] on the boundary, as a set of [Rⁿ]. *)
    Lemma compact_slice `{lem : ExcludedMiddle} `{ua : Univalence}
        : @IsCompact _ (open_fvec n) (fun t => C (fprepend 0 t)).
    Proof.
      assert (ch : @closed _ _ (open_fvec n.+1) (fun x : vec => Build_HProp (x fin_zero = 0))).
      { intros x nx.
        assert (pr : 0 < x fin_zero * x fin_zero) by exact (Rsqr_pos _ nx).
        apply tr. exists (x fin_zero * x fin_zero). refine (pr, fun k hk e => _).
        pose proof (coord_sq_le_dot k fin_zero) as q.
        change (x fin_zero + k fin_zero = 0) in e.
        assert (ek : k fin_zero = - x fin_zero).
        { refine (_ @ ap (fun s => s - x fin_zero) e @ _); cring_paths. }
        rewrite ek in q.
        assert (e2 : - x fin_zero * - x fin_zero = x fin_zero * x fin_zero) by cring_paths.
        rewrite e2 in q. exact (Rlt_irrefl _ (Rle_lt_trans _ _ _ q hk)). }
      intros J U oU c.
      refine (Trunc_functor (-1) _ (compact_meet_closed C _ cC ch J
                (fun j x => U j (fdrop x)) (fun j => isopenvec_fdrop _ (oU j)) _)).
      - intros [l hl]. refine (l; fun t kt => _).
        refine (Trunc_functor (-1) _ (hl (fprepend 0 t) (kt, fprepend_zero (0 : R) t))).
        intros [j [ij u]]. rewrite fdrop_prepend in u. exact (j; (ij, u)).
      - intros x [kx h0]. assert (e : fprepend 0 (fdrop x) = x) by exact (fprepend_zero_fdrop x h0).
        refine (Trunc_functor (-1) _ (c (fdrop x) _)); [exact idmap |].
        change (C (fprepend 0 (fdrop x))). rewrite e. exact kx.
    Qed.

    Lemma integrable_stokes_rhs `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a)
      : IsIntegrable (lebesgue_vec n) (fun t => rind slice t * a (fprepend 0 t) ebdy).
    Proof.
      pose proof (isopenhalf_slice A oA) as oS.
      refine (integrable_rind_compact slice (fun t => a (fprepend 0 t) ebdy) _ oS _ compact_slice
                (fun t kt => sC _ kt) (fun t st nk => hz _ _ st nk)).
      refine (isckon_continuous _ oS 0 _ (issmoothon_isckon _ _ _ 1)).
      apply issmoothon_local. intros t st. refine (Trunc_functor (-1) _ (ha _ st)).
      intros [W [F [[oW wy] [[_ sF] eF]]]].
      pose proof (isopenvec_meet _ _ oS (isopenvec_slice W oW)) as oU.
      refine (_; (oU, (st, wy), fun s hs => fst hs, _)).
      refine (issmoothon_ext _ (fun s => F (fprepend 0 s) ebdy) _ _ _).
      - intros s [ss ws]. exact (eF _ _ ws ss).
      - exact (issmoothon_compose _ oU W oW (fun s => fprepend 0 s) _ (fun s hs => snd hs)
                 (issmoothmapon_fprepend _ oU) (sF _)).
    Qed.

  End Integrability.

  (** * 4. Additivity *)

  Theorem stokes_reading_plus `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (C : vec -> HProp) (cC : @IsCompact _ (open_fvec n.+1) C)
    (sC : subset C A) (a b c : form n.+1 n) (ha : IsSmoothHalfReading A a)
    (hb : IsSmoothHalfReading A b) (hc : IsSmoothHalfReading A c)
    (za : forall x v, A x -> ~ C x -> a x v = 0) (zb : forall x v, A x -> ~ C x -> b x v = 0)
    (e : forall y v, A y -> c y v = a y v + b y v)
    (sa : StokesReading oA a ha) (sb : StokesReading oA b hb)
    : StokesReading oA c hc.
  Proof.
    pose proof (integrable_stokes_lhs C cC sC a za oA ha) as ia.
    pose proof (integrable_stokes_lhs C cC sC b zb oA hb) as ib.
    pose proof (integrable_stokes_rhs C cC sC a za oA ha) as ja.
    pose proof (integrable_stokes_rhs C cC sC b zb oA hb) as jb.
    unfold StokesReading in *.
    refine (_ @ integral_plus (lebesgue_vec n.+1) _ _ @ ap011 plus sa sb
              @ (integral_plus (lebesgue_vec n) _ _)^ @ _).
    - apply ap. apply path_forall; intro x.
      destruct (LEM (half_interior A x) _) as [ix | nx].
      + rewrite (half_ext_deriv_plus A oA a b c ha hb hc e x (fst ix) etop). cring_paths.
      + rewrite !(rind_out (half_interior A) x nx). cring_paths.
    - apply ap. apply path_forall; intro t.
      destruct (LEM (A (fprepend 0 t)) _) as [st | nt].
      + rewrite (e _ ebdy st). cring_paths.
      + rewrite !(rind_out (fun t' : fvec (R := R) n => A (fprepend 0 t')) t nt). cring_paths.
  Qed.

  (** A reading that vanishes on [A] has both sides [0]. *)
  Lemma stokes_reading_zero `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (a : form n.+1 n) (ha : IsSmoothHalfReading A a)
    (hz : forall x v, A x -> a x v = 0) : StokesReading oA a ha.
  Proof.
    unfold StokesReading.
    assert (e1 : (fun x => rind (half_interior A) x * half_ext_deriv A oA a ha x etop) = fun _ => 0).
    { apply path_forall; intro x. destruct (LEM (half_interior A x) _) as [ix | nx].
      - rewrite (half_ext_deriv_vanish A a oA ha x (fst ix) 1 Rlt_0_1
                   (fun h u _ ah => hz _ u ah) etop). cring_paths.
      - rewrite (rind_out (half_interior A) x nx). cring_paths. }
    assert (e2 : (fun t => rind slice t * a (fprepend 0 t) ebdy) = fun _ => 0).
    { apply path_forall; intro t. destruct (LEM (A (fprepend 0 t)) _) as [st | nt].
      - rewrite (hz _ _ st). cring_paths.
      - rewrite (rind_out (fun t' : fvec (R := R) n => A (fprepend 0 t')) t nt). cring_paths. }
    rewrite e1, e2. exact (integral_zero (lebesgue_vec n.+1) @ (integral_zero (lebesgue_vec n))^).
  Qed.

  (** Two readings that agree on [A] have the same statement. *)
  Lemma stokes_reading_ext `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (C : vec -> HProp) (cC : @IsCompact _ (open_fvec n.+1) C)
    (sC : subset C A) (a b : form n.+1 n) (ha : IsSmoothHalfReading A a)
    (hb : IsSmoothHalfReading A b) (zb : forall x v, A x -> ~ C x -> b x v = 0)
    (e : forall y v, A y -> a y v = b y v) (sb : StokesReading oA b hb)
    : StokesReading oA a ha.
  Proof.
    assert (h0 : IsSmoothHalfReading (k := n) A (fun _ _ => 0)) by exact (issmoothhalfreading_zero A).
    refine (stokes_reading_plus oA C cC sC b (fun _ _ => 0) a hb h0 ha zb (fun _ _ _ _ => idpath)
              (fun y v ay => e y v ay @ _) sb (stokes_reading_zero oA _ h0 (fun _ _ _ => idpath))).
    cring_paths.
  Qed.

  (** * 5. One ball *)

  Theorem stokes_reading_ball `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (a : form n.+1 n) (ha : IsSmoothHalfReading A a)
    (W : vec -> HProp) (oW : IsOpenVec W) (F : form n.+1 n) (hF : IsFormOn W F)
    (sF : forall v, IsSmoothOn W (fun y => F y v)) (hFa : forall z v, W z -> A z -> F z v = a z v)
    (c : vec) (s r : R) (hsr : s < r)
    (hW : forall x, dot (x - c) (x - c) < r -> W x)
    (hV : forall x, dot (x - c) (x - c) < r -> halfspace n x -> A x)
    (hsupp : forall x v, A x -> s < dot (x - c) (x - c) -> a x v = 0)
    : StokesReading oA a ha.
  Proof.
    unfold StokesReading.
    rewrite <- (integral_half_interior A (fst oA)).
    exact (stokes_half_chart A oA a _ (ishalfextderiv_half_ext_deriv A a oA ha) W oW F
             (form_family W oW F sF) hF (isformpartialson_form_family W oW F sF 1) hFa c s r hsr
             hW hV hsupp).
  Qed.

  (** * 6. The theorem *)

  (** A ball whose half lies in [A], with one extension of [a] on it. The cover is indexed by the
      centre and radius alone, and [LEM] says whether such an extension exists, so its index stays
      in the small universe that the compactness of [C] in [integrable_stokes_lhs] has. *)
  Local Definition BallData `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R) : Type
    := {W : vec -> HProp & {F : form n.+1 n
         & prod (prod (0 < snd d) (IsOpenVec W))
             (prod (prod (IsFormOn W F) (forall v, IsSmoothOn W (fun y => F y v)))
                (prod (forall z v, W z -> A z -> F z v = a z v)
                   (prod (forall x, dot (x - fst d) (x - fst d) < snd d -> W x)
                      (forall x, dot (x - fst d) (x - fst d) < snd d -> halfspace n x -> A x))))}}.

  Local Definition ball_set `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R) : vec -> HProp
    := match LEM (merely (BallData a d)) _ with
       | inl _ => near_set (fst d) (snd d / 4)
       | inr _ => fun _ => Build_HProp Empty
       end.

  Local Definition ball_g `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R) : vec -> R
    := match LEM (merely (BallData a d)) _ with
       | inl _ => ball_plateau (fst d) (snd d / 4) (snd d / 2)
       | inr _ => fun _ => 0
       end.

  Local Lemma ball_set_open `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R) : IsOpenVec (ball_set a d).
  Proof.
    unfold ball_set. destruct (LEM (merely (BallData a d)) _) as [_ | _].
    - exact (near_open _ _).
    - intros x e. destruct e.
  Qed.

  Local Lemma ball_g_has `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R) (p : merely (BallData a d))
    : ball_g a d = ball_plateau (fst d) (snd d / 4) (snd d / 2).
  Proof.
    unfold ball_g. destruct (LEM (merely (BallData a d)) _) as [_ | np];
      [reflexivity | destruct (np p)].
  Qed.

  Local Lemma ball_g_hasnot `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R) (np : ~ merely (BallData a d))
    : ball_g a d = fun _ => 0.
  Proof.
    unfold ball_g. destruct (LEM (merely (BallData a d)) _) as [p | _];
      [destruct (np p) | reflexivity].
  Qed.

  Local Lemma ball_lt `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R) (p : merely (BallData a d))
    : snd d / 4 < snd d / 2.
  Proof.
    strip_truncations. pose proof (fst (fst p.2.2)) as q. linarith.
  Qed.

  Local Lemma ball_g_smooth `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R) : IsSmoothOn full (ball_g a d).
  Proof.
    destruct (LEM (merely (BallData a d)) _) as [p | np].
    - rewrite (ball_g_has a d p). exact (ball_plateau_smooth _ _ _ (ball_lt a d p)).
    - rewrite (ball_g_hasnot a d np). exact (issmoothon_const _ isopenvec_full 0).
  Qed.

  Local Lemma ball_g_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R) (y : vec) (u : ball_set a d y)
    : ball_g a d y = 1.
  Proof.
    unfold ball_set in u. destruct (LEM (merely (BallData a d)) _) as [p | _]; [| destruct u].
    rewrite (ball_g_has a d p).
    exact (ball_plateau_one _ _ _ (ball_lt a d p) y (Rlt_le_incl _ _ u)).
  Qed.

  Local Lemma ball_exists `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (a : form n.+1 n) (ha : IsSmoothHalfReading A a) (x : vec) (ax : A x)
    : merely {d : vec * R & ball_set a d x}.
  Proof.
    pose proof (ha x ax) as c0. pose proof (snd oA x ax) as c1. strip_truncations.
    destruct c0 as [W [F [[oW wx] [[fF sF] eF]]]], c1 as [r1 [p1 h1]].
    pose proof (oW x wx) as c2. strip_truncations. destruct c2 as [r2 [p2 h2]].
    set (r := Rmin r1 r2).
    assert (pr : 0 < r) by exact (Rmin_pos _ _ p1 p2).
    assert (b1 : r ≤ r1) by exact (Rmin_l r1 r2). assert (b2 : r ≤ r2) by exact (Rmin_r r1 r2).
    assert (ex : forall y : vec, x + (y - x) = y).
    { intro y. apply path_forall; intro q. change (x q + (y q + - x q) = y q). cring_paths. }
    assert (hW : forall y, dot (y - x) (y - x) < r -> W y).
    { intros y hy. exact (transport (fun z => W z) (ex y) (h2 (y - x) ltac:(linarith))). }
    assert (hV : forall y, dot (y - x) (y - x) < r -> halfspace n y -> A y).
    { intros y hy hs.
      exact (transport (fun z => A z) (ex y)
               (h1 (y - x) ltac:(linarith) (transport (fun z => halfspace n z) (ex y)^ hs))). }
    assert (e : x - x = 0).
    { apply path_forall; intro q. change (x q + - x q = 0). cring_paths. }
    apply tr. exists (x, r). unfold ball_set.
    destruct (LEM (merely (BallData a (x, r))) _) as [_ | np].
    - change (dot (x - x) (x - x) < r / 4). rewrite e, dot_zero_l. linarith.
    - exact (np (tr (W; (F; ((pr, oW), ((fF, sF), (eF, (hW, hV)))))))).
  Qed.

  (** A cut-off with a factor from a ball's plateau reduces to that ball. *)
  Local Lemma stokes_reading_factor `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (a : form n.+1 n) (ha : IsSmoothHalfReading A a) (d : vec * R)
    (hd : BallData a d) (h : vec -> R) (hh : IsSmoothOn full h)
    (hm : IsSmoothHalfReading A
            (fun y v => h y * ball_plateau (fst d) (snd d / 4) (snd d / 2) y * a y v))
    : StokesReading oA _ hm.
  Proof.
    destruct d as [c r], hd as [W [F [[pr oW] [[fF sF] [eF [hW hV]]]]]].
    change (0 < r) in pr.
    assert (sg : IsSmoothOn full (fun y => h y * ball_plateau c (r / 4) (r / 2) y)).
    { exact (issmoothon_mult _ isopenvec_full _ _ hh
               (ball_plateau_smooth c (r / 4) (r / 2) ltac:(linarith))). }
    pose proof (issmoothon_subset _ W (fun _ _ => tt) _ sg) as sgW.
    refine (stokes_reading_ball oA _ hm W oW (fun z v => h z * ball_plateau c (r / 4) (r / 2) z * F z v)
              (isformon_scale W _ F fF) (fun v => issmoothon_mult W oW _ _ sgW (sF v)) _ c (r / 2) r
              ltac:(linarith) hW hV _).
    - intros z v wz az. rewrite (eF z v wz az). reflexivity.
    - intros x v _ hx.
      change (h x * ball_plateau c (r / 4) (r / 2) x * a x v = 0).
      rewrite (ball_plateau_zero c (r / 4) (r / 2) x (Rlt_le_incl _ _ hx)). cring_paths.
  Qed.

  Local Lemma ball_g_one_minus `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : form n.+1 n) (d : vec * R)
    : IsSmoothOn full (fun z => 1 - ball_g a d z).
  Proof.
    refine (issmoothon_ext _ (fun z => 1 + (- 1) * ball_g a d z) _ (fun z _ => _) _).
    - cring_paths.
    - exact (issmoothon_plus _ isopenvec_full _ _ (issmoothon_const _ isopenvec_full 1)
               (issmoothon_mult _ isopenvec_full _ _ (issmoothon_const _ isopenvec_full (- 1))
                  (ball_g_smooth a d))).
  Qed.

  Section Multiples.

    Context (a : form n.+1 n) (C : vec -> HProp) (cC : @IsCompact _ (open_fvec n.+1) C) (sC : subset C A)
      (hz : forall x v, A x -> ~ C x -> a x v = 0).

    (** The statement for every multiple of [a] by [f], whichever proof of smoothness is given. *)
    Local Definition Multiple `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (f : vec -> R) : Type
      := forall hm : IsSmoothHalfReading A (fun y v => f y * a y v),
           (StokesReading oA) (fun y v => f y * a y v) hm.

    Local Lemma multiple_plus `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a)
        (f g : vec -> R) (sf : IsSmoothOn full f) (sg : IsSmoothOn full g)
      (mf : Multiple oA f) (mg : Multiple oA g) : Multiple oA (fun y => f y + g y).
    Proof.
      intro hm.
      pose proof (issmoothhalfreading_scale A f sf a ha) as hb1.
      pose proof (issmoothhalfreading_scale A g sg a ha) as hb2.
      refine (stokes_reading_plus oA C cC sC _ _ _ hb1 hb2 hm _ _ _ (mf hb1) (mg hb2)).
      - intros x v ax nc. rewrite (hz x v ax nc). cring_paths.
      - intros x v ax nc. rewrite (hz x v ax nc). cring_paths.
      - intros y v _. change ((f y + g y) * a y v = f y * a y v + g y * a y v). cring_paths.
    Qed.

    Local Lemma multiple_zero `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) : Multiple oA (fun _ => 0).
    Proof.
      intro hm. refine (stokes_reading_zero oA _ hm _).
      intros x v _. change (0 * a x v = 0). cring_paths.
    Qed.

    Local Lemma multiple_factor `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a)
        (d : vec * R) (h : vec -> R) (hh : IsSmoothOn full h)
      : Multiple oA (fun y => h y * ball_g a d y).
    Proof.
      intro hm.
      destruct (LEM (merely (BallData a d)) _) as [p | np].
      - assert (sm : IsSmoothOn full (fun y => h y * ball_plateau (fst d) (snd d / 4) (snd d / 2) y)).
        { exact (issmoothon_mult _ isopenvec_full _ _ hh
                   (ball_plateau_smooth _ _ _ (ball_lt a d p))). }
        pose proof (issmoothhalfreading_scale A _ sm a ha) as hm'.
        assert (st : StokesReading oA _ hm').
        { exact (@Trunc_rec (-1) _ _ _ (fun q => (stokes_reading_factor oA) a ha d q h hh hm') p). }
        refine (stokes_reading_ext oA C cC sC _ _ hm hm' _ _ st).
        + intros x v ax nc. rewrite (hz x v ax nc). cring_paths.
        + intros y v _. rewrite (ball_g_has a d p). reflexivity.
      - refine (stokes_reading_zero oA _ hm _). intros x v _.
        rewrite (ball_g_hasnot a d np). cring_paths.
    Qed.

    (** [a] is the multiple by [f] where [f] is [1] on [C]. *)
    Local Lemma multiple_final `{lem : ExcludedMiddle} `{ua : Univalence}
        (oA : IsOpenHalf A) (ha : IsSmoothHalfReading A a)
        (f : vec -> R) (sf : IsSmoothOn full f) (mf : Multiple oA f)
      (h1 : forall y, C y -> f y = 1) : StokesReading oA a ha.
    Proof.
      pose proof (issmoothhalfreading_scale A f sf a ha) as hm.
      refine (stokes_reading_ext oA C cC sC a _ ha hm _ _ (mf hm)).
      - intros x v ax nc. rewrite (hz x v ax nc). cring_paths.
      - intros y v ay. destruct (LEM (C y) _) as [ky | ny].
        + rewrite (h1 y ky). cring_paths.
        + rewrite (hz y v ay ny). cring_paths.
    Qed.

  End Multiples.

  Theorem stokes_half_reading `{lem : ExcludedMiddle} `{ua : Univalence}
      (oA : IsOpenHalf A) (a : form n.+1 n) (ha : IsSmoothHalfReading A a)
    (C : vec -> HProp) (cC : @IsCompact _ (open_fvec n.+1) C) (sC : subset C A)
    (hz : forall x v, A x -> ~ C x -> a x v = 0)
    : StokesReading oA a ha.
  Proof.
    assert (cov : covers (ball_set a) C) by exact (fun x kx => (ball_exists oA) a ha x (sC x kx)).
    pose proof (cC (vec * R) (ball_set a) (ball_set_open a) cov) as hl'.
    strip_truncations. destruct hl' as [l hl].
    pose (lab := fun _ : vec * R => tt).
    pose (T := half_sweep lab (ball_g a) (fun _ => 1) l).
    (* The sum over a part of [T], as a multiple of [a]. *)
    pose (S := fun (T' : list (Unit * (vec -> R))) (y : vec) => list_sum (list_map (fun e => snd e y) T')).
    assert (key : forall T' : list (Unit * (vec -> R)), (forall e, InList e T' -> InList e T)
              -> prod (IsSmoothOn full (S T')) (Multiple a oA (S T'))).
    { induction T' as [| e T' IH]; intro sub.
      - exact (issmoothon_const _ isopenvec_full 0, multiple_zero a oA).
      - destruct (IH (fun e' ie => sub e' (inr ie))) as [sT' mT'].
        destruct (half_sweep_term lab (ball_g a) (fun h => IsSmoothOn full h) (fun _ => 1)
                    (issmoothon_const _ isopenvec_full 1)
                    (fun h' j hh => issmoothon_mult _ isopenvec_full _ _ hh (ball_g_one_minus a j))
                    l e (sub e (inl idpath))) as [d [h' [[_ ph'] [_ ee]]]].
        assert (sg : IsSmoothOn full (fun z => h' z * ball_g a d z)).
        { exact (issmoothon_mult _ isopenvec_full _ _ ph' (ball_g_smooth a d)). }
        assert (se : IsSmoothOn full (snd e)) by (rewrite ee; exact sg).
        assert (me : Multiple a oA (snd e))
          by (rewrite ee; exact (multiple_factor a C cC sC hz oA ha d h' ph')).
        exact (issmoothon_plus _ isopenvec_full _ _ se sT',
               multiple_plus a C cC sC hz oA ha (snd e) (S T') se sT' me mT'). }
    destruct (key T (fun _ i => i)) as [sT mT].
    refine (multiple_final a C cC sC hz oA ha (S T) sT mT _).
    intros y ky.
    pose proof (hl y ky) as c. strip_truncations. destruct c as [d [id ud]].
    exact (half_sweep_sum lab (ball_g a) (fun _ => 1) l y d id (ball_g_one a d y ud)).
  Qed.

End StokesReading.
