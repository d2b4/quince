(** Increments bounded by bounds on the derivative, without excluded
    middle. If [F] has derivative [f x] at every [x] of [[u, c]] and
    [m ≤ f] there, then [m (c - u) ≤ F c - F u]; if [f ≤ M], then
    [F c - F u ≤ M (c - u)]. No continuity of [f] is assumed.

    The proof is a continuous induction. For [ε > 0], let [b] be the
    least upper bound of the [t] in [[u, c]] below which every [s]
    satisfies [(m - ε) (s - u) ≤ F s - F u]. Every [s < b] satisfies
    it, since a failing [s] would bound the set; near [b] the
    derivative gives the inequality on both sides of [b], so [b]
    satisfies it and, unless [b = c], so do points beyond [b], which
    contradicts its choice. Letting [ε] go to [0] gives the bound. The
    least upper bound is the completeness axiom of Reals/Completeness,
    and the case splits are [Rle_lt_dec] and the definition of [≤] on
    the axiomatic reals as [<] or [=]; the induction is that of
    Differential/MeanValueCurve, on the line. Analysis/FTC proved the
    same two statements under [ExcludedMiddle], through the mean value
    theorem, until known defect S14-8 (2026-11-11) moved them here.

    Original.

    Contents:
    1. The increment near a point
    2. Continuous induction
    3. The bounds
    4. Example

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities MinMax Abs Dist Completeness.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Sequences Derivatives.
Local Open Scope hierarchy_scope.

(** * 1. The increment near a point *)

(** Near [x], on either side, the increment of [F] is at least
    [(l - ε)] times the distance. *)
Lemma deriv_increment_near `{lem : ExcludedMiddle} `{ua : Univalence}
    (F : R -> R) (x l eps : R) (pe : 0 < eps)
  (hd : derivable_pt_lim F x l)
  : merely {d : R & prod (0 < d)
      (prod (forall s, x < s -> s - x < d -> (l - eps) * (s - x) ≤ F s - F x)
            (forall s, s < x -> x - s < d -> (l - eps) * (x - s) ≤ F x - F s))}.
Proof.
  refine (Trunc_functor (-1) _ (hd eps pe)). intros [d [pd hr]].
  assert (err : forall k, k <> 0 -> Rabs k < d
                -> Rabs (F (x + k) - F x - l * k) ≤ eps * Rabs k).
  { intros k nk hk.
    assert (e0 : k - 0 = k) by cring_paths.
    pose proof (hr k nk ltac:(unfold Rdist; rewrite e0; exact hk)) as q.
    unfold Rdist in q.
    rewrite <- (quotient_error F x l k nk).
    exact (Rmult_le_compat_r _ _ _ (Rabs_pos k) (Rlt_le_incl _ _ q)). }
  refine (d; (pd, (fun s xs sd => _, fun s sx sd => _))).
  - assert (ks : x + (s - x) = s) by cring_paths.
    assert (ka : Rabs (s - x) = s - x) by (apply Rabs_pos_eq; linarith).
    assert (nz : s - x <> 0) by (intro z; linarith).
    pose proof (err (s - x) nz ltac:(rewrite ka; exact sd)) as b.
    rewrite ks, ka in b.
    pose proof (Rle_abs (- (F s - F x - l * (s - x)))) as a.
    rewrite Rabs_Ropp in a.
    assert (k : (l - eps) * (s - x) = l * (s - x) - eps * (s - x)) by cring_paths.
    rewrite k. linarith.
  - assert (ks : x + (s - x) = s) by cring_paths.
    assert (ka : Rabs (s - x) = x - s)
      by (rewrite Rabs_minus_sym; apply Rabs_pos_eq; linarith).
    assert (nz : s - x <> 0) by (intro z; linarith).
    pose proof (err (s - x) nz ltac:(rewrite ka; exact sd)) as b.
    rewrite ks, ka in b.
    pose proof (Rle_abs (F s - F x - l * (s - x))) as a.
    assert (k : (l - eps) * (x - s) = - (l * (s - x)) - eps * (x - s)) by cring_paths.
    rewrite k. linarith.
Qed.

(** * 2. Continuous induction *)

Section Induction.

  Context (F f : R -> R) (u c m : R) (uc : u ≤ c) (hm : forall y, u ≤ y -> y ≤ c -> m ≤ f y) (eps : R)
    (pe : 0 < eps).

  Let P (t : R) : Type := (m - eps) * (t - u) ≤ F t - F u.

  Let S (t : R) : HProp
    := Build_HProp (merely (prod (prod (u ≤ t) (t ≤ c)) (forall s, u ≤ s -> s ≤ t -> P s))).

  Lemma increment_start `{ua : Univalence} (s : R) (s0 : u ≤ s) (s1 : s ≤ u) : P s.
  Proof.
    unfold P. rewrite (Rle_antisym _ _ s1 s0).
    assert (e : (m - eps) * (u - u) = F u - F u) by cring_paths.
    rewrite e. exact (Rle_refl _).
  Qed.

  (** A failure at [s] would make [s] an upper bound of [S]. *)
  Lemma increment_below_lub `{lem : ExcludedMiddle} `{ua : Univalence}
      (b : R) (hb : is_lub S b) (s : R) (s0 : u ≤ s) (sb : s < b)
    : P s.
  Proof.
    destruct (Rle_lt_dec ((m - eps) * (s - u)) (F s - F u)) as [ok | bad]; [exact ok |].
    apply Empty_rec.
    assert (ub : is_upper_bound S s).
    { intros t ht. refine (Trunc_rec _ ht). intros [[t0 t1] hP].
      destruct (Rle_lt_dec t s) as [ts | st]; [exact ts |].
      pose proof (hP s s0 (Rlt_le_incl _ _ st)) as q. unfold P in q.
      apply Empty_rec. linarith. }
    pose proof (snd hb s ub). linarith.
  Qed.

  Lemma increment_ge_eps `{lem : ExcludedMiddle} `{ua : Univalence}
      (hF : forall x, u ≤ x -> x ≤ c -> derivable_pt_lim F x (f x)) : P c.
  Proof.
    assert (Su : S u).
    { exact (tr ((Rle_refl _, uc), fun s s0 s1 => increment_start s s0 s1)). }
    assert (bd : bound S).
    { refine (tr (c; fun t ht => _)). refine (Trunc_rec _ ht). intros [[_ t1] _]. exact t1. }
    destruct (completeness S bd (tr (exist (fun x => S x) u Su))) as [b hb].
    pose proof (fst hb u Su) as b0.
    assert (b1 : b ≤ c).
    { refine (snd hb c _). intros t ht. refine (Trunc_rec _ ht). intros [[_ t1] _].
      exact t1. }
    pose proof (hm b b0 b1) as mb.
    refine (Trunc_rec _ (deriv_increment_near F b (f b) eps pe (hF b b0 b1))).
    intros [d [pd [right left]]].
    (** [b] itself, from a point [b - h] below it. *)
    assert (Pb : P b).
    { destruct (Rle_lt_dec b u) as [bn | bp]; [exact (increment_start b b0 bn) |].
      assert (bu : 0 < b - u) by linarith.
      pose proof (Rmin_pos _ _ pd bu) as pmin.
      set (h := Rmin d (b - u) / 2).
      assert (h0 : 0 < h) by (unfold h; linarith).
      assert (hdc : h < Rmin d (b - u)) by (unfold h; linarith).
      pose proof (Rlt_le_trans _ _ _ hdc (Rmin_l _ _)) as hd1.
      pose proof (Rlt_le_trans _ _ _ hdc (Rmin_r _ _)) as hc1.
      pose proof (increment_below_lub b hb (b - h) ltac:(linarith) ltac:(linarith)) as Ps.
      pose proof (left (b - h) ltac:(linarith) ltac:(linarith)) as inc.
      assert (e : b - (b - h) = h) by cring_paths. rewrite e in inc.
      pose proof (Rmult_le_compat_r _ _ _ (Rlt_le_incl _ _ h0)
                    (Rplus_le_compat_r _ _ (- eps) mb)) as q.
      unfold P in Ps |- *.
      assert (k : (m - eps) * (b - u) = (m - eps) * (b - h - u) + (m - eps) * h)
        by cring_paths.
      rewrite k. linarith. }
    (** Every point up to [b + d]. *)
    assert (fwd : forall s, u ≤ s -> s < b + d -> P s).
    { intros s s0 sd.
      destruct (Rle_lt_dec b s) as [bs | sb]; [| exact (increment_below_lub b hb s s0 sb)].
      destruct bs as [lt | eq]; [| exact (transport P eq Pb)].
      change (b < s) in lt.
      pose proof (right s lt ltac:(linarith)) as inc.
      assert (sb0 : 0 ≤ s - b) by (apply Rlt_le_incl; linarith).
      pose proof (Rmult_le_compat_r _ _ _ sb0 (Rplus_le_compat_r _ _ (- eps) mb)) as q.
      unfold P in Pb |- *.
      assert (k : (m - eps) * (s - u) = (m - eps) * (b - u) + (m - eps) * (s - b))
        by cring_paths.
      rewrite k. linarith. }
    destruct (Rle_lt_dec (b + d) c) as [far | near]; [| exact (fwd c ltac:(linarith) near)].
    apply Empty_rec.
    assert (Sd : S (b + d / 2)).
    { refine (tr ((_, _), fun s s0 s1 => fwd s s0 _)); linarith. }
    pose proof (fst hb _ Sd). linarith.
  Qed.

End Induction.

(** * 3. The bounds *)

Lemma increment_ge_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (F f : R -> R) (u c m : R) (uc : u ≤ c)
  (hF : forall x, u ≤ x -> x ≤ c -> derivable_pt_lim F x (f x))
  (hm : forall y, u ≤ y -> y ≤ c -> m ≤ f y)
  : m * (c - u) ≤ F c - F u.
Proof.
  assert (z : m * (c - u) - (F c - F u) ≤ 0).
  { apply Rle_0_epsilon. intros e pe.
    assert (cu : 0 ≤ c - u) by linarith.
    assert (y0 : 0 < c - u + 1) by linarith.
    assert (yn : c - u + 1 <> 0) by (intro w; linarith).
    pose proof (Rdiv_pos e (c - u + 1) pe y0) as pe'.
    pose proof (increment_ge_eps F f u c m uc hm (e / (c - u + 1)) pe' hF) as h.
    cbn beta in h.
    assert (ey : e / (c - u + 1) * (c - u + 1) = e).
    { transitivity (e * ((c - u + 1) / (c - u + 1))); [cring_paths |].
      rewrite (Rinv_l _ yn). cring_paths. }
    assert (k : (m - e / (c - u + 1)) * (c - u)
                = m * (c - u) - e / (c - u + 1) * (c - u + 1) + e / (c - u + 1))
      by cring_paths.
    rewrite k, ey in h. linarith. }
  linarith.
Qed.

Lemma increment_le_const `{lem : ExcludedMiddle} `{ua : Univalence}
    (F f : R -> R) (u c M : R) (uc : u ≤ c)
  (hF : forall x, u ≤ x -> x ≤ c -> derivable_pt_lim F x (f x))
  (hM : forall y, u ≤ y -> y ≤ c -> f y ≤ M)
  : F c - F u ≤ M * (c - u).
Proof.
  pose proof (increment_ge_const (fun x => - F x) (fun x => - f x) u c (- M) uc
                (fun x h1 h2 => derivable_pt_lim_opp F x _ (hF x h1 h2))
                (fun y h1 h2 => Ropp_le_contravar _ _ (hM y h1 h2))) as h.
  pose proof (Ropp_le_contravar _ _ h) as h'.
  refine (Rle_rewrite_l _ (Rle_rewrite_r _ h')); cring_paths.
Qed.

(** * 4. Example *)

(** The square has derivative [x + x], at most [c + c] on [[0, c]],
    so [c c - 0 0 ≤ (c + c) (c - 0)]. *)
Example increment_le_square `{lem : ExcludedMiddle} `{ua : Univalence} (c : R) (c0 : 0 ≤ c)
  : c * c - 0 * 0 ≤ (c + c) * (c - 0).
Proof.
  refine (increment_le_const (fun x => x * x) (fun x => 1 * x + x * 1) 0 c (c + c) c0
            (fun x _ _ => derivable_pt_lim_mult _ _ x 1 1
                            (derivable_pt_lim_id x) (derivable_pt_lim_id x))
            (fun y _ yc => _)).
  assert (k : 1 * y + y * 1 = y + y) by cring_paths.
  rewrite k. linarith.
Qed.
