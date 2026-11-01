(** Piecewise-linear functions of one variable as shallow ReLU
    networks. A sum of neurons [x ↦ c · relu (w x + t)] is piecewise
    linear on every interval, and conversely a function piecewise linear
    on [[a, b]] with knot list [l] equals there a sum of at most
    [length l + 1] neurons plus a constant. The proof removes the knots
    one at a time rather than adding neurons left to right, so the knots
    need not be sorted: at a knot [t] inside [(a, b)] the slopes on
    either side differ by some [c], and [f - c · relu (x - t)] has no
    knot at [t]; with no knot left [f] is affine, one neuron on
    [[a, b]]. A knot outside [(a, b)] is dropped. Since a sum of neurons
    is continuous, the converse shows that the chord identity of
    [IsPwlOn] already forces continuity at the knots. With
    [NetworkPiecewiseLinear.net1_pwl], a one-variable ReLU network of
    any depth equals a shallow one on [[a, b]].

    Original; Bach, *Learning Theory from First Principles* (author's
    PDF of May 26, 2025), section 9.3.1, p. 256, for the statement that
    a continuous piecewise-affine function with [m - 2] kinks is [m]
    neurons, built there left to right.

    Contents:
    1. Sums of neurons
    2. Removing a knot
    3. Representation

    Layer: DeepLearning.
    Dependencies: ReluPiecewiseLinear, NetworkPiecewiseLinear,
    PiecewiseLinear, Feedforward; Reals Axioms, Derived, Ring, Order,
    Inequalities, Parts; Numbers Linarith; Hierarchy List, ListLength,
    Operations, Notations; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength Operations Notations.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Parts.
From Quince.Numbers Require Import Linarith.
From Quince.DeepLearning Require Import Feedforward PiecewiseLinear ReluPiecewiseLinear
  NetworkPiecewiseLinear.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Sums of neurons *)

(** A neuron [((c, w), t)] is [x ↦ c · relu (w x + t)]. *)
Fixpoint relu_sum (ns : list (R * R * R)) (x : R) : R
  := match ns with
     | nil => 0
     | ((c, w), t) :: ns' => c * relu (w * x + t) + relu_sum ns' x
     end.

Example relu_sum_one (c w t x : R)
  : relu_sum (((c, w), t) :: nil) x = c * relu (w * x + t) + 0
  := idpath.

Lemma pwl_ext (f g : R -> R) (a b : R) (l : list R) (e : forall x, f x = g x)
  (hf : IsPwlOn f a b l)
  : IsPwlOn g a b l.
Proof. intros x z y h1 h2 h3 h4 k. rewrite <- !e. exact (hf x z y h1 h2 h3 h4 k). Qed.

Theorem relu_sum_pwl (ns : list (R * R * R)) (a b : R)
  : {l : list R & IsPwlOn (relu_sum ns) a b l}.
Proof.
  induction ns as [|[[c w] t] ns [l IH]].
  - exact (nil; pwl_const 0 a b nil).
  - pose proof (pwl_relu_comp _ a b nil (pwl_affine w t a b nil)) as h.
    exact (_; pwl_plus_app _ _ a b _ l (pwl_scal c _ a b _ h) IH).
Qed.

(** * 2. Removing a knot *)

(** A neuron with its knot at [t]. *)
Lemma pwl_relu_shift (t a b : R) : IsPwlOn (fun x => relu (x - t)) a b (t :: nil).
Proof.
  intros x z y h1 h2 h3 h4 k. unfold relu.
  destruct (Rle_lt_dec y t) as [hyt | hty].
  - rewrite !pos_part_of_nonpos by linarith. ring_paths.
  - destruct (Rle_lt_dec t x) as [htx | hxt].
    + rewrite !pos_part_of_nonneg by linarith. ring_paths.
    + destruct (k t (inl idpath) hxt hty).
Qed.

(** A knot outside [(a, b)] is no knot. *)
Lemma pwl_drop_knot (f : R -> R) (a b t : R) (l : list R) (ht : ((t ≤ a) + (b ≤ t))%type)
  (hf : IsPwlOn f a b (t :: l))
  : IsPwlOn f a b l.
Proof.
  intros x z y h1 h2 h3 h4 k. apply hf; try assumption.
  intros t' [e | ht'] hx hy.
  - destruct e. destruct ht as [ht | ht]; linarith.
  - exact (k t' ht' hx hy).
Qed.

(** The greatest point of [P] below [x], unless every point is at least [x]. *)
Lemma list_max_lt (P : list R) (x : R)
  : ({s : R & InList s P * (s < x) * (forall k, InList k P -> k < x -> k ≤ s)}
     + (forall k, InList k P -> x ≤ k))%type.
Proof.
  induction P as [|p P IH].
  - right. intros k [].
  - destruct (Rle_lt_dec x p) as [hp | hp].
    + destruct IH as [[s [[hs hsx] hmax]] | hall].
      * left. refine (s; ((inr hs, hsx), _)). intros k [e | hk] hkx.
        -- destruct e. destruct (Rlt_not_le _ _ hkx hp).
        -- exact (hmax k hk hkx).
      * right. intros k [e | hk].
        -- destruct e. exact hp.
        -- exact (hall k hk).
    + left. destruct IH as [[s [[hs hsx] hmax]] | hall].
      * destruct (Rle_lt_dec p s) as [hps | hsp].
        -- refine (s; ((inr hs, hsx), _)). intros k [e | hk] hkx.
           ++ destruct e. exact hps.
           ++ exact (hmax k hk hkx).
        -- refine (p; ((inl idpath, hp), _)). intros k [e | hk] hkx.
           ++ destruct e. exact (Rle_refl _).
           ++ exact (Rle_trans _ _ _ (hmax k hk hkx) (Rlt_le_incl _ _ hsp)).
      * refine (p; ((inl idpath, hp), _)). intros k [e | hk] hkx.
        -- destruct e. exact (Rle_refl _).
        -- destruct (Rlt_not_le _ _ hkx (hall k hk)).
Qed.

(** The least point of [P] above [y], unless every point is at most [y]. *)
Lemma list_min_gt (P : list R) (y : R)
  : ({u : R & InList u P * (y < u) * (forall k, InList k P -> y < k -> u ≤ k)}
     + (forall k, InList k P -> k ≤ y))%type.
Proof.
  induction P as [|p P IH].
  - right. intros k [].
  - destruct (Rle_lt_dec p y) as [hp | hp].
    + destruct IH as [[u [[hu hyu] hmin]] | hall].
      * left. refine (u; ((inr hu, hyu), _)). intros k [e | hk] hyk.
        -- destruct e. destruct (Rlt_not_le _ _ hyk hp).
        -- exact (hmin k hk hyk).
      * right. intros k [e | hk].
        -- destruct e. exact hp.
        -- exact (hall k hk).
    + left. destruct IH as [[u [[hu hyu] hmin]] | hall].
      * destruct (Rle_lt_dec u p) as [hup | hpu].
        -- refine (u; ((inr hu, hyu), _)). intros k [e | hk] hyk.
           ++ destruct e. exact hup.
           ++ exact (hmin k hk hyk).
        -- refine (p; ((inl idpath, hp), _)). intros k [e | hk] hyk.
           ++ destruct e. exact (Rle_refl _).
           ++ exact (Rle_trans _ _ _ (Rlt_le_incl _ _ hpu) (hmin k hk hyk)).
      * refine (p; ((inl idpath, hp), _)). intros k [e | hk] hyk.
        -- destruct e. exact (Rle_refl _).
        -- destruct (Rlt_not_le _ _ hyk (hall k hk)).
Qed.

(** The chord identity on [[p, q]] solved for the middle value, from
    either end. *)
Lemma chord_solve (p q w fp fq fw : R) (h : p < q)
  (e : (q - p) * fw = (q - w) * fp + (w - p) * fq)
  : fw = fq + (fq - fp) / (q - p) * (w - q).
Proof.
  assert (hn : 0 < q - p) by linarith.
  transitivity (/ (q - p) * ((q - p) * fw)).
  { field_paths. exact (Rlt_Req_neq' _ hn). }
  rewrite e. field_paths. exact (Rlt_Req_neq' _ hn).
Qed.

Lemma chord_solve_l (p q w fp fq fw : R) (h : p < q)
  (e : (q - p) * fw = (q - w) * fp + (w - p) * fq)
  : fw = fp + (fq - fp) / (q - p) * (w - p).
Proof.
  assert (hn : 0 < q - p) by linarith.
  transitivity (/ (q - p) * ((q - p) * fw)).
  { field_paths. exact (Rlt_Req_neq' _ hn). }
  rewrite e. field_paths. exact (Rlt_Req_neq' _ hn).
Qed.

Theorem pwl_remove_knot (f : R -> R) (a b t : R) (l : list R) (ha : a < t) (hb : t < b)
  (hf : IsPwlOn f a b (t :: l))
  : {c : R & IsPwlOn (fun x => f x - c * relu (x - t)) a b l}.
Proof.
  (* The nearest points [s < t < u] of the list on either side of [t]. *)
  destruct (list_max_lt (a :: l) t) as [[s [[hs hst] hmax]] | hall];
    [| destruct (Rlt_not_le _ _ ha (hall a (inl idpath)))].
  destruct (list_min_gt (b :: l) t) as [[u [[hu htu] hmin]] | hall];
    [| destruct (Rlt_not_le _ _ hb (hall b (inl idpath)))].
  pose proof (hmax a (inl idpath) ha) as has.
  pose proof (hmin b (inl idpath) hb) as hub.
  set (m1 := (f t - f s) / (t - s)).
  set (m2 := (f u - f t) / (u - t)).
  exists (m2 - m1).
  assert (left : forall w, s ≤ w -> w ≤ t -> f w = f t + m1 * (w - t)).
  { intros w h1 h2. apply (chord_solve s t w); [exact hst|].
    apply hf; try assumption; try linarith.
    intros k [e | hk] k1 k2.
    - destruct e. linarith.
    - pose proof (hmax k (inr hk) k2). linarith. }
  assert (right : forall w, t ≤ w -> w ≤ u -> f w = f t + m2 * (w - t)).
  { intros w h1 h2. apply (chord_solve_l t u w); [exact htu|].
    apply hf; try assumption; try linarith.
    intros k [e | hk] k1 k2.
    - destruct e. linarith.
    - pose proof (hmin k (inr hk) k1). linarith. }
  (* With the neuron removed, [f] is one affine map on [[s, u]]. *)
  assert (gaff : forall w, s ≤ w -> w ≤ u
                 -> f w - (m2 - m1) * relu (w - t) = f t + m1 * (w - t)).
  { intros w h1 h2. unfold relu. destruct (Rle_lt_dec w t) as [hwt | htw].
    - rewrite (left w h1 hwt), (pos_part_of_nonpos (w - t)) by linarith. ring_paths.
    - rewrite (right w (Rlt_le_incl _ _ htw) h2), (pos_part_of_nonneg (w - t)) by linarith.
      ring_paths. }
  assert (G : IsPwlOn (fun x => f x - (m2 - m1) * relu (x - t)) a b
                ((t :: l) ++ (t :: nil))).
  { refine (pwl_ext _ _ a b _ _ (pwl_plus_app _ _ a b _ _ hf
      (pwl_scal (- (m2 - m1)) _ a b _ (pwl_relu_shift t a b)))).
    intro x. ring_paths. }
  intros x z y h1 h2 h3 h4 k.
  assert (side : ((y ≤ t) + (t ≤ x))%type -> knot_free ((t :: l) ++ (t :: nil)) x y).
  { intros ht k' hk' k1 k2.
    destruct ((equiv_inlist_app _ _ k')^-1 hk') as [[e | hl] | [e | []]].
    - destruct e. destruct ht; linarith.
    - exact (k k' hl k1 k2).
    - destruct e. destruct ht; linarith. }
  destruct (Rle_lt_dec y t) as [hyt | hty].
  { exact (G x z y h1 h2 h3 h4 (side (inl hyt))). }
  destruct (Rle_lt_dec t x) as [htx | hxt].
  { exact (G x z y h1 h2 h3 h4 (side (inr htx))). }
  (* [t] strictly inside [(x, y)]: then [[x, y]] lies in [[s, u]]. *)
  assert (hsx : s ≤ x).
  { destruct hs as [e | hs].
    - destruct e. exact h1.
    - destruct (Rle_lt_dec s x) as [h | h]; [exact h|].
      destruct (k s hs h ltac:(linarith)). }
  assert (hyu : y ≤ u).
  { destruct hu as [e | hu].
    - destruct e. exact h4.
    - destruct (Rle_lt_dec y u) as [h | h]; [exact h|].
      destruct (k u hu ltac:(linarith) h). }
  rewrite (gaff x hsx ltac:(linarith)), (gaff z ltac:(linarith) ltac:(linarith)),
    (gaff y ltac:(linarith) hyu).
  ring_paths.
Qed.

(** * 3. Representation *)

Lemma pwl_nil_affine (f : R -> R) (a b : R) (hab : a < b) (hf : IsPwlOn f a b nil)
  : {c : R & {d : R & forall x, a ≤ x -> x ≤ b -> f x = c * x + d}}.
Proof.
  exists ((f b - f a) / (b - a)), (f b - (f b - f a) / (b - a) * b).
  intros x h1 h2.
  rewrite (chord_solve a b x (f a) (f b) (f x) hab
             (hf a x b (Rle_refl a) h1 h2 (Rle_refl b) (knot_free_nil a b))).
  ring_paths.
Qed.

Theorem pwl_relu_represent (f : R -> R) (a b : R) (hab : a < b) (l : list R)
  (hf : IsPwlOn f a b l)
  : {ns : list (R * R * R) & {d : R & prod (length ns <= S (length l))%nat
      (forall x, a ≤ x -> x ≤ b -> f x = relu_sum ns x + d)}}.
Proof.
  revert f hf. induction l as [|t l IH]; intros f hf.
  - destruct (pwl_nil_affine f a b hab hf) as [c [d e]].
    exists (((c, 1), - a) :: nil), (c * a + d). split; [exact _|].
    intros x h1 h2. rewrite (e x h1 h2). cbn. unfold relu.
    rewrite (pos_part_of_nonneg (1 * x + - a)) by linarith. ring_paths.
  - assert (drop : ((t ≤ a) + (b ≤ t))%type -> {ns : list (R * R * R) & {d : R &
        prod (length ns <= S (length (t :: l)))%nat
        (forall x, a ≤ x -> x ≤ b -> f x = relu_sum ns x + d)}}).
    { intro ht. destruct (IH f (pwl_drop_knot f a b t l ht hf)) as [ns [d [hl e]]].
      exact (ns; (d; (leq_succ_r hl, e))). }
    destruct (Rle_lt_dec t a) as [hta | hat]; [exact (drop (inl hta))|].
    destruct (Rle_lt_dec b t) as [hbt | htb]; [exact (drop (inr hbt))|].
    destruct (pwl_remove_knot f a b t l hat htb hf) as [c hg].
    destruct (IH _ hg) as [ns [d [hl e]]].
    exists (((c, 1), - t) :: ns), d. split; [exact (leq_succ hl)|].
    intros x h1 h2. cbn.
    assert (q : 1 * x - t = x - t) by ring_paths. rewrite q.
    transitivity (c * relu (x - t) + (f x - c * relu (x - t))). { ring_paths. }
    rewrite (e x h1 h2). ring_paths.
Qed.

(** A one-variable ReLU network of any depth equals a shallow one on
    [[a, b]]. *)
Corollary net1_shallow (N : ffnet 1 1) (a b : R) (hab : a < b)
  : {ns : list (R * R * R) & {d : R &
      forall x, a ≤ x -> x ≤ b -> net1 N x = relu_sum ns x + d}}.
Proof.
  destruct (net1_pwl N a b) as [l hl].
  destruct (pwl_relu_represent (net1 N) a b hab l hl) as [ns [d [_ e]]].
  exact (ns; (d; e)).
Qed.
