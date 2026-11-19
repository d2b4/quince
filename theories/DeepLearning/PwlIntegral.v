(** Piecewise-linear functions are Riemann integrable. With no knot
    inside, a function piecewise linear on [[a, b]] is affine there, so
    Lipschitz ([affine_integrable]); otherwise split at a knot inside
    and drop the others ([pwl_integrable]). No excluded middle is used.
    [|f|] is piecewise linear when [f] is, as [2 relu f - f]
    ([pwl_abs]), and so is every iterate [Δᵏ] of the triangle map
    ([tri_iter_pwl]).

    Original, written for the [L¹] form of depth separation
    (DeepLearning/DepthSeparationL1), whose integrand these make
    integrable.

    Contents:
    1. Integrability
    2. Closure under [|·|], and [Δᵏ]

    Layer: DeepLearning.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics.
From Quince.Hierarchy Require Import List Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Positivity Derived Order Inequalities Abs AbsTriangle Dist Parts.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Integral IntegralAdditive LipschitzIntegrable.
From Quince.DeepLearning Require Import Feedforward PiecewiseLinear ReluPiecewiseLinear
  ReluRepresent Triangle.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Integrability *)

Lemma knot_free_cons `{lem : ExcludedMiddle} `{ua : Univalence}
  (t : R) (l : list R) (x y : R) (h : ((t ≤ x) + (y ≤ t))%type)
  (hl : knot_free l x y) : knot_free (t :: l) x y.
Proof.
  intros u [e | hu] hxu huy; [destruct e | exact (hl u hu hxu huy)].
  destruct h as [h | h]; linarith.
Qed.

(** With no knots, [f] is affine on [[a, b]], so Lipschitz. *)
Lemma affine_integrable `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (hab : a ≤ b) (hf : IsPwlOn f a b nil)
  : Riemann_integrable f a b.
Proof.
  destruct (Rle_lt_dec b a) as [hba | hab'].
  - refine (lipschitz_integrable f a b 0 hab (Rle_refl 0) _).
    intros y z h1 h2 h3 h4.
    assert (e : y = z) by (apply Rle_antisym; linarith). destruct e.
    unfold Rdist. assert (e : f y - f y = 0) by cring_paths. rewrite e.
    rewrite (Rabs_pos_eq 0 (Rle_refl 0)). apply Rle_of_eq. cring_paths.
  - set (c := (f b - f a) / (b - a)).
    refine (lipschitz_integrable f a b (Rabs c) hab (Rabs_pos c) _).
    intros y z h1 h2 h3 h4.
    pose proof (hf a y b (Rle_refl a) h1 h2 (Rle_refl b) (knot_free_nil a b)) as ey.
    pose proof (hf a z b (Rle_refl a) h3 h4 (Rle_refl b) (knot_free_nil a b)) as ez.
    assert (e : f y - f z = c * (y - z)).
    { assert (hpos : 0 < b - a) by linarith.
      transitivity (((b - a) * f y - (b - a) * f z) / (b - a));
        [cfield_paths; exact (Rlt_neq _ hpos)|].
      rewrite ey, ez. unfold c. cfield_paths. repeat split; positivity. }
    unfold Rdist. rewrite e, (Rabs_mult c (y - z)). exact (Rle_refl _).
Qed.

(** A function piecewise linear on [[a, b]] is Riemann integrable there:
    split at each knot strictly inside, and drop the others. No
    excluded middle is used. *)
Theorem pwl_integrable `{lem : ExcludedMiddle} `{ua : Univalence} (f : R -> R) (l : list R)
  : forall (a b : R), a ≤ b -> IsPwlOn f a b l -> Riemann_integrable f a b.
Proof.
  induction l as [|t l IH]; intros a b hab hf; [exact (affine_integrable f a b hab hf)|].
  destruct (Rle_lt_dec t a) as [hta | hat].
  { apply (IH a b hab). intros x z y h1 h2 h3 h4 k.
    exact (hf x z y h1 h2 h3 h4 (knot_free_cons t l x y (inl (Rle_trans _ _ _ hta h1)) k)). }
  destruct (Rle_lt_dec b t) as [hbt | htb].
  { apply (IH a b hab). intros x z y h1 h2 h3 h4 k.
    exact (hf x z y h1 h2 h3 h4 (knot_free_cons t l x y (inr (Rle_trans _ _ _ h4 hbt)) k)). }
  apply (Riemann_integrable_concat f a t b).
  - apply (IH a t (Rlt_le_incl _ _ hat)). intros x z y h1 h2 h3 h4 k.
    refine (hf x z y h1 h2 h3 (Rle_trans _ _ _ h4 (Rlt_le_incl _ _ htb)) _).
    exact (knot_free_cons t l x y (inr h4) k).
  - apply (IH t b (Rlt_le_incl _ _ htb)). intros x z y h1 h2 h3 h4 k.
    refine (hf x z y (Rle_trans _ _ _ (Rlt_le_incl _ _ hat) h1) h2 h3 h4 _).
    exact (knot_free_cons t l x y (inl h1) k).
Qed.

(** * 2. Closure under [|·|], and [Δᵏ] *)

Lemma pwl_relu_sub `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (c a b : R) (l : list R) (hf : IsPwlOn f a b l)
  : {l' : list R & IsPwlOn (fun x => relu (f x - c)) a b l'}.
Proof.
  refine (_; pwl_relu_comp (fun x => f x - c) a b l _).
  refine (pwl_ext (fun x => f x + (0 * x + - c)) _ a b l (fun x => _) _); [cring_paths|].
  exact (pwl_plus _ _ a b l hf (pwl_affine 0 (- c) a b l)).
Qed.

(** [Δᵏ] is piecewise linear on every interval. *)
Lemma tri_iter_pwl `{lem : ExcludedMiddle} `{ua : Univalence}
  (k : nat) (a b : R) : {l : list R & IsPwlOn (tri_iter k) a b l}.
Proof.
  induction k as [|k [l hl]]; [exact (nil; pwl_id a b nil)|].
  destruct (pwl_relu_sub _ 0 a b l hl) as [l1 h1].
  destruct (pwl_relu_sub _ (/ 2) a b l hl) as [l2 h2].
  destruct (pwl_relu_sub _ 1 a b l hl) as [l3 h3].
  refine (_; pwl_ext (fun x => 2 * relu (tri_iter k x - 0) + (- (2 * 2) * relu (tri_iter k x - / 2)
                                 + 2 * relu (tri_iter k x - 1))) _ a b _ (fun x => _)
             (pwl_plus_app _ _ a b _ _ (pwl_scal 2 _ a b l1 h1)
                (pwl_plus_app _ _ a b _ _ (pwl_scal _ _ a b l2 h2) (pwl_scal 2 _ a b l3 h3)))).
  change (tri_iter (S k) x) with (tri_map (tri_iter k x)). unfold tri_map.
  assert (e : tri_iter k x - 0 = tri_iter k x) by cring_paths. rewrite e. cring_paths.
Qed.

Lemma Rabs_relu `{lem : ExcludedMiddle} `{ua : Univalence} (u : R) : Rabs u = 2 * relu u - u.
Proof.
  change (relu u) with (pos_part u). rewrite pos_part_neg_part, neg_part_half.
  cfield_paths. repeat split; positivity.
Qed.

(** [|f| = 2 relu f - f]. *)
Lemma pwl_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (a b : R) (l : list R) (hf : IsPwlOn f a b l)
  : {l' : list R & IsPwlOn (fun x => Rabs (f x)) a b l'}.
Proof.
  destruct (pwl_relu_sub f 0 a b l hf) as [l1 h1].
  refine (_; pwl_ext (fun x => 2 * relu (f x - 0) + (-1) * f x) _ a b _ (fun x => _)
             (pwl_plus_app _ _ a b _ _ (pwl_scal 2 _ a b l1 h1) (pwl_scal (-1) f a b l hf))).
  rewrite Rabs_relu. assert (e : f x - 0 = f x) by cring_paths. rewrite e. cring_paths.
Qed.
