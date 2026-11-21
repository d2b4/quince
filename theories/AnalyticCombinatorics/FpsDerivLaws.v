(** The laws of the formal derivative of formal power series, as
    equations of series under [Funext]. Leibniz's rule
    [(f g)' = f' g + f g'] ([fps_deriv_mult]) goes by induction on the
    index with both factors quantified: [f = f_0 + z · tail f] gives
    [(f g)' = f_0 g' + tail f · g + z · (tail f · g)'] and
    [f' g + f g' = f_0 g' + tail f · g + z · ((tail f)' g + tail f · g')],
    and [[zⁿ] (z · X)] reads [X] only at [n − 1]. So
    [(f^(k+1))' = (k + 1) f^k f'] ([fps_deriv_npow]), and [f g = 1]
    gives [g' = − f' g g] ([fps_deriv_inv]). The chain rule
    [(f ∘ g)' = (f' ∘ g) · g'] for [g_0 = 0] ([fps_deriv_comp]) goes
    through truncations: [(Σ_(k≤N+1) f_k g^k)' = (Σ_(k≤N) f'_k g^k) · g']
    for every [g] ([fps_deriv_comp_trunc]), and both sides agree with the
    truncations up to [N].

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, p. 731, third and
    fourth paragraphs (derivatives defined formally; "the usual
    functional properties of analysis extend to formal power series";
    rendered 2026-11-17), and docs/hints/30-analytic-combinatorics.md,
    Formal power series, lemmas 17–19. The laws are the hint's; the
    book states none of them.

    Contents:
    1. The coefficient laws as equations of series
    2. Leibniz's rule, powers and inverses
    3. The chain rule
    4. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power RangeSum
  OrderedRing CRingTactic.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import RingHom.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries FpsRing FpsCompose
  FpsDeriv.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

Section Laws.

  Context {R : Type} `{IsCommutativeRing R} `{Funext}.

  Local Notation c := fps_coef.

  (** * 1. The coefficient laws as equations of series *)

  Lemma fps_deriv_plus (f g : fps R) : fps_deriv (f + g) = fps_deriv f + fps_deriv g.
  Proof. exact (fps_path _ _ (fps_deriv_plus_coef f g)). Qed.

  Lemma fps_deriv_neg (f : fps R) : fps_deriv (- f) = - fps_deriv f.
  Proof. exact (fps_path _ _ (fps_deriv_neg_coef f)). Qed.

  Lemma fps_deriv_scale (a : R) (f : fps R)
    : fps_deriv (fps_scale a f) = fps_scale a (fps_deriv f).
  Proof. exact (fps_path _ _ (fps_deriv_scale_coef a f)). Qed.

  Lemma fps_deriv_const (a : R) : fps_deriv (fps_const a) = 0.
  Proof. exact (fps_path (fps_deriv (fps_const a)) 0 (fps_deriv_const_coef a)). Qed.

  Lemma fps_deriv_zero : fps_deriv (0 : fps R) = 0.
  Proof. exact (fps_path (fps_deriv 0) 0 fps_deriv_zero_coef). Qed.

  Lemma fps_deriv_one : fps_deriv (1 : fps R) = 0.
  Proof. exact (fps_deriv_const one). Qed.

  Lemma fps_deriv_var : fps_deriv (fps_var : fps R) = 1.
  Proof. exact (fps_path _ _ fps_deriv_var_coef). Qed.

  (** [(z · f)' = f + z · f']. *)
  Lemma fps_deriv_shift (f : fps R)
    : fps_deriv (fps_var * f) = f + fps_var * fps_deriv f.
  Proof.
    rewrite !fps_var_mult. exact (fps_path _ _ (fps_deriv_shift_coef f)).
  Qed.

  (** [f' = tail f + z · (tail f)']. *)
  Lemma fps_deriv_head_tail (f : fps R)
    : fps_deriv f = fps_tail f + fps_var * fps_deriv (fps_tail f).
  Proof.
    rewrite fps_var_mult. exact (fps_path _ _ (fps_deriv_head_tail_coef f)).
  Qed.

  Lemma fps_deriv_const_mult (a : R) (f : fps R)
    : fps_deriv (fps_const a * f) = fps_const a * fps_deriv f.
  Proof. rewrite !fps_const_mult_scale. exact (fps_deriv_scale a f). Qed.

  Lemma fps_deriv_sum_range (F : nat -> fps R) (m : nat)
    : fps_deriv (sum_range F m) = sum_range (fun i => fps_deriv (F i)) m.
  Proof. exact (fps_path _ _ (fps_deriv_sum_range_coef F m)). Qed.

  (** * 2. Leibniz's rule, powers and inverses *)

  Lemma fps_deriv_mult_step_l (f g : fps R)
    : fps_deriv (f * g)
      = fps_const (c f 0) * fps_deriv g + fps_tail f * g
        + fps_var * fps_deriv (fps_tail f * g).
  Proof.
    refine (ap (fun X => fps_deriv (X * g)) (fps_head_tail f) @ _).
    set (a := fps_const (c f 0)). set (t := fps_tail f).
    assert (e : (a + fps_var * t) * g = a * g + fps_var * (t * g)) by cring_paths.
    rewrite e, fps_deriv_plus, fps_deriv_shift. unfold a. rewrite fps_deriv_const_mult.
    set (u := fps_const (c f 0) * fps_deriv g). set (v := fps_deriv (t * g)).
    cring_paths.
  Qed.

  Lemma fps_deriv_mult_step_r (f g : fps R)
    : fps_deriv f * g + f * fps_deriv g
      = fps_const (c f 0) * fps_deriv g + fps_tail f * g
        + fps_var * (fps_deriv (fps_tail f) * g + fps_tail f * fps_deriv g).
  Proof.
    rewrite (fps_deriv_head_tail f).
    refine (ap (fun X => (fps_tail f + fps_var * fps_deriv (fps_tail f)) * g
                         + X * fps_deriv g) (fps_head_tail f) @ _).
    set (a := fps_const (c f 0)). set (t := fps_tail f). set (dt := fps_deriv t).
    set (dg := fps_deriv g).
    cring_paths.
  Qed.

  Lemma fps_deriv_mult_coef (n : nat)
    : forall f g : fps R, c (fps_deriv (f * g)) n = c (fps_deriv f * g + f * fps_deriv g) n.
  Proof.
    induction n as [| n IH]; intros f g;
      rewrite fps_deriv_mult_step_l, fps_deriv_mult_step_r;
      refine (ap (plus _) _); rewrite !fps_var_mult.
    - reflexivity.
    - exact (IH _ _).
  Qed.

  (** Leibniz's rule: [(f g)' = f' g + f g']. *)
  Theorem fps_deriv_mult (f g : fps R)
    : fps_deriv (f * g) = fps_deriv f * g + f * fps_deriv g.
  Proof. apply fps_path. intro n. exact (fps_deriv_mult_coef n f g). Qed.

  (** [(f^(k+1))' = (k + 1) f^k f']. *)
  Theorem fps_deriv_npow (f : fps R) (k : nat)
    : fps_deriv (npow f (S k)) = fps_const (of_nat (S k)) * npow f k * fps_deriv f.
  Proof.
    induction k as [| k IH].
    - change (fps_deriv (f * 1) = fps_const (of_nat 1) * 1 * fps_deriv f).
      rewrite fps_deriv_mult, fps_deriv_one, of_nat_one, (ringhom_one fps_const).
      cring_paths.
    - change (fps_deriv (f * npow f (S k))
              = fps_const (1 + of_nat (S k)) * (f * npow f k) * fps_deriv f).
      rewrite fps_deriv_mult, IH, (ringhom_plus fps_const), (ringhom_one fps_const).
      set (b := fps_const (of_nat (S k))). set (p := npow f k). set (df := fps_deriv f).
      change (npow f (S k)) with (f * p).
      cring_paths.
  Qed.

  (** If [f g = 1] then [g' = − f' g g]. *)
  Theorem fps_deriv_inv (f g : fps R) (h : f * g = 1)
    : fps_deriv g = - (fps_deriv f * g * g).
  Proof.
    assert (e : fps_deriv f * g + f * fps_deriv g = 0).
    { refine ((fps_deriv_mult f g)^ @ _). rewrite h. exact fps_deriv_one. }
    set (df := fps_deriv f) in *. set (dg := fps_deriv g) in *.
    transitivity (dg * (f * g)).
    { rewrite h. cring_paths. }
    transitivity (g * (df * g + f * dg) - df * g * g).
    { cring_paths. }
    rewrite e. cring_paths.
  Qed.

  (** * 3. The chain rule *)

  (** [(Σ_(k≤N+1) f_k g^k)' = (Σ_(k≤N) f'_k g^k) · g'], for every [g]. *)
  Lemma fps_deriv_comp_trunc (f g : fps R) (N : nat)
    : fps_deriv (fps_comp_trunc f g (S N)) = fps_comp_trunc (fps_deriv f) g N * fps_deriv g.
  Proof.
    unfold fps_comp_trunc.
    rewrite fps_deriv_sum_range, sum_range_shift, sum_range_mult_r.
    change (npow g 0) with (1 : fps R).
    rewrite <- fps_const_mult_scale, fps_deriv_const_mult, fps_deriv_one.
    refine (ap (fun w => w + _) (ring_mult_0_r _) @ monoid_unit_l _ @ _).
    apply sum_range_ext. intros j _.
    rewrite <- !fps_const_mult_scale, fps_deriv_const_mult, fps_deriv_npow.
    change (c (fps_deriv f) j) with (of_nat (S j) * c f (S j)).
    rewrite (ringhom_mult fps_const).
    set (a := fps_const (c f (S j))). set (b := fps_const (of_nat (S j))).
    set (p := npow g j). set (dg := fps_deriv g).
    cring_paths.
  Qed.

  (** The chain rule: [(f ∘ g)' = (f' ∘ g) · g'] when [g_0 = 0]. *)
  Theorem fps_deriv_comp (f g : fps R) (g0 : c g 0 = 0)
    : fps_deriv (fps_comp f g) = fps_comp (fps_deriv f) g * fps_deriv g.
  Proof.
    apply fps_path. intro n.
    change (of_nat (S n) * c (fps_comp f g) (S n)
            = c (fps_comp (fps_deriv f) g * fps_deriv g) n).
    rewrite (fps_comp_agree f g g0 (S n) (S n) (leq_refl _)).
    change (c (fps_deriv (fps_comp_trunc f g (S n))) n
            = c (fps_comp (fps_deriv f) g * fps_deriv g) n).
    rewrite fps_deriv_comp_trunc.
    apply fps_mult_ext.
    - intros k hk. exact (fps_comp_agree _ g g0 n k hk)^.
    - intros k _. reflexivity.
  Qed.

End Laws.

(** * 4. Examples *)

(** [((1 + z)²)' = 2 (1 + z)] has [2] at [z]. *)
Example fps_deriv_sq_one_var
  : fps_coef (fps_deriv (npow (1 + fps_var : fps Int) 2)) 1 = int_of_nat 2
  := idpath.
