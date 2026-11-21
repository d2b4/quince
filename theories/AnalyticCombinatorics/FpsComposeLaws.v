(** The laws of composition of formal power series. For [g] without
    constant term, [f ↦ f ∘ g] is a ring homomorphism
    ([isringhom_fps_comp]): it is additive and keeps constants
    ([fps_comp_plus], [fps_comp_const]), and it is multiplicative
    ([fps_comp_mult]), by induction on the index with every pair of
    factors quantified: [a = a_0 + z · tail a] gives
    [(a b) ∘ g = a_0 (b ∘ g) + g · ((tail a · b) ∘ g)], and
    [[zⁿ] (g · X)] reads [X] only below [n]. So [f^k ∘ g = (f ∘ g)^k]
    ([fps_comp_npow]). Composition is associative
    ([fps_comp_assoc]): [[zⁿ] (a ∘ (b ∘ c))] is the [n]-th coefficient
    of [Σ_(j≤n) a_j (b ∘ c)^j = (Σ_(j≤n) a_j b^j) ∘ c], and the
    truncation agrees with [a ∘ b] up to [n]. [z] is a unit on both
    sides ([fps_comp_var_l], [fps_comp_var_r]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, p. 731, third
    paragraph (composition by substitution when [g_0 = 0], with no law
    stated; rendered 2026-11-17), and
    docs/hints/30-analytic-combinatorics.md, Formal power series,
    lemmas 11–16. The laws are the hint's; the book names composition
    only.

    Contents:
    1. The coefficient laws as equations of series
    2. Multiplicative, a ring homomorphism
    3. Associativity
    4. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Notations Ring Power RangeSum CRingTactic.
From Quince.Numbers Require Import Int.
From Quince.Algebra Require Import RingHom.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries FpsRing FpsOrder
  FpsCompose.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

Section Laws.

  Context {R : Type} `{IsCommutativeRing R} `{Funext}.

  Local Notation c := fps_coef.

  (** * 1. The coefficient laws as equations of series *)

  Lemma fps_comp_plus (f h g : fps R) : fps_comp (f + h) g = fps_comp f g + fps_comp h g.
  Proof. exact (fps_path _ _ (fps_comp_plus_coef f h g)). Qed.

  Lemma fps_comp_scale (a : R) (f g : fps R)
    : fps_comp (fps_scale a f) g = fps_scale a (fps_comp f g).
  Proof. exact (fps_path _ _ (fps_comp_scale_coef a f g)). Qed.

  Lemma fps_comp_zero (g : fps R) : fps_comp 0 g = 0.
  Proof. exact (fps_path (fps_comp 0 g) 0 (fps_comp_zero_coef g)). Qed.

  Lemma fps_comp_const (a : R) (g : fps R) : fps_comp (fps_const a) g = fps_const a.
  Proof. exact (fps_path _ _ (fps_comp_const_coef a g)). Qed.

  (** [f ∘ z = f]. *)
  Theorem fps_comp_var_r (f : fps R) : fps_comp f fps_var = f.
  Proof. exact (fps_path _ _ (fps_comp_var_r_coef f)). Qed.

  (** [z ∘ g = g] when [g_0 = 0]. *)
  Theorem fps_comp_var_l (g : fps R) (g0 : c g 0 = 0) : fps_comp fps_var g = g.
  Proof. exact (fps_path _ _ (fps_comp_var_l_coef g g0)). Qed.

  (** [(z · f) ∘ g = g · (f ∘ g)] when [g_0 = 0]. *)
  Theorem fps_comp_shift (f g : fps R) (g0 : c g 0 = 0)
    : fps_comp (fps_var * f) g = g * fps_comp f g.
  Proof.
    refine (ap (fun X => fps_comp X g) (fps_var_mult f) @ _).
    exact (fps_path _ _ (fps_comp_shift_coef f g g0)).
  Qed.

  Lemma fps_comp_sum_range (F : nat -> fps R) (m : nat) (g : fps R)
    : fps_comp (sum_range F m) g = sum_range (fun i => fps_comp (F i) g) m.
  Proof.
    induction m as [| m IH].
    - exact (fps_comp_zero g).
    - exact (fps_comp_plus _ _ g @ ap (fun X => X + _) IH).
  Qed.

  (** [a ∘ g = a_0 + g · (tail a ∘ g)] when [g_0 = 0]. *)
  Lemma fps_comp_head_tail (a g : fps R) (g0 : c g 0 = 0)
    : fps_comp a g = fps_const (c a 0) + g * fps_comp (fps_tail a) g.
  Proof.
    refine (ap (fun X => fps_comp X g) (fps_head_tail a) @ _).
    rewrite fps_comp_plus, fps_comp_const, (fps_comp_shift _ g g0). reflexivity.
  Qed.

  (** * 2. Multiplicative, a ring homomorphism *)

  Lemma fps_comp_mult_below (g : fps R) (g0 : c g 0 = 0) (n : nat)
    : forall a b : fps R,
      fps_eq_below (fps_comp (a * b) g) (fps_comp a g * fps_comp b g) n.
  Proof.
    induction n as [| n IH]; intros a b.
    - intros k hk. destruct (not_lt_zero_r _ hk).
    - assert (e1 : fps_comp (a * b) g
                   = fps_scale (c a 0) (fps_comp b g) + g * fps_comp (fps_tail a * b) g).
      { refine (ap (fun X => fps_comp (X * b) g) (fps_head_tail a) @ _).
        set (a0 := fps_const (c a 0)). set (ta := fps_tail a).
        assert (e : (a0 + fps_var * ta) * b = a0 * b + fps_var * (ta * b)) by cring_paths.
        rewrite e, fps_comp_plus, (fps_comp_shift _ g g0).
        unfold a0. rewrite fps_const_mult_scale, fps_comp_scale. reflexivity. }
      rewrite e1, (fps_comp_head_tail a g g0).
      intros k hk.
      change (c (fps_scale (c a 0) (fps_comp b g)) k
              + c (g * fps_comp (fps_tail a * b) g) k
              = c ((fps_const (c a 0) + g * fps_comp (fps_tail a) g) * fps_comp b g) k).
      rewrite (fps_eq_below_mult_ord g _ _ n g0 (IH (fps_tail a) b) k hk).
      change (c (fps_scale (c a 0) (fps_comp b g)
                 + g * (fps_comp (fps_tail a) g * fps_comp b g)) k
              = c ((fps_const (c a 0) + g * fps_comp (fps_tail a) g) * fps_comp b g) k).
      apply (ap (fun X => c X k)). rewrite <- fps_const_mult_scale.
      set (u := fps_comp b g). set (v := fps_comp (fps_tail a) g).
      cring_paths.
  Qed.

  (** [(a b) ∘ g = (a ∘ g)(b ∘ g)] when [g_0 = 0]. *)
  Theorem fps_comp_mult (g : fps R) (g0 : c g 0 = 0) (a b : fps R)
    : fps_comp (a * b) g = fps_comp a g * fps_comp b g.
  Proof.
    apply fps_path. intro n. exact (fps_comp_mult_below g g0 (S n) a b n (leq_refl _)).
  Qed.

  (** Composition with [g], [g_0 = 0], is a ring homomorphism. *)
  Definition isringhom_fps_comp (g : fps R) (g0 : c g 0 = 0)
    : IsRingHom (fun f : fps R => fps_comp f g)
    := Build_IsRingHom _ _ _ _ _ _ _ _ _
         (fun f h => fps_comp_plus f h g) (fps_comp_mult g g0) (fps_comp_const 1 g).

  Theorem fps_comp_npow (g : fps R) (g0 : c g 0 = 0) (f : fps R) (k : nat)
    : fps_comp (npow f k) g = npow (fps_comp f g) k.
  Proof. exact (ringhom_npow (fun f : fps R => fps_comp f g) (IsRingHom0 := isringhom_fps_comp g g0) f k). Qed.

  (** * 3. Associativity *)

  (** [a ∘ (b ∘ d) = (a ∘ b) ∘ d] when [b_0 = 0] and [d_0 = 0]. *)
  Theorem fps_comp_assoc (a b d : fps R) (b0 : c b 0 = 0) (d0 : c d 0 = 0)
    : fps_comp a (fps_comp b d) = fps_comp (fps_comp a b) d.
  Proof.
    apply fps_path. intro n.
    pose proof (fps_comp_head b d @ b0) as bd0.
    refine (fps_comp_agree a (fps_comp b d) bd0 n n (leq_refl _) @ _).
    refine (_ @ (fps_comp_ext_l _ _ d n (fun k hk => fps_comp_agree a b b0 n k hk))^).
    apply (ap (fun X => c X n)). unfold fps_comp_trunc.
    rewrite fps_comp_sum_range. apply sum_range_ext. intros k _.
    rewrite fps_comp_scale, (fps_comp_npow d d0). reflexivity.
  Qed.

End Laws.

(** * 4. Examples *)

(** [(1 + z)² ∘ z² = (1 + z²)²] has [2] at [z²]. *)
Example fps_comp_sq_var_sq
  : fps_coef (fps_comp ((1 + fps_var) * (1 + fps_var) : fps Int) (fps_var * fps_var)) 2
    = int_of_nat 2
  := idpath.
