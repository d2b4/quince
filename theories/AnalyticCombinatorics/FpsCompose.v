(** Composition of formal power series. The book's [f ∘ g], for [g]
    without constant term, substitutes [g] for [z]; here it is defined
    coefficient by coefficient for every [g], as
    [[zⁿ] (f ∘ g) = Σ_(k≤n) f_k [zⁿ] g^k] ([fps_comp]), the [n]-th
    coefficient of the truncation [Σ_(k≤n) f_k g^k] ([fps_comp_trunc]).
    When [g_0 = 0], [g^k] has order [k], so [f ∘ g] agrees up to [N]
    with every longer truncation [Σ_(k≤N) f_k g^k]
    ([fps_comp_agree]), and [[zⁿ] (f ∘ g)] reads [f] only up to [n]
    ([fps_comp_ext_l]). Composition is linear in [f]
    ([fps_comp_plus], [fps_comp_scale], [fps_comp_sum_range]), keeps
    constants ([fps_comp_const]) and the constant term
    ([fps_comp_head]), has [z] as a unit on the right
    ([fps_comp_var_r]) and, when [g_0 = 0], on the left
    ([fps_comp_var_l]), and turns [z · f] into [g · (f ∘ g)]
    ([fps_comp_shift]).

    Original, following Flajolet and Sedgewick, *Analytic
    Combinatorics* (Cambridge University Press, 2009; the book-site PDF
    with headers dated 2008/10/3), appendix A.5, p. 731, third
    paragraph ("the composition [f∘g] is defined whenever [g_0 = 0] by
    substitution of formal power series"; rendered 2026-11-17), and
    docs/hints/30-analytic-combinatorics.md, Formal power series,
    lemmas 11–14. Departure: the book substitutes into the infinite sum
    in the formal topology; here each coefficient is a finite sum, and
    the definition needs no hypothesis on [g], which only the laws
    take.

    Contents:
    1. The definition and the truncations
    2. Linearity and constants
    3. The indeterminate on either side
    4. Examples

    Layer: AnalyticCombinatorics.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Spaces.Nat.Core Spaces.Int.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power
  RangeSum CRingTactic.
From Quince.Numbers Require Import Int.
From Quince.AnalyticCombinatorics Require Import FormalPowerSeries FpsRing FpsOrder
  FpsInverse.

Local Open Scope hierarchy_scope.

#[local] Existing Instance issemiring_isring.

Section Compose.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation c := fps_coef.

  (** * 1. The definition and the truncations *)

  (** [[zⁿ] (f ∘ g) = Σ_(k≤n) f_k [zⁿ] g^k]. *)
  Definition fps_comp (f g : fps R) : fps R
    := Build_fps (fun n => sum_range (fun k => c f k * c (npow g k) n) (S n)).

  (** The truncation [Σ_(k≤N) f_k g^k]. *)
  Definition fps_comp_trunc (f g : fps R) (N : nat) : fps R
    := sum_range (fun k => fps_scale (c f k) (npow g k)) (S N).

  Lemma fps_coef_comp_trunc (f g : fps R) (N n : nat)
    : c (fps_comp_trunc f g N) n = sum_range (fun k => c f k * c (npow g k) n) (S N).
  Proof. exact (fps_coef_sum_range _ (S N) n). Qed.

  (** When [g_0 = 0], [f ∘ g] agrees with [Σ_(k≤N) f_k g^k] up to [N]. *)
  Lemma fps_comp_agree (f g : fps R) (g0 : c g 0 = 0) (N n : nat) (hn : (n <= N)%nat)
    : c (fps_comp f g) n = c (fps_comp_trunc f g N) n.
  Proof.
    rewrite fps_coef_comp_trunc. symmetry.
    apply (sum_range_stop _ (S n) (S N) (leq_succ hn)).
    intros j hj _. rewrite (fps_ord_ge_npow g g0 j n hj). exact (ring_mult_0_r _).
  Qed.

  (** [[zⁿ] (f ∘ g)] reads [f] only up to [n]. *)
  Lemma fps_comp_ext_l (f f' g : fps R) (n : nat)
    (h : forall k, (k <= n)%nat -> c f k = c f' k)
    : c (fps_comp f g) n = c (fps_comp f' g) n.
  Proof.
    apply sum_range_ext. intros k hk.
    exact (ap (fun t => t * _) (h k (leq_pred' hk))).
  Qed.

  (** [[z⁰] (f ∘ g) = f_0]. *)
  Lemma fps_comp_head (f g : fps R) : c (fps_comp f g) 0 = c f 0.
  Proof. change (0 + c f 0 * 1 = c f 0). cring_paths. Qed.

  (** * 2. Linearity and constants *)

  Lemma fps_comp_plus_coef (f h g : fps R) (n : nat)
    : c (fps_comp (f + h) g) n = c (fps_comp f g) n + c (fps_comp h g) n.
  Proof.
    refine (_ @ sum_range_plus _ _ (S n)).
    apply sum_range_ext. intros k _. exact (ring_distr_r _ _ _).
  Qed.

  Lemma fps_comp_scale_coef (a : R) (f g : fps R) (n : nat)
    : c (fps_comp (fps_scale a f) g) n = a * c (fps_comp f g) n.
  Proof.
    refine (_ @ (sum_range_mult_l a _ (S n))^).
    apply sum_range_ext. intros k _. exact (sg_assoc _ _ _)^.
  Qed.

  Lemma fps_comp_zero_coef (g : fps R) (n : nat) : c (fps_comp 0 g) n = 0.
  Proof. apply sum_range_zeros. intros k _. exact (ring_mult_0_l _). Qed.

  Lemma fps_comp_const_coef (a : R) (g : fps R) (n : nat)
    : c (fps_comp (fps_const a) g) n = c (fps_const a) n.
  Proof.
    refine (sum_range_shift _ n @ _).
    rewrite (sum_range_zeros (fun i => c (fps_const a) (S i) * c (npow g (S i)) n) n
               (fun k _ => ring_mult_0_l _)).
    destruct n; cbn; cring_paths.
  Qed.

  (** * 3. The indeterminate on either side *)

  Lemma fps_coef_npow_var_diag (k : nat) : c (npow (fps_var : fps R) k) k = 1.
  Proof.
    induction k as [| k IH]; [reflexivity |].
    exact (fps_var_mult_coef _ (S k) @ IH).
  Qed.

  Lemma fps_coef_npow_var_lt (k n : nat) (h : (k < n)%nat)
    : c (npow (fps_var : fps R) k) n = 0.
  Proof.
    revert n h. induction k as [| k IH]; intros [| n] h.
    - destruct (not_lt_zero_r _ h).
    - reflexivity.
    - destruct (not_lt_zero_r _ h).
    - exact (fps_var_mult_coef _ (S n) @ IH n (leq_pred' h)).
  Qed.

  (** [f ∘ z = f]. *)
  Lemma fps_comp_var_r_coef (f : fps R) (n : nat) : c (fps_comp f fps_var) n = c f n.
  Proof.
    refine (sum_range_succ _ n @ _).
    rewrite (sum_range_zeros _ n), fps_coef_npow_var_diag.
    - cring_paths.
    - intros k hk. rewrite (fps_coef_npow_var_lt k n hk). exact (ring_mult_0_r _).
  Qed.

  (** [z ∘ g = g] when [g_0 = 0]. *)
  Lemma fps_comp_var_l_coef (g : fps R) (g0 : c g 0 = 0) (n : nat)
    : c (fps_comp fps_var g) n = c g n.
  Proof.
    destruct n as [| n].
    - exact (fps_comp_head fps_var g @ g0^).
    - refine (sum_range_shift _ (S n) @ _).
      refine (ap (plus _) (sum_range_shift _ n) @ _).
      rewrite (sum_range_zeros _ n (fun k _ => ring_mult_0_l _)).
      change (0 * c 1 (S n) + (1 * c (g * 1) (S n) + 0) = c g (S n)).
      rewrite fps_mult_one_r_coef. cring_paths.
  Qed.

  (** The coefficients of [g · Σ_(i<m) F_i]. *)
  Lemma fps_mult_sum_range_coef (g : fps R) (F : nat -> fps R) (m n : nat)
    : c (g * sum_range F m) n = sum_range (fun i => c (g * F i) n) m.
  Proof.
    induction m as [| m IH].
    - apply sum_range_zeros. intros k _. exact (ring_mult_0_r _).
    - exact (fps_mult_plus_l_coef g _ _ n @ ap (fun w => w + _) IH).
  Qed.

  (** [(z · f) ∘ g = g · (f ∘ g)] when [g_0 = 0]. *)
  Lemma fps_comp_shift_coef (f g : fps R) (g0 : c g 0 = 0) (n : nat)
    : c (fps_comp (fps_shift f) g) n = c (g * fps_comp f g) n.
  Proof.
    destruct n as [| n].
    - refine (fps_comp_head _ _ @ _ @ (fps_mult_zero _ _)^).
      change (0 = c g 0 * c (fps_comp f g) 0). rewrite g0. exact (ring_mult_0_l _)^.
    - refine (_ @ fps_eq_below_mult_ord g (fps_comp_trunc f g n) (fps_comp f g) (S n) g0
                    (fun k hk => (fps_comp_agree f g g0 n k (leq_pred' hk))^) (S n)
                    (leq_refl _)).
      refine (sum_range_shift _ (S n) @ _).
      unfold fps_comp_trunc. rewrite fps_mult_sum_range_coef.
      change (0 * c (npow g 0) (S n)
              + sum_range (fun i => c f i * c (g * npow g i) (S n)) (S n)
              = sum_range (fun i => c (g * fps_scale (c f i) (npow g i)) (S n)) (S n)).
      rewrite ring_mult_0_l. refine (monoid_unit_l _ @ _).
      apply sum_range_ext. intros i _. symmetry.
      exact (fps_mult_comm_coef (S n) g _ @ fps_mult_scale_l_coef _ _ _ _
             @ ap (mult _) (fps_mult_comm_coef (S n) _ _)).
  Qed.

End Compose.

(** * 4. Examples *)

(** [1/(1 - z) ∘ z² = 1/(1 - z²)]: [1] at even powers, [0] at odd ones. *)
Example fps_comp_geom_var_sq_4
  : fps_coef (fps_comp (fps_geom : fps Int) (fps_var * fps_var)) 4 = 1 := idpath.

Example fps_comp_geom_var_sq_3
  : fps_coef (fps_comp (fps_geom : fps Int) (fps_var * fps_var)) 3 = 0 := idpath.

(** [1 + z + z²], the truncation of [1/(1 - z) ∘ z] at [2], stops at [z²]. *)
Example fps_comp_trunc_geom_var
  : fps_coef (fps_comp_trunc (fps_geom : fps Int) fps_var 2) 3 = 0 := idpath.
