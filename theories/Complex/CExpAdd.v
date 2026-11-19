(** The addition law of the complex exponential, and its consequences.
    The Cauchy product of two complex series, the first absolutely
    convergent, converges to the product of their sums
    ([C_cauchy_product]); it is the real one of Analysis/CauchyProduct
    applied to the real and imaginary parts. The [n]-th coefficient of the
    Cauchy product of [Σ zᵏ/k!] and [Σ wᵏ/k!] is [(z + w)ⁿ/n!]
    ([Cexp_cauchy_coef]), as in Analysis/ExpBinomial: with [c n] for it,
    [(n + 1) c (n + 1) = (z + w) c n]. So
    [exp (z + w) = exp z exp w] ([Cexp_add]), [exp z exp (-z) = 1]
    ([Cexp_mult_neg]), and [exp (x + iy) = eˣ (cos y + i sin y)] for all
    real [x], [y] ([Cexp_x_iy], [Cexp_Re_Im]). A series with real
    coefficients commutes with conjugation, so
    [exp (conj z) = conj (exp z)] ([Cexp_conj]) and
    [conj (exp (iφ)) = exp (-iφ)] ([Cconj_Cexp_Ci]). No result here
    assumes excluded middle.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First
    Course in Complex Analysis, edition 1.6 (August 2025), read in the
    authors' PDF on the rendered pages: Definition 3.4.1 (p. 47),
    [exp (x + iy) := eˣ (cos y + i sin y)], is here a theorem about the
    power series [Cexp] of Analysis/ComplexExp, with [eˣ] the real
    series [exps]; Proposition 3.4.2 (a) (p. 48) is [Cexp_add], and (b),
    [1 / exp z = exp (-z)], is stated as [exp z exp (-z) = 1];
    Proposition 1.3.3 (i) (p. 10) is [Cconj_Cexp_Ci]. Beck et al. prove
    3.4.2 from their definition and the real addition formulas; here the
    order is reversed, the addition law coming from the series.

    Contents:
    1. The Cauchy product of complex series
    2. The binomial identity for the exponential series
    3. The addition law and the exponential of [x + iy]
    4. Conjugation

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring Power
  RangeSum CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow Sum.
From Quince.Analysis Require Import Series AbsoluteSeries CauchyProduct TaylorPoly
  ExpSeries ExpBinomial TrigSeries Complex ComplexModulus ComplexSeries
  ComplexPowerSeries ComplexExp.
From Quince.Complex Require Import CSeriesAlgebra.
Local Open Scope hierarchy_scope.

#[local] Instance C_issemiring `{lem : ExcludedMiddle} `{ua : Univalence}
    : IsSemiRing C := issemiring_isring.

(** * 1. The Cauchy product of complex series *)

(** The [n]-th coefficient [Σ_{k ≤ n} a k b (n - k)] of the Cauchy
    product. *)
Definition C_cauchy_coef (a b : nat -> C) (n : nat) : C
  := Csum (fun k => a k * b (n - k)%nat) n.

Example C_cauchy_coef_0 (a b : nat -> C) : C_cauchy_coef a b 0 = 0 + a 0%nat * b 0%nat.
Proof. reflexivity. Qed.

Lemma Re_C_cauchy_coef `{ua : Univalence} (a b : nat -> C) (n : nat)
  : Re (C_cauchy_coef a b n)
    = cauchy_coef (fun k => Re (a k)) (fun k => Re (b k)) n
      - cauchy_coef (fun k => Im (a k)) (fun k => Im (b k)) n.
Proof.
  unfold C_cauchy_coef, Csum, cauchy_coef, sum_f_R0.
  rewrite Re_sum_range. exact (sum_range_minus _ _ _).
Qed.

Lemma Im_C_cauchy_coef `{ua : Univalence} (a b : nat -> C) (n : nat)
  : Im (C_cauchy_coef a b n)
    = cauchy_coef (fun k => Re (a k)) (fun k => Im (b k)) n
      + cauchy_coef (fun k => Im (a k)) (fun k => Re (b k)) n.
Proof.
  unfold C_cauchy_coef, Csum, cauchy_coef, sum_f_R0.
  rewrite Im_sum_range. exact (sum_range_plus _ _ _).
Qed.

(** Mertens' theorem for complex series, the first absolutely
    convergent. *)
Theorem C_cauchy_product `{lem : ExcludedMiddle} `{ua : Univalence}
    (a b : nat -> C) (A' : R) (A B : C)
  (ha' : infinite_sum (fun k => Cmod (a k)) A') (ha : C_infinite_sum a A)
  (hb : C_infinite_sum b B)
  : C_infinite_sum (C_cauchy_coef a b) (A * B).
Proof.
  destruct (sum_cv_compare (fun k => Rabs (Re (a k))) _
              (fun k => transport (fun t => t ≤ _) (Rabs_Rabsolu _)^ (Rabs_Re_le (a k)))
              A' ha') as [ar har].
  destruct (sum_cv_compare (fun k => Rabs (Im (a k))) _
              (fun k => transport (fun t => t ≤ _) (Rabs_Rabsolu _)^ (Rabs_Im_le (a k)))
              A' ha') as [ai hai].
  pose proof (C_infinite_sum_Re a A ha) as hRa.
  pose proof (C_infinite_sum_Im a A ha) as hIa.
  pose proof (C_infinite_sum_Re b B hb) as hRb.
  pose proof (C_infinite_sum_Im b B hb) as hIb.
  apply C_infinite_sum_of_parts.
  - refine (infinite_sum_ext _ _ _ (fun n => (Re_C_cauchy_coef a b n)^) _).
    exact (infinite_sum_minus _ _ _ _ (cauchy_product _ _ ar _ _ har hRa hRb)
             (cauchy_product _ _ ai _ _ hai hIa hIb)).
  - refine (infinite_sum_ext _ _ _ (fun n => (Im_C_cauchy_coef a b n)^) _).
    exact (infinite_sum_plus _ _ _ _ (cauchy_product _ _ ar _ _ har hRa hIb)
             (cauchy_product _ _ ai _ _ hai hIa hRb)).
Qed.

(** * 2. The binomial identity for the exponential series *)

Lemma Cexp_term_0 `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) : Cexp_term z 0 = 1.
Proof.
  unfold Cexp_term, C_ps_term, Cexp_coef, exp_coef. rewrite Rfact_O.
  apply path_C; cbn; cfield_paths; exact (Rlt_neq _ Rlt_0_1).
Qed.

(** [(k + 1) zᵏ⁺¹/(k + 1)! = z zᵏ/k!]. *)
Lemma Cexp_term_S `{lem : ExcludedMiddle} `{ua : Univalence} (z : C) (k : nat)
  : C_of_R (INR (S k)) * Cexp_term z (S k) = z * Cexp_term z k.
Proof.
  unfold Cexp_term, C_ps_term, Cexp_coef.
  change (npow z (S k)) with (z * npow z k).
  assert (e : INR (S k) * exp_coef (S k) = exp_coef k).
  { unfold exp_coef. rewrite Rfact_S.
    pose proof (INR_S_pos k) as q. pose proof (Rfact_pos k) as q'.
    cfield_paths. split; [exact (Rlt_neq _ q) | exact (Rlt_neq _ q')]. }
  refine (_ @ ap (fun t => z * (C_of_R t * npow z k)) e).
  rewrite C_of_R_mult. cring_paths.
Qed.

(** A nonzero real factor cancels. *)
Lemma C_of_R_cancel `{lem : ExcludedMiddle} `{ua : Univalence} (r : R) (hr : 0 < r) (u v : C)
  (h : C_of_R r * u = C_of_R r * v) : u = v.
Proof.
  assert (e : C_of_R (/ r) * C_of_R r = 1).
  { rewrite <- C_of_R_mult. apply path_C; cbn; cfield_paths; exact (Rlt_neq _ hr). }
  refine ((_ : u = C_of_R (/ r) * (C_of_R r * u)) @ ap _ h @ _).
  - refine (_ @ ap (fun t => t * u) e^ @ _); cring_paths.
  - refine (_ @ ap (fun t => t * v) e @ _); cring_paths.
Qed.

Section Binomial.

  (** The [n]-th coefficient of the Cauchy product of the two series. *)
  Definition Cexp_cc `{lem : ExcludedMiddle} `{ua : Univalence}
      (z w : C) (n : nat) : C := C_cauchy_coef (Cexp_term z) (Cexp_term w) n.

  Lemma Cexp_cc_part_z `{lem : ExcludedMiddle} `{ua : Univalence} (z w : C) (n : nat)
    : Csum (fun k => C_of_R (INR k) * (Cexp_term z k * Cexp_term w (S n - k)%nat)) (S n)
      = z * (Cexp_cc z w) n.
  Proof.
    unfold Csum. rewrite sum_range_shift.
    change (INR 0) with (0 : R).
    unfold Cexp_cc, C_cauchy_coef, Csum. rewrite sum_range_mult_l.
    refine (ap011 plus (_ : _ = 0)
              (sum_range_ext _ (fun i => z * (Cexp_term z i * Cexp_term w (n - i)%nat)) _ _)
            @ _).
    - change (C_of_R 0) with (0 : C). cring_paths.
    - intros i _. change (S n - S i)%nat with (n - i)%nat.
      refine (_ @ ap (fun t => t * Cexp_term w (n - i)%nat) (Cexp_term_S z i) @ _);
        cring_paths.
    - cring_paths.
  Qed.

  Lemma Cexp_cc_part_w `{lem : ExcludedMiddle} `{ua : Univalence} (z w : C) (n : nat)
    : Csum (fun k => C_of_R (INR (S n - k)%nat) * (Cexp_term z k * Cexp_term w (S n - k)%nat))
        (S n)
      = w * (Cexp_cc z w) n.
  Proof.
    unfold Csum. rewrite sum_range_succ, nat_sub_cancel.
    change (INR 0) with (0 : R).
    unfold Cexp_cc, C_cauchy_coef, Csum. rewrite sum_range_mult_l.
    refine (ap011 plus
              (sum_range_ext _ (fun k => w * (Cexp_term z k * Cexp_term w (n - k)%nat)) _ _)
              (_ : _ = 0)
            @ _).
    - intros k p. rewrite (nat_sub_succ_l n k (leq_pred' p)).
      refine (_ @ ap (fun t => Cexp_term z k * t) (Cexp_term_S w (n - k)%nat) @ _);
        cring_paths.
    - change (C_of_R 0) with (0 : C). cring_paths.
    - cring_paths.
  Qed.

  Lemma Cexp_cc_rec `{lem : ExcludedMiddle} `{ua : Univalence} (z w : C) (n : nat)
    : C_of_R (INR (S n)) * (Cexp_cc z w) (S n) = (z + w) * (Cexp_cc z w) n.
  Proof.
    unfold Cexp_cc at 1, C_cauchy_coef, Csum. rewrite sum_range_mult_l.
    refine (_ @ ap011 plus (Cexp_cc_part_z z w n) (Cexp_cc_part_w z w n) @ _); [| cring_paths].
    unfold Csum. rewrite <- sum_range_plus. apply sum_range_ext. intros k p.
    rewrite (INR_split (S n) k (leq_pred' p)), C_of_R_plus. cring_paths.
  Qed.

  (** [Σ_{k ≤ n} (zᵏ/k!) (wⁿ⁻ᵏ/(n - k)!) = (z + w)ⁿ/n!]. *)
  Theorem Cexp_cauchy_coef `{lem : ExcludedMiddle} `{ua : Univalence}
      (z w : C) (n : nat) : Cexp_cc z w n = Cexp_term (z + w) n.
  Proof.
    induction n as [| n IH].
    - change (0 + Cexp_term z 0 * Cexp_term w 0 = Cexp_term (z + w) 0).
      rewrite !Cexp_term_0. cring_paths.
    - apply (C_of_R_cancel (INR (S n)) (INR_S_pos n)).
      rewrite (Cexp_cc_rec z w), IH. exact (Cexp_term_S (z + w) n)^.
  Qed.

End Binomial.

Example Cexp_cc_0 `{lem : ExcludedMiddle} `{ua : Univalence}
    (z w : C) : Cexp_cc z w 0 = 0 + Cexp_term z 0 * Cexp_term w 0.
Proof. reflexivity. Qed.

(** * 3. The addition law and the exponential of [x + iy] *)

(** Beck et al., Proposition 3.4.2 (a). *)
Theorem Cexp_add `{lem : ExcludedMiddle} `{ua : Univalence}
    (z w : C) : Cexp (z + w) = Cexp z * Cexp w.
Proof.
  destruct (Cexp_abs z) as [A' ha].
  apply Cexp_unique.
  exact (C_infinite_sum_ext _ _ _ (Cexp_cauchy_coef z w)
           (C_cauchy_product _ _ A' _ _ ha (Cexp_sum z) (Cexp_sum w))).
Qed.

(** Proposition 3.4.2 (b), [1 / exp z = exp (-z)], as a product. *)
Corollary Cexp_mult_neg `{lem : ExcludedMiddle} `{ua : Univalence}
    (z : C) : Cexp z * Cexp (- z) = 1.
Proof.
  refine ((Cexp_add z (- z))^ @ ap Cexp (_ : z + - z = 0) @ Cexp_0).
  apply path_C; cbn; cring_paths.
Qed.

(** Beck et al.'s Definition 3.4.1: [exp (x + iy) = eˣ (cos y + i sin y)]. *)
Theorem Cexp_x_iy `{lem : ExcludedMiddle} `{ua : Univalence} (x y : R)
  : Cexp (C_of_R x + Ci * C_of_R y) = C_of_R (exps x) * (C_of_R (cos y) + Ci * C_of_R (sin y)).
Proof.
  rewrite Cexp_add, Cexp_C_of_R, Cexp_Ci. apply ap.
  exact (C_parts (Build_C (cos y) (sin y))).
Qed.

(** The same for [z = Re z + i Im z]. *)
Corollary Cexp_Re_Im `{lem : ExcludedMiddle} `{ua : Univalence} (z : C)
  : Cexp z = C_of_R (exps (Re z)) * Build_C (cos (Im z)) (sin (Im z)).
Proof.
  refine (ap Cexp (C_parts z) @ Cexp_x_iy _ _ @ _). apply ap.
  exact (C_parts (Build_C (cos (Im z)) (sin (Im z))))^.
Qed.

(** * 4. Conjugation *)

Lemma Cconj_C_infinite_sum `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : nat -> C) (l : C) (h : C_infinite_sum f l)
  : C_infinite_sum (fun k => Cconj (f k)) (Cconj l).
Proof.
  apply C_infinite_sum_of_parts.
  - exact (C_infinite_sum_Re f l h).
  - exact (infinite_sum_opp _ _ (C_infinite_sum_Im f l h)).
Qed.

Lemma Cconj_C_of_R `{ua : Univalence} (x : R) : Cconj (C_of_R x) = C_of_R x.
Proof. apply path_C; cbn; cring_paths. Qed.

Lemma Cconj_npow `{ua : Univalence} (z : C) (n : nat) : Cconj (npow z n) = npow (Cconj z) n.
Proof.
  induction n as [| n IH].
  - exact (Cconj_C_of_R 1).
  - cbn [npow]. rewrite Cconj_mult, IH. reflexivity.
Qed.

(** The exponential series has real coefficients. *)
Theorem Cexp_conj `{lem : ExcludedMiddle} `{ua : Univalence}
    (z : C) : Cexp (Cconj z) = Cconj (Cexp z).
Proof.
  apply Cexp_unique.
  refine (C_infinite_sum_ext _ _ _ _ (Cconj_C_infinite_sum _ _ (Cexp_sum z))).
  intro k. unfold Cexp_term, C_ps_term, Cexp_coef.
  rewrite Cconj_mult, Cconj_C_of_R, Cconj_npow. reflexivity.
Qed.

(** Beck et al., Proposition 1.3.3 (i): [conj (e^{iφ}) = e^{-iφ}]. *)
Theorem Cconj_Cexp_Ci `{lem : ExcludedMiddle} `{ua : Univalence}
    (phi : R) : Cconj (Cexp (Ci * C_of_R phi)) = Cexp (- (Ci * C_of_R phi)).
Proof.
  rewrite <- Cexp_conj. apply ap. apply path_C; cbn; cring_paths.
Qed.
