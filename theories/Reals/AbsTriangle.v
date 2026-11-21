(** The absolute value of a product is the product of the absolute
    values, and of an inverse the inverse; bounds on the factors bound
    the product; the triangle inequality and
    its two inverse forms; a square as the square of its absolute value,
    bounded above and below through it, strictly as well
    ([sqr_lt_of_abs_lt], [sqr_lt_compat], [abs_lt_of_sqr_lt],
    [lt_of_sqr_lt], gathered here on 2026-11-13, known defect S24-4),
    and [|a b| ≤ a² + b²].

    Original. The statements follow Rocq Stdlib's Rbasic_fun.v in name;
    nothing is copied, the proofs are written against Axioms.v and
    Abs.v.

    Contents:
    1. Products
    2. The triangle inequalities
    3. Squares

    Layer: Reals.

    Provenance: original.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations OrderedField CRingTactic.
From Quince.Reals Require Import Axioms Derived Ring Order Inequalities Abs.
Local Open Scope hierarchy_scope.

(** * 1. Products *)

Lemma Rabs_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  (x y : R) : Rabs (x * y) = Rabs x * Rabs y.
Proof.
  destruct (Rle_lt_dec 0 x) as [px | px], (Rle_lt_dec 0 y) as [py | py].
  - rewrite (Rabs_pos_eq x px), (Rabs_pos_eq y py).
    exact (Rabs_pos_eq _ (Rmult_le_pos x y px py)).
  - rewrite (Rabs_pos_eq x px), (Rabs_left y py).
    refine (Rabs_left1 _ _ @ _). 2: cring_paths.
    refine (Rle_rewrite_r _ (Rmult_le_compat_l x y 0 px (Rlt_le_incl y 0 py))). cring_paths.
  - rewrite (Rabs_left x px), (Rabs_pos_eq y py).
    refine (Rabs_left1 _ _ @ _). 2: cring_paths.
    refine (Rle_rewrite_r _ (Rmult_le_compat_r y x 0 py (Rlt_le_incl x 0 px))). cring_paths.
  - rewrite (Rabs_left x px), (Rabs_left y py).
    refine (Rabs_pos_eq _ _ @ _). 2: cring_paths.
    refine (Rle_rewrite_r _ (Rlt_le_incl _ _
              (Rmult_lt_0_compat (- x) (- y) (Ropp_lt_0 x px) (Ropp_lt_0 y py)))).
    cring_paths.
Qed.

Lemma Rabs_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (x : R) (hx : x <> 0) : Rabs (/ x) = / Rabs x.
Proof.
  pose proof (Rinv_l (Rabs x) (Rabs_no_R0 x hx)) as e.
  pose proof (ap Rabs (Rinv_l_left x hx)) as f. rewrite Rabs_mult, Rabs_R1 in f.
  refine (_ @ ap (fun t => t * / Rabs x) f @ _); [| cring_paths].
  refine (_ @ ap (fun t => Rabs (/ x) * t) e^ @ _); cring_paths.
Qed.

Lemma Rabs_mult_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (p q P Q : R) (hp : Rabs p ≤ P) (hq : Rabs q ≤ Q) : Rabs (p * q) ≤ P * Q.
Proof.
  rewrite Rabs_mult. apply (Rle_trans _ (P * Rabs q)).
  - apply Rmult_le_compat_r; [apply Rabs_pos | exact hp].
  - apply Rmult_le_compat_l; [exact (Rle_trans _ _ _ (Rabs_pos p) hp) | exact hq].
Qed.

(** * 2. The triangle inequalities *)

Lemma Rabs_opp_le `{lem : ExcludedMiddle} `{ua : Univalence} (a : R) : - Rabs a ≤ a.
Proof.
  exact (Rle_rewrite_r (Ropp_involutive a)
           (Rle_rewrite_l (ap Ropp (Rabs_Ropp a)) (Ropp_le_contravar _ _ (Rle_abs (- a))))).
Qed.

(** [|x| ≤ c] as two bounds; the converse is [Rabs_le]. *)
Lemma Rabs_le_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
  (x c : R) (h : Rabs x ≤ c) : ((- c ≤ x) * (x ≤ c))%type.
Proof.
  exact (Rle_trans _ _ _ (Ropp_le_contravar _ _ h) (Rabs_opp_le x), Rle_trans _ _ _ (Rle_abs x) h).
Qed.

Lemma Rabs_triang `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) : Rabs (a + b) ≤ Rabs a + Rabs b.
Proof.
  apply Rabs_le.
  - refine (Rle_rewrite_l _ (Rplus_le_compat _ _ _ _ (Rabs_opp_le a) (Rabs_opp_le b))).
    cring_paths.
  - exact (Rplus_le_compat _ _ _ _ (Rle_abs a) (Rle_abs b)).
Qed.

Lemma Rabs_triang_inv `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) : Rabs a - Rabs b ≤ Rabs (a - b).
Proof.
  refine (Rle_rewrite_l (ap (fun w => Rabs w - Rabs b) _)
            (Rle_rewrite_r _ (Rplus_le_compat_r _ _ (- Rabs b) (Rabs_triang (a - b) b))));
    cring_paths.
Qed.

Lemma Rabs_triang_inv2 `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) : Rabs (Rabs a - Rabs b) ≤ Rabs (a - b).
Proof.
  apply Rabs_le.
  - refine (Rle_rewrite_l (ap Ropp (Rabs_minus_sym b a))
              (Rle_rewrite_r _ (Ropp_le_contravar _ _ (Rabs_triang_inv b a)))).
    cring_paths.
  - exact (Rabs_triang_inv a b).
Qed.

(** * 3. Squares *)

Lemma Rabs_square `{lem : ExcludedMiddle} `{ua : Univalence} (x : R) : Rabs x * Rabs x = x * x.
Proof. exact ((Rabs_mult x x)^ @ Rabs_pos_eq _ (Rle_0_sqr x)). Qed.

(** [a² ≤ b²] from [|a| ≤ b]. *)
Lemma sq_le_of_abs_le `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) (h : Rabs a ≤ b) : a * a ≤ b * b.
Proof.
  rewrite <- Rabs_square.
  pose proof (Rabs_pos a) as p.
  exact (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ p h)
           (Rmult_le_compat_r _ _ _ (Rle_trans _ _ _ p h) h)).
Qed.

Lemma sqr_le_of_abs `{lem : ExcludedMiddle} `{ua : Univalence}
  (a d : R) (ha : 0 ≤ a) (h : a ≤ Rabs d) : a * a ≤ d * d.
Proof.
  refine (Rle_rewrite_r ((Rabs_mult d d)^ @ Rabs_pos_eq _ (Rle_0_sqr d)) _).
  exact (Rle_trans _ _ _ (Rmult_le_compat_r _ _ _ ha h)
           (Rmult_le_compat_l _ _ _ (Rabs_pos d) h)).
Qed.

(** [a² < b²] from [|a| < b]. *)
Lemma sqr_lt_of_abs_lt `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) (h : Rabs a < b) : a * a < b * b.
Proof.
  rewrite <- Rabs_square.
  pose proof (Rabs_pos a) as p.
  exact (Rle_lt_trans _ _ _ (Rmult_le_compat_l _ _ _ p (Rlt_le_incl _ _ h))
           (Rmult_lt_compat_r _ _ _ (Rle_lt_trans _ _ _ p h) h)).
Qed.

(** Squaring is strictly increasing on the non-negative reals. *)
Lemma sqr_lt_compat `{ua : Univalence} (a b : R) (ha : 0 ≤ a) (h : a < b) : a * a < b * b.
Proof.
  destruct ha as [ha | e].
  - exact (Rlt_trans _ _ _ (Rmult_lt_compat_l a a b ha h)
             (Rmult_lt_compat_r b a b (Rlt_trans 0 a b ha h) h)).
  - destruct e. refine (Rlt_rewrite_l _ (Rmult_lt_0_compat b b h h)). cring_paths.
Qed.

(** [|x| < e] from [x² < e²], for [e > 0]. *)
Lemma abs_lt_of_sqr_lt `{lem : ExcludedMiddle} `{ua : Univalence}
  (x e : R) (he : 0 < e) (h : x * x < e * e) : Rabs x < e.
Proof.
  destruct (Rle_lt_dec e (Rabs x)) as [l | l]; [| exact l].
  exact (Empty_rec (Rlt_not_le _ _ h (sqr_le_of_abs e x (Rlt_le_incl _ _ he) l))).
Qed.

(** [a < b] from [a² < b²], for [b > 0]. *)
Lemma lt_of_sqr_lt `{ua : Univalence} (a b : R) (hb : 0 < b) (h : a * a < b * b) : a < b.
Proof.
  assert (p : b * b - a * a = (b - a) * (b + a)) by cring_paths.
  destruct (Rmult_pos_apart (b - a) (b + a) (Rlt_rewrite_r p (Rlt_minus_pos _ _ h))) as [n | q].
  - assert (r : - (b - a) = a - b) by cring_paths.
    pose proof (lt_of_sub_pos _ _ (Rlt_rewrite_r r (Ropp_lt_0 _ n))) as ba.
    exact (Empty_rec (Rlt_asym _ _ h (sqr_lt_compat b a (inl hb) ba))).
  - exact (lt_of_sub_pos _ _ q).
Qed.

Lemma abs_mult_le_squares `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) : Rabs (a * b) ≤ a * a + b * b.
Proof.
  rewrite Rabs_mult, <- ((Rabs_mult a a)^ @ Rabs_pos_eq _ (Rle_0_sqr a)),
    <- ((Rabs_mult b b)^ @ Rabs_pos_eq _ (Rle_0_sqr b)).
  refine (Rle_trans _ _ _ (Rle_plus_nonneg _ _ (Rmult_le_pos _ _ (Rabs_pos a) (Rabs_pos b))) _).
  refine (Rle_rewrite_l _ (Rle_rewrite_r _ (Rplus_le_compat_r _ _ (Rabs a * Rabs b + Rabs a * Rabs b)
                                              (Rle_0_sqr (Rabs a - Rabs b))))); cring_paths.
Qed.
