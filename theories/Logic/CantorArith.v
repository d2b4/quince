(** Arithmetic on the ordinal notations of [CantorNormalForm]:
    addition, the power [ω^a], the successor and the maximum. Each
    keeps normal forms normal. The order is total on all terms
    ([cnf_trichotomy]), so addition is strictly monotone in its right
    argument on all terms, not only on normal forms
    ([cnf_lt_add_r]); hence [a ≤ a + b] ([cnf_le_add_r]) and
    [a < a + 1]. Two powers below [ω^a] add to a term below it
    ([cnf_omega_pow_add_lt]). These are the laws the cut elimination
    of Gentzen's consistency proof uses on heights of derivations.

    Original. Bryce and Goré, "A formally verified constructive proof
    of the consistency of Peano arithmetic using ordinal assignments",
    arXiv 2603.00487v1 (2026), section 2.2, p. 10, list the operations
    the proof needs (successor, addition, exponentiation, maximum,
    among others) and omit their definitions; the definitions and
    proofs here are written fresh on [CantorNormalForm]'s terms.

    Contents:
    1. Trichotomy and the non-strict order
    2. Addition, powers of ω, successor and maximum
    3. Normal forms preserved
    4. Monotonicity

    Layer: Logic.
    Dependencies: CantorNormalForm, CantorWellFounded; HoTT Basics,
    Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Logic Require Import CantorNormalForm CantorWellFounded.

Local Open Scope nat_scope.

(** * 1. Trichotomy and the non-strict order *)

(** The lexicographic order is total on all terms, normal or not. *)
Lemma cnf_trichotomy (x y : cnf) : cnf_lt x y + (x = y) + cnf_lt y x.
Proof.
  revert y; induction x as [|a IHa n b IHb]; intros [|a' n' b'].
  - left; right; reflexivity.
  - left; left; reflexivity.
  - right; reflexivity.
  - destruct (IHa a') as [[l|p]|l].
    + left; left; exact (cnf_lt_cons_exponent l).
    + destruct p. destruct (nat_trichotomy n n') as [[k|q]|k].
      * left; left; exact (cnf_lt_cons_coeff k).
      * destruct q. destruct (IHb b') as [[l|q]|l].
        -- left; left; exact (cnf_lt_cons_tail l).
        -- destruct q; left; right; reflexivity.
        -- right; exact (cnf_lt_cons_tail l).
      * right; exact (cnf_lt_cons_coeff k).
    + right; exact (cnf_lt_cons_exponent l).
Qed.

Lemma cnf_lt_asym {x y : cnf} : cnf_lt x y -> cnf_ltb y x = false.
Proof.
  intro h. recall (cnf_ltb y x) as c eqn:e. rewrite e.
  destruct c; [|reflexivity].
  destruct (cnf_lt_irrefl _ (cnf_lt_trans _ _ _ h e)).
Qed.

Lemma cnf_lt_ne {x y : cnf} : cnf_lt x y -> x <> y.
Proof.
  intros h p. destruct p. exact (cnf_lt_irrefl _ h).
Qed.

Definition cnf_le (x y : cnf) : Type := cnf_lt x y + (x = y).

Lemma cnf_le_refl (x : cnf) : cnf_le x x.
Proof.
  right; reflexivity.
Qed.

Lemma cnf_lt_le_trans {x y z : cnf} : cnf_lt x y -> cnf_le y z -> cnf_lt x z.
Proof.
  intros h [l|p]; [exact (cnf_lt_trans _ _ _ h l)|destruct p; exact h].
Qed.

Lemma cnf_le_lt_trans {x y z : cnf} : cnf_le x y -> cnf_lt y z -> cnf_lt x z.
Proof.
  intros [l|p] h; [exact (cnf_lt_trans _ _ _ l h)|destruct p; exact h].
Qed.

Lemma cnf_le_trans {x y z : cnf} : cnf_le x y -> cnf_le y z -> cnf_le x z.
Proof.
  intros h [l|p]; [left; exact (cnf_le_lt_trans h l)|destruct p; exact h].
Qed.

(** * 2. Addition, powers of ω, successor and maximum *)

(** [(ω^a·(n+1) + b) + (ω^a'·(n'+1) + b')] absorbs the left summand
    when [a < a'], adds the coefficients when [a = a'], and otherwise
    adds into the tail. *)
Fixpoint cnf_add (x y : cnf) : cnf
  := match x with
     | cnf_zero => y
     | cnf_cons a n b =>
         match y with
         | cnf_zero => x
         | cnf_cons a' n' b' =>
             if cnf_ltb a a' then y
             else if dec_paths a a' then cnf_cons a (S (n + n')) b'
             else cnf_cons a n (cnf_add b y)
         end
     end.

Definition cnf_omega_pow (a : cnf) : cnf := cnf_cons a 0 cnf_zero.

Definition cnf_succ (x : cnf) : cnf := cnf_add x (cnf_fin 0).

Definition cnf_max (x y : cnf) : cnf := if cnf_ltb x y then y else x.

(** 2 + 3 = 5, 1 + ω = ω, ω + 1, ω·2 + ω^2 = ω^2, and ω^2 + ω·3 + ω = ω^2 + ω·4. *)
Example cnf_add_fin_fin : cnf_add (cnf_fin 1) (cnf_fin 2) = cnf_fin 4
  := idpath.
Example cnf_add_one_omega : cnf_add (cnf_fin 0) cnf_omega = cnf_omega
  := idpath.
Example cnf_succ_omega
  : cnf_succ cnf_omega = cnf_cons (cnf_fin 0) 0 (cnf_fin 0)
  := idpath.
Example cnf_add_absorb
  : cnf_add (cnf_cons (cnf_fin 0) 1 cnf_zero) (cnf_omega_pow (cnf_fin 1))
    = cnf_omega_pow (cnf_fin 1)
  := idpath.
Example cnf_add_tail
  : cnf_add (cnf_cons (cnf_fin 1) 0 (cnf_cons (cnf_fin 0) 2 cnf_zero)) cnf_omega
    = cnf_cons (cnf_fin 1) 0 (cnf_cons (cnf_fin 0) 3 cnf_zero)
  := idpath.
Example cnf_max_fin : cnf_max (cnf_fin 3) cnf_omega = cnf_omega
  := idpath.

Lemma cnf_add_zero_r (x : cnf) : cnf_add x cnf_zero = x.
Proof.
  destruct x; reflexivity.
Qed.

(** The three cases of adding two nonzero terms. *)
Lemma cnf_add_cons_lt {a n b a' n' b'} (l : cnf_lt a a')
  : cnf_add (cnf_cons a n b) (cnf_cons a' n' b') = cnf_cons a' n' b'.
Proof.
  cbn. rewrite l. reflexivity.
Qed.

Lemma cnf_add_cons_eq {a n b n' b'}
  : cnf_add (cnf_cons a n b) (cnf_cons a n' b') = cnf_cons a (S (n + n')) b'.
Proof.
  cbn. rewrite cnf_ltb_irrefl.
  destruct (dec_paths a a) as [_|h]; [reflexivity|destruct (h idpath)].
Qed.

Lemma cnf_add_cons_gt {a n b a' n' b'} (l : cnf_lt a' a)
  : cnf_add (cnf_cons a n b) (cnf_cons a' n' b')
    = cnf_cons a n (cnf_add b (cnf_cons a' n' b')).
Proof.
  cbn. rewrite (cnf_lt_asym l).
  destruct (dec_paths a a') as [p|_]; [destruct (cnf_lt_ne l p^)|reflexivity].
Qed.

(** Finite ordinals add as numbers: [(n+1) + (m+1) = (n+m+1) + 1]. *)
Lemma cnf_add_fin (n m : nat) : cnf_add (cnf_fin n) (cnf_fin m) = cnf_fin (S (n + m)).
Proof.
  exact cnf_add_cons_eq.
Qed.

Lemma cnf_le_max_l (x y : cnf) : cnf_le x (cnf_max x y).
Proof.
  unfold cnf_max. recall (cnf_ltb x y) as c eqn:e. rewrite e.
  destruct c; [left; exact e|apply cnf_le_refl].
Qed.

Lemma cnf_le_max_r (x y : cnf) : cnf_le y (cnf_max x y).
Proof.
  unfold cnf_max. recall (cnf_ltb x y) as c eqn:e. rewrite e.
  destruct c; [apply cnf_le_refl|].
  destruct (cnf_trichotomy x y) as [[l|p]|l].
  - destruct (false_ne_true (e^ @ l)).
  - destruct p; apply cnf_le_refl.
  - left; exact l.
Qed.

(** * 3. Normal forms preserved *)

(** A sum is below [ω^a] when both summands are. *)
Lemma cnf_below_add {b y a : cnf}
  : cnf_below b a = true -> cnf_below y a = true -> cnf_below (cnf_add b y) a = true.
Proof.
  destruct b as [|c k d], y as [|c' k' d']; intros hb hy; try assumption.
  destruct (cnf_trichotomy c c') as [[l|p]|l].
  - rewrite (cnf_add_cons_lt l). exact hy.
  - destruct p. rewrite cnf_add_cons_eq. exact hb.
  - rewrite (cnf_add_cons_gt l). exact hb.
Qed.

Lemma cnf_nf_add {x y : cnf}
  : cnf_nf x = true -> cnf_nf y = true -> cnf_nf (cnf_add x y) = true.
Proof.
  revert y; induction x as [|a _ n b IHb]; intros [|a' n' b'] hx hy;
    try assumption.
  destruct (cnf_nf_cons_inv hx) as [[ha hb] hba].
  destruct (cnf_nf_cons_inv hy) as [[ha' hb'] hba'].
  destruct (cnf_trichotomy a a') as [[l|p]|l].
  - rewrite (cnf_add_cons_lt l). exact hy.
  - destruct p. rewrite cnf_add_cons_eq. cbn. rewrite ha, hb'. exact hba'.
  - rewrite (cnf_add_cons_gt l). cbn. rewrite ha, (IHb _ hb hy).
    exact (cnf_below_add (y := cnf_cons a' n' b') hba l).
Qed.

Lemma cnf_nf_omega_pow {a : cnf} : cnf_nf a = true -> cnf_nf (cnf_omega_pow a) = true.
Proof.
  intro h. cbn. rewrite h. reflexivity.
Qed.

Lemma cnf_nf_succ {x : cnf} : cnf_nf x = true -> cnf_nf (cnf_succ x) = true.
Proof.
  intro h. exact (cnf_nf_add (y := cnf_fin 0) h idpath).
Qed.

Lemma cnf_nf_max {x y : cnf}
  : cnf_nf x = true -> cnf_nf y = true -> cnf_nf (cnf_max x y) = true.
Proof.
  unfold cnf_max. destruct (cnf_ltb x y); intros hx hy; assumption.
Qed.

(** * 4. Monotonicity *)

(** Adding on the left keeps a strict inequality, on all terms. *)
Lemma cnf_lt_add_r (z x y : cnf) : cnf_lt x y -> cnf_lt (cnf_add z x) (cnf_add z y).
Proof.
  revert x y; induction z as [|c _ k d IHd]; intros x y h; [exact h|].
  destruct y as [|b m e]; [destruct (cnf_lt_zero _ h)|].
  destruct x as [|a l f].
  - (* [z < z + y] *)
    rewrite cnf_add_zero_r.
    destruct (cnf_trichotomy c b) as [[cb|p]|cb].
    + rewrite (cnf_add_cons_lt cb). exact (cnf_lt_cons_exponent cb).
    + destruct p. rewrite cnf_add_cons_eq. apply cnf_lt_cons_coeff. exact _.
    + rewrite (cnf_add_cons_gt cb). apply cnf_lt_cons_tail.
      exact (transport (fun w => cnf_lt w _) (cnf_add_zero_r d) (IHd _ _ h)).
  - destruct (cnf_trichotomy c a) as [[ca|p]|ca].
    + assert (cb : cnf_lt c b).
      { destruct (cnf_lt_cons_inv h) as [ab|[p _]];
          [exact (cnf_lt_trans _ _ _ ca ab)|destruct p; exact ca]. }
      rewrite (cnf_add_cons_lt ca), (cnf_add_cons_lt cb). exact h.
    + destruct p. rewrite cnf_add_cons_eq.
      destruct (cnf_lt_cons_inv h) as [cb|[p hm]].
      * rewrite (cnf_add_cons_lt cb). exact (cnf_lt_cons_exponent cb).
      * destruct p. rewrite cnf_add_cons_eq.
        destruct hm as [lm|[q t]].
        -- exact (cnf_lt_cons_coeff (lt_succ (nat_add_l_strictly_monotone k lm))).
        -- destruct q. exact (cnf_lt_cons_tail t).
    + rewrite (cnf_add_cons_gt ca).
      destruct (cnf_trichotomy c b) as [[cb|p]|cb].
      * rewrite (cnf_add_cons_lt cb). exact (cnf_lt_cons_exponent cb).
      * destruct p. rewrite cnf_add_cons_eq.
        exact (cnf_lt_cons_coeff (leq_succ (leq_add_r k m))).
      * rewrite (cnf_add_cons_gt cb). exact (cnf_lt_cons_tail (IHd _ _ h)).
Qed.

Lemma cnf_le_add_r (x y : cnf) : cnf_le x (cnf_add x y).
Proof.
  destruct y as [|a n b].
  - rewrite cnf_add_zero_r. apply cnf_le_refl.
  - left. exact (transport (fun w => cnf_lt w _) (cnf_add_zero_r x)
                   (cnf_lt_add_r x cnf_zero (cnf_cons a n b) idpath)).
Qed.

Lemma cnf_lt_succ (x : cnf) : cnf_lt x (cnf_succ x).
Proof.
  exact (transport (fun w => cnf_lt w _) (cnf_add_zero_r x)
           (cnf_lt_add_r x cnf_zero (cnf_fin 0) idpath)).
Qed.

Lemma cnf_le_add_mono_r {z x y : cnf} : cnf_le x y -> cnf_le (cnf_add z x) (cnf_add z y).
Proof.
  intros [l|p]; [left; exact (cnf_lt_add_r z x y l)|destruct p; apply cnf_le_refl].
Qed.

Lemma cnf_lt_omega_pow {a b : cnf}
  : cnf_lt a b -> cnf_lt (cnf_omega_pow a) (cnf_omega_pow b).
Proof.
  exact cnf_lt_cons_exponent.
Qed.

(** Two powers of ω below [ω^a] add to a term below [ω^a]. *)
Lemma cnf_omega_pow_add_lt {a b c : cnf}
  : cnf_lt b a -> cnf_lt c a
    -> cnf_lt (cnf_add (cnf_omega_pow b) (cnf_omega_pow c)) (cnf_omega_pow a).
Proof.
  intros hb hc. unfold cnf_omega_pow.
  destruct (cnf_trichotomy b c) as [[l|p]|l].
  - rewrite (cnf_add_cons_lt l). exact (cnf_lt_cons_exponent hc).
  - destruct p. rewrite cnf_add_cons_eq. exact (cnf_lt_cons_exponent hb).
  - rewrite (cnf_add_cons_gt l). exact (cnf_lt_cons_exponent hb).
Qed.
