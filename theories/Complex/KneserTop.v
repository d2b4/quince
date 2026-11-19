(** The largest term of [a i * r ^ i] as the radius [r] falls by threes, for
    Kneser's proof of the fundamental theorem of algebra: an exact maximum
    ([exists_top]), the index falling with the radius ([top_step]) until it holds
    still ([top_stable]), and a first radius ([top_init]).

    Original, following H. Geuvers, F. Wiedijk and J. Zwanenburg, "A Constructive
    Proof of the Fundamental Theorem of Algebra without Using the Rationals",
    authors' preprint of the TYPES 2000 paper, Lemma 2 (Key Lemma, p. 7), read on
    the rendered page. They take a maximum "up to [eps]", since their [<] is only
    cotransitive; here [<] is decidable, so the maximum is exact. Instead of their
    sequences [k_j] and [r_j], [top_stable] is an induction on the bound for the
    index, which falls within every two steps.

    Contents:
    1. The largest term
    2. Scaling the radius by three
    3. Choosing the first radius

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Spaces.Nat.Core.
From Quince.Hierarchy Require Import Notations Ring CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Pow.
From Quince.Numbers Require Import Linarith.
From Quince.Analysis Require Import Complex ComplexModulus ComplexSeries.
From Quince.Complex Require Import CRoot.
Local Open Scope hierarchy_scope.

(** * 1. The largest term *)

(** [k] is an index in [1, ..., n] where the term [a i * s ^ i] is largest. *)
Definition IsTop (a : nat -> R) (n : nat) (s : R) (k : nat) : Type
  := ((1 <= k)%nat * (k <= n)%nat
      * (forall i, (1 <= i)%nat -> (i <= n)%nat -> a i * pow s i ≤ a k * pow s k))%type.

Example IsTop_one `{ua : Univalence} : IsTop (fun _ => 1) 1 1 1.
Proof.
  refine (leq_refl _, leq_refl _, fun i _ _ => _).
  rewrite !pow_1_l. exact (Rle_refl _).
Qed.

Lemma exists_top `{lem : ExcludedMiddle} `{ua : Univalence} (f : nat -> R) (m : nat)
  : {k : nat & ((1 <= k)%nat * (k <= S m)%nat
      * (forall i, (1 <= i)%nat -> (i <= S m)%nat -> f i ≤ f k))%type}.
Proof.
  induction m as [| m [k [[h1 h2] B]]].
  - refine (1%nat; (leq_refl _, leq_refl _, fun i h1 h2 => _)).
    destruct (leq_succ_dichotomy h2) as [e | l].
    + rewrite e. exact (Rle_refl _).
    + destruct (not_lt_zero_r _ (leq_trans h1 l)).
  - destruct (Rlt_trichotomy (f k) (f (S (S m)))) as [[l | e] | g].
    + refine (S (S m); (leq_succ (leq_zero_l _), leq_refl _, fun i h3 h4 => _)).
      destruct (leq_succ_dichotomy h4) as [e | l'].
      * rewrite e. exact (Rle_refl _).
      * exact (Rle_trans _ _ _ (B i h3 l') (Rlt_le_incl _ _ l)).
    + refine (k; (h1, leq_succ_r h2, fun i h3 h4 => _)).
      destruct (leq_succ_dichotomy h4) as [e' | l'].
      * rewrite e', <- e. exact (Rle_refl _).
      * exact (B i h3 l').
    + refine (k; (h1, leq_succ_r h2, fun i h3 h4 => _)).
      destruct (leq_succ_dichotomy h4) as [e' | l'].
      * rewrite e'. exact (Rlt_le_incl _ _ g).
      * exact (B i h3 l').
Qed.

(** * 2. Scaling the radius by three *)

Lemma Rlt_0_3 `{lem : ExcludedMiddle} `{ua : Univalence} : (0 : R) < 3.
Proof. linarith. Qed.

Lemma pow3_pos `{lem : ExcludedMiddle} `{ua : Univalence} (d : nat) : 0 < pow 3 d.
Proof. exact (pow_lt _ _ Rlt_0_3). Qed.

Lemma one_le_pow3 `{lem : ExcludedMiddle} `{ua : Univalence} (d : nat) : 1 ≤ pow 3 d.
Proof. refine (pow_R1_Rle _ _ _). linarith. Qed.

Lemma pow_3_mult `{ua : Univalence} (u : R) (i : nat) : pow (3 * u) i = pow 3 i * pow u i.
Proof. exact (pow_mult_distrib _ _ _). Qed.

Lemma leq_witness {m n : nat} (h : (m <= n)%nat) : {d : nat & (m + d)%nat = n}.
Proof.
  destruct (equiv_leq_add m n h) as [d e].
  exact (d; (nat_add_comm _ _ @ e)).
Defined. (* data: the witness is the index in [top_step] *)

Section Scale.

  Lemma term_nonneg `{ua : Univalence}
      (a : nat -> R) (hpos : forall i, 0 ≤ a i) (u : R) (hu : 0 < u) (i : nat) : 0 ≤ a i * pow u i.
  Proof. exact (Rmult_le_pos _ _ (hpos i) (pow_le _ _ (Rlt_le_incl _ _ hu))). Qed.

  (** From the top at [3 * u] to an index above [k], at [u]. *)
  Lemma top_above `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (u : R)
      (k d : nat) (h : a (k + d)%nat * pow (3 * u) (k + d)%nat ≤ a k * pow (3 * u) k)
    : pow 3 d * (a (k + d)%nat * pow u (k + d)%nat) ≤ a k * pow u k.
  Proof.
    rewrite !pow_3_mult, pow_plus in h.
    refine (Rmult_le_reg_l _ _ _ (pow3_pos k) _).
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ h)).
    all: cring_paths.
  Qed.

  (** From the top at [u] to an index below [k], at [3 * u]. *)
  Lemma top_below `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (u : R) (i d : nat) (h : a i * pow u i ≤ a (i + d)%nat * pow u (i + d)%nat)
    : pow 3 d * (a i * pow (3 * u) i) ≤ a (i + d)%nat * pow (3 * u) (i + d)%nat.
  Proof.
    rewrite !pow_3_mult, pow_plus.
    pose proof (Rmult_le_compat_l _ _ _
      (Rlt_le_incl _ _ (Rmult_lt_0_compat _ _ (pow3_pos i) (pow3_pos d))) h) as K.
    refine (Rle_rewrite_l _ (Rle_rewrite_r _ K)).
    all: cring_paths.
  Qed.

  (** The top at [3 * u] gives a top at [u] with no larger index. *)
  Lemma top_step `{lem : ExcludedMiddle} `{ua : Univalence}
      (a : nat -> R) (hpos : forall i, 0 ≤ a i) (u : R) (hu : 0 < u)
      (n k : nat) (hk : IsTop a n (3 * u) k)
    : {k' : nat & ((k' <= k)%nat * IsTop a n u k')%type}.
  Proof.
    destruct hk as [[h1 h2] B].
    destruct k as [| k].
    { destruct (not_lt_zero_r _ h1). }
    destruct (exists_top (fun i => a i * pow u i) k) as [k' [[h3 h4] M]].
    refine (k'; (h4, (h3, leq_trans h4 h2, fun i hi hn => _))).
    destruct (leq_dichotomy i (S k)) as [l | l].
    { exact (M i hi l). }
    destruct (leq_witness (leq_succ_l l : ((S k) <= i)%nat)) as [d e].
    refine (Rle_trans _ _ _ _ (M (S k) h1 (leq_refl _))).
    pose proof (top_above a u (S k) d) as T.
    rewrite <- e in hn.
    specialize (T (B _ (leq_trans h1 (leq_add_r _ _)) hn)).
    cbn beta. rewrite <- e.
    refine (Rle_trans _ _ _ _ T).
    pose proof (Rmult_le_compat_r _ _ _ (term_nonneg a hpos u hu ((S k) + d)%nat) (one_le_pow3 d)) as K.
    linarith.
  Qed.
End Scale.

Lemma Rdiv_3_mult `{lem : ExcludedMiddle} `{ua : Univalence} (s : R) : 3 * (s / 3) = s.
Proof.
  transitivity (3 * / 3 * s).
  { cring_paths. }
  rewrite (Rinv_l _ (Rlt_neq _ Rlt_0_3)). exact (Rmult_1_l _).
Qed.

Lemma top_two `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (hpos : forall i, 0 ≤ a i) (n : nat) (s : R) (k : nat)
    (hs : 0 < s) (hk : IsTop a n s k)
  : {u : R & {k' : nat & ((0 < u) * ((3 * (3 * u))%hierarchy = s) * (k' <= k)%nat
      * IsTop a n u k')%type}}.
Proof.
  pose proof (Rdiv_pos _ 3 hs Rlt_0_3) as h1.
  pose proof (Rdiv_pos _ 3 h1 Rlt_0_3) as h2.
  pose proof (Rdiv_3_mult s) as e1.
  pose proof (Rdiv_3_mult (s / 3)) as e2.
  destruct (top_step a hpos (s / 3) h1 n k (transport (fun x => IsTop a n x k) e1^ hk))
    as [k1 [l1 t1]].
  destruct (top_step a hpos (s / 3 / 3) h2 n k1 (transport (fun x => IsTop a n x k1) e2^ t1))
    as [k2 [l2 t2]].
  refine (s / 3 / 3; (k2; (h2, _, leq_trans l2 l1, t2))).
  rewrite e2. exact e1.
Qed.

(** Going down by nine at a time, the index falls until it holds still: the top
    at [u] is the top at [3 * (3 * u)], which is the starting radius divided by
    [J] threes for some [J <= m + m]. *)
Lemma top_stable `{lem : ExcludedMiddle} `{ua : Univalence}
    (a : nat -> R) (hpos : forall i, 0 ≤ a i) (n m : nat)
  : forall (s : R) (k : nat), 0 < s -> IsTop a n s k -> (k <= S m)%nat
    -> {u : R & {J : nat & {k' : nat & ((0 < u) * (J <= m + m)%nat
         * ((pow 3 J * (3 * (3 * u)))%hierarchy = s) * IsTop a n u k'
         * IsTop a n (3 * (3 * u))%hierarchy k')%type}}}.
Proof.
  induction m as [| m IH]; intros s k hs hk hb;
    destruct (top_two a hpos n s k hs hk) as [u [k2 [[[hu eu] l] t]]];
    destruct (dec_paths k2 k) as [e | ne].
  1,3: refine (u; (0%nat; (k; (hu, leq_zero_l _, _, _, _)))).
  1,4: rewrite eu; exact (Rmult_1_l _).
  1,3: rewrite <- e; exact t.
  1,2: rewrite eu; exact hk.
  - destruct (ne (leq_antisym l (leq_trans hb (fst (fst t))))).
  - assert (lt2 : (k2 <= S m)%nat).
    { exact (equiv_leq_succ _ _ (leq_trans
        (fst lt_iff_not_geq (fun g => ne (leq_antisym l g))) hb)). }
    destruct (IH u k2 hu t lt2) as [v [J [k' [[[[hv hJ] eJ] t1] t3]]]].
    refine (v; (2 + J; (k'; (hv, _, _, t1, t3))))%nat.
    + change (S (S J) <= S (m + S m))%nat. rewrite nat_add_succ_r.
      exact (leq_succ (leq_succ hJ)).
    + rewrite pow_plus, <- eu, <- eJ.
      rewrite pow_S, pow_1. cring_paths.
Qed.

(** * 3. Choosing the first radius *)

Lemma pow_lt_base `{ua : Univalence}
    (x y : R) (k : nat) (hx : 0 ≤ x) (l : x < y) : pow x (S k) < pow y (S k).
Proof.
  pose proof (Rle_lt_trans _ _ _ hx l) as hy.
  rewrite !pow_S.
  refine (Rle_lt_trans _ _ _ (Rmult_le_compat_l _ _ _ hx (pow_incr _ _ k hx (Rlt_le_incl _ _ l))) _).
  exact (Rmult_lt_compat_r _ _ _ (pow_lt _ k hy) l).
Qed.

Lemma R_pos_root `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (k : nat) (x : R) (hx : 0 < x)
  : {y : R & ((0 < y) * (pow y (S k) = x))%type}.
Proof.
  destruct (C_root_exists k (C_of_R x)) as [z e].
  pose proof (ap Cmod e) as E.
  rewrite Cmod_npow, Cmod_C_of_R, (Rabs_pos_eq _ (Rlt_le_incl _ _ hx)) in E.
  refine (Cmod z; (_, E)).
  destruct (Rlt_trichotomy 0 (Cmod z)) as [[l | e0] | g].
  - exact l.
  - rewrite <- e0, pow_S, ring_mult_0_l in E. rewrite E in hx. destruct (Rlt_irrefl _ hx).
  - destruct (Rlt_irrefl _ (Rlt_le_trans _ _ _ g (Cmod_nonneg z))).
Qed.

(** GWZ's invariant in their proof of Lemma 2, for the indices from [e] to
    [S m], in the exact form. *)
Lemma top_init `{lem : ExcludedMiddle} `{ua : Univalence}
    `{Funext} (a : nat -> R) (hpos : forall i, 0 ≤ a i) (m : nat)
    (han : a (S m) = 1) (b : R) (hb : 0 < b) (d : nat)
  : forall e, (e + d)%nat = S m -> (1 <= e)%nat
    -> {r : R & {k : nat & ((0 < r) * (1 <= k)%nat * (k <= S m)%nat
         * ((a k * pow r k)%hierarchy = b)
         * (forall l, (e <= l)%nat -> (l <= S m)%nat -> a l * pow r l ≤ b))%type}}.
Proof.
  induction d as [| d IH]; intros e he h1.
  - rewrite nat_add_zero_r in he. destruct he^.
    destruct (R_pos_root m b hb) as [r [hr er]].
    refine (r; (S m; (hr, h1, leq_refl _, _, fun l l1 l2 => _))).
    { rewrite han, er. exact (Rmult_1_l _). }
    rewrite (leq_antisym l2 l1), han, er, Rmult_1_l. exact (Rle_refl _).
  - assert (he' : (S e + d)%nat = S m).
    { rewrite <- he, nat_add_succ_r. reflexivity. }
    destruct (IH (S e) he' (leq_succ (leq_zero_l _))) as [r [k [[[[hr h2] h3] ek] B]]].
    assert (le' : (e <= S m)%nat).
    { rewrite <- he. exact (leq_add_r _ _). }
    assert (Below : forall r', 0 < r' -> r' ≤ r -> forall l, (S e <= l)%nat -> (l <= S m)%nat
              -> a l * pow r' l ≤ b).
    { intros r' h' lr l l1 l2.
      refine (Rle_trans _ _ _ (Rmult_le_compat_l _ _ _ (hpos l) _) (B l l1 l2)).
      exact (pow_incr _ _ _ (Rlt_le_incl _ _ h') lr). }
    destruct (Rlt_trichotomy b (a e * pow r e)) as [[g | eq0] | g'].
    + (* The term at [e] is too big: move the radius down to it. *)
      assert (ha : 0 < a e).
      { destruct (Rlt_trichotomy 0 (a e)) as [[x | x] | x].
        - exact x.
        - rewrite <- x, ring_mult_0_l in g. destruct (Rlt_irrefl _ (Rlt_trans _ _ _ g hb)).
        - destruct (Rlt_irrefl _ (Rlt_le_trans _ _ _ x (hpos e))). }
      destruct e as [| e'].
      { destruct (not_lt_zero_r _ h1). }
      destruct (R_pos_root e' (b / a (S e')) (Rdiv_pos _ _ hb ha)) as [r' [hr' er']].
      assert (Ee : a (S e') * pow r' (S e') = b).
      { rewrite er'. cfield_paths. exact (Rlt_neq _ ha). }
      assert (lr : r' ≤ r).
      { destruct (Rlt_trichotomy r r') as [[x | x] | x].
        - pose proof (pow_lt_base r r' e' (Rlt_le_incl _ _ hr) x) as K.
          pose proof (Rmult_lt_compat_l _ _ _ ha K) as K2.
          rewrite Ee in K2. destruct (Rlt_irrefl _ (Rlt_trans _ _ _ g K2)).
        - rewrite x. exact (Rle_refl _).
        - exact (Rlt_le_incl _ _ x). }
      refine (r'; (S e'; (hr', h1, le', Ee, fun l l1 l2 => _))).
      destruct (leq_dichotomy l (S e')) as [x | x].
      * rewrite (leq_antisym x l1), Ee. exact (Rle_refl _).
      * exact (Below r' hr' lr l x l2).
    + refine (r; (k; (hr, h2, h3, ek, fun l l1 l2 => _))).
      destruct (leq_dichotomy l e) as [x | x].
      * rewrite (leq_antisym x l1), <- eq0. exact (Rle_refl _).
      * exact (B l x l2).
    + refine (r; (k; (hr, h2, h3, ek, fun l l1 l2 => _))).
      destruct (leq_dichotomy l e) as [x | x].
      * rewrite (leq_antisym x l1). exact (Rlt_le_incl _ _ g').
      * exact (B l x l2).
Qed.
