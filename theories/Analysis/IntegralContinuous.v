(** Continuous functions are integrable: under [ExcludedMiddle], a
    function continuous at every point of [a, b] is Darboux integrable
    there. For [eps], uniform continuity gives a modulus [d] for
    [e = eps / (2 (b - a) + 1)]; on the partition of [a, b] into
    [N] equal pieces of length [h < d], the constants [f x - e] and
    [f x + e] at the left end [x] of each piece bound [f] below and
    above on it, so the upper and lower sums differ by
    [2 e (b - a) < eps]. No infimum or supremum on a piece is needed.

    Original. The statement follows Rocq Stdlib's RiemannInt.v
    ([continuity_implies_RiemannInt], rocq-stdlib 9.1.0), whose proof
    goes through step functions; nothing is copied.

    Contents:
    1. Equally spaced partitions
    2. Continuous functions are integrable

    Layer: Analysis.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs Dist.
From Quince.Analysis Require Import Sequences ExtremeValue UniformContinuity DarbouxSums Integral.
From Quince.Numbers Require Import Linarith.
Local Open Scope hierarchy_scope.

(** * 1. Equally spaced partitions *)

Lemma piece_dist `{lem : ExcludedMiddle} `{ua : Univalence}
  (a h y : R) : 0 ≤ h -> a ≤ y -> y ≤ a + h -> Rdist y a ≤ h.
Proof.
  intros hh h1 h2. apply Rabs_le.
  - refine (Rle_trans _ 0 _ (Ropp_le_0 _ hh) _).
    refine (Rle_rewrite_l (x := a - a) _ (Rplus_le_compat_r _ _ _ h1)). cring_paths.
  - refine (Rle_rewrite_r (y := a + h - a) _ (Rplus_le_compat_r _ _ _ h2)). cring_paths.
Qed.

(** [n] pieces of length [h] from [a] to [b], with [f] within [e] of
    its value at the left end of each piece. *)
Lemma equal_pieces `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : R -> R) (e h lo hi : R) (hh : 0 ≤ h)
  (hf : forall y z, lo ≤ y -> y ≤ hi -> lo ≤ z -> z ≤ hi -> Rdist y z ≤ h
        -> Rdist (f y) (f z) < e)
  : forall (n : nat) (a b : R), lo ≤ a -> b ≤ hi -> b = a + INR n * h
    -> {s : R & {S : R & prod (prod (lower_sum f a b s) (upper_sum f a b S))
                                 (S - s = 2 * e * (INR n * h))}}.
Proof.
  intro n. induction n as [| n IH]; intros a b la bh p.
  - assert (q : b = a) by (rewrite p; change (INR 0) with (0 : R); cring_paths).
    destruct q^. exists 0, 0. refine (lower_nil a, upper_nil a, _).
    change (INR 0) with (0 : R). cring_paths.
  - change (INR (S n)) with (1 + INR n) in p.
    assert (hb : a + h ≤ b).
    { refine (Rle_rewrite_r p^ (Rle_rewrite_r (y := a + h + INR n * h) _ _)); [cring_paths |].
      exact (Rle_plus_nonneg _ _ (Rmult_le_pos _ _ (INR_nonneg n) hh)). }
    assert (ha : a ≤ a + h) by exact (Rle_plus_nonneg _ _ hh).
    assert (near : forall y, a ≤ y -> y ≤ a + h -> Rdist (f y) (f a) < e).
    { intros y h1 h2.
      refine (hf y a (Rle_trans _ _ _ la h1) (Rle_trans _ _ _ h2 (Rle_trans _ _ _ hb bh)) la
                (Rle_trans _ _ _ ha (Rle_trans _ _ _ hb bh)) (piece_dist a h y hh h1 h2)). }
    destruct (IH (a + h) b (Rle_trans _ _ _ la ha) bh ltac:(rewrite p; cring_paths))
      as [s [T [[hs hT] d]]].
    exists ((f a - e) * (a + h - a) + s), ((f a + e) * (a + h - a) + T).
    refine (lower_cons a (a + h) b (f a - e) s ha
              (fun y h1 h2 => Rlt_le_incl _ _ (fst (Rdist_lt_bounds _ _ _ (near y h1 h2)))) hs,
            upper_cons a (a + h) b (f a + e) T ha
              (fun y h1 h2 => Rlt_le_incl _ _ (snd (Rdist_lt_bounds _ _ _ (near y h1 h2)))) hT, _).
    change (INR (S n)) with (1 + INR n).
    transitivity (2 * e * h + (T - s)); [cring_paths |]. rewrite d. cring_paths.
Qed.

(** * 2. Continuous functions are integrable *)

(** A number of equal pieces making each shorter than [d]. *)
Lemma pieces_shorter `{lem : ExcludedMiddle} `{ua : Univalence} (a b d : R) : a ≤ b -> 0 < d
  -> merely {N : nat & prod (0 < INR N) ((b - a) / INR N < d)}.
Proof.
  intros hab hd. refine (Trunc_functor (-1) _ (archimedes ((b - a) / d))). intros [n hn].
  exists (S n). pose proof (INR_S_pos n) as hN. refine (hN, _).
  assert (hn' : (b - a) / d < INR (S n)).
  { refine (Rlt_le_trans _ _ _ hn _). change (INR (S n)) with (1 + INR n).
    refine (Rle_rewrite_r (Rplus_comm _ _) (Rle_plus_nonneg _ _ (Rlt_le_incl _ _ Rlt_0_1))). }
  pose proof (Rmult_lt_compat_r _ _ _ (Rdiv_pos d (INR (S n)) hd hN) hn') as H.
  refine (Rlt_rewrite_l _ (Rlt_rewrite_r _ H)); cfield_lra.
Qed.

Lemma two_L_plus_1_pos `{lem : ExcludedMiddle} `{ua : Univalence} (L : R) : 0 ≤ L -> 0 < 2 * L + 1.
Proof. intro. linarith. Qed.

Lemma eps_split `{lem : ExcludedMiddle} `{ua : Univalence} (eps L : R) : 0 < eps -> 0 ≤ L
  -> prod (0 < eps / (2 * L + 1)) (2 * (eps / (2 * L + 1)) * L < eps).
Proof.
  intros he hL. pose proof Rlt_0_2 as H2.
  pose proof (two_L_plus_1_pos L hL) as hK.
  pose proof (Rdiv_pos _ _ he hK) as he'. refine (he', _).
  refine (Rlt_rewrite_l (x := eps / (2 * L + 1) * (2 * L)) _ _); [cring_paths |].
  refine (Rlt_rewrite_r (y := eps / (2 * L + 1) * (2 * L + 1)) _ _); [cfield_lra |].
  exact (Rmult_lt_compat_l _ _ _ he' (Rlt_plus_pos _ _ Rlt_0_1)).
Qed.

Section Continuous.

  Theorem continuity_implies_RiemannInt `{lem : ExcludedMiddle} `{ua : Univalence}
    (f : R -> R) (a b : R) (hab : a ≤ b)
    (hc : continuous_on f a b) : Riemann_integrable f a b.
  Proof.
    intros eps he.
    assert (hL : 0 ≤ b - a).
    { refine (Rle_rewrite_l (x := a - a) _ (Rplus_le_compat_r _ _ _ hab)). cring_paths. }
    destruct (eps_split eps (b - a) he hL) as [he' hlt].
    pose proof (two_L_plus_1_pos _ hL) as hK.
    refine (Trunc_rec _ (Heine_cor2 f a b hc _ he')). intros [d [hd hmod]].
    refine (Trunc_rec _ (pieces_shorter a b d hab hd)). intros [N [hN hNd]].
    pose proof (Rmult_le_pos _ _ hL (Rlt_le_incl _ _ (Rinv_pos _ hN))) as hh.
    destruct (equal_pieces f _ ((b - a) / INR N) a b hh
                (fun y z h1 h2 h3 h4 h5 => hmod y z h1 h2 h3 h4 (Rle_lt_trans _ _ _ h5 hNd))
                N a b (Rle_refl a) (Rle_refl b) ltac:(cfield_lra)) as [s [S [[hs hS] p]]].
    apply tr. exists s, S. refine (hs, hS, _).
    refine (Rlt_rewrite_l (p @ _)^ hlt). cfield_lra.
  Qed.

End Continuous.

Example equal_pieces_const `{lem : ExcludedMiddle} `{ua : Univalence} (c : R)
  : {s : R & {S : R & prod (prod (lower_sum (fun _ => c) 0 0 s) (upper_sum (fun _ => c) 0 0 S))
                           (S - s = 2 * 1 * (INR 0 * 0))}}.
Proof.
  refine (equal_pieces (fun _ => c) 1 0 0 0 (Rle_refl 0) (fun y z _ _ _ _ _ => _)
            0 0 0 (Rle_refl 0) (Rle_refl 0) _).
  - exact (Rlt_rewrite_l (Rdist_eq c)^ Rlt_0_1).
  - change (INR 0) with (0 : R). cring_paths.
Qed.
