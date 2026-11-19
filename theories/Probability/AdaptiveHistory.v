(** The record of an adaptive sampling algorithm. Each pair [z] of a
    finite type [Z] has a success probability [q z]; an algorithm
    [sel] names, after the first [k] draws, the pair whose draw comes
    next ([sel k w]). After [t] draws its record is a Bernoulli history
    [w : hist t] (Probability/BernoulliHistory), and its law under [q]
    multiplies, draw by draw, the mass of each draw at the probability
    of the pair the algorithm chose for it. The pair [z] is drawn
    [visits sel z t w] times in the record [w]; the visits of all pairs
    add up to [t], on every record and so in expectation.

    Original; nothing copied. The algorithms of Azar, Munos and Kappen
    (2013), "Minimax PAC bounds on the sample complexity of
    reinforcement learning with a generative model", authors'
    manuscript hal-00831875v1: footnote 6 (p. 7), by which an algorithm
    can generate samples arbitrarily, not the same number at every
    pair, and footnote 8 (p. 23), by which the count [T_z] of each pair
    is random. Here the algorithm names the next state-action pair from
    the samples so far.

    Contents:
    1. Algorithms and the law of their records
    2. The masses sum to one
    3. Visit counts
    4. Examples

    Layer: Probability.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import Operations Notations CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import FiniteTypes FiniteSum FiniteSumTypes FiniteSumRing.
From Quince.Probability Require Import FiniteSpace BernoulliHistory.
Local Open Scope hierarchy_scope.

(** * 1. Algorithms and the law of their records *)

(** An adaptive algorithm: the pair of draw [k + 1], from the first [k]
    draws. *)
Definition sampler (Z : Type) : Type := forall k : nat, hist k -> Z.

(** The mass of a record of [t] draws when pair [z] succeeds with
    probability [q z]. *)
Fixpoint adapt_mass {Z : Type} (q : Z -> R) (sel : sampler Z) (t : nat) : hist t -> R :=
  match t return hist t -> R with
  | O => fun _ => 1
  | S t => fun w => adapt_mass q sel t (fst w) * draw_mass (q (sel t (fst w))) (snd w)
  end.

Section Records.

  Context {Z : Type} `{Finite Z} (q : Z -> R) (h0 : forall z, 0 ≤ q z) (h1 : forall z, q z ≤ 1)
    (sel : sampler Z).

  Lemma adapt_mass_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (t : nat) (w : hist t) : 0 ≤ adapt_mass q sel t w.
  Proof.
    induction t as [| t IH]; cbn.
    - linarith.
    - exact (Rmult_le_pos _ _ (IH (fst w)) (draw_mass_nonneg _ (h0 _) (h1 _) (snd w))).
  Qed.

  (** * 2. The masses sum to one *)

  Lemma adapt_mass_sum `{ua : Univalence} (t : nat) : fsum (adapt_mass q sel t) = 1.
  Proof.
    induction t as [| t IH].
    - exact (fsum_contr (X := Unit) _).
    - refine (fsum_hist_succ t _ @ _ @ IH).
      apply fsum_ext; intro w. cbn. cring_paths.
  Qed.

  (** The records of [t] draws, as a finite probability space. *)
  Definition adapt_space `{lem : ExcludedMiddle} `{ua : Univalence} (t : nat) : FinProbSpace
    := Build_FinProbSpace (hist t) _ (adapt_mass q sel t)
         {| fin_mass_nonneg := adapt_mass_nonneg t ;
            fin_mass_sum := adapt_mass_sum t |}.

End Records.

(** * 3. Visit counts *)

(** The number of the first [t] draws that the algorithm takes from [z]. *)
Fixpoint visits {Z : Type} `{DecidablePaths Z} (sel : sampler Z) (z : Z) (t : nat)
  : hist t -> R :=
  match t return hist t -> R with
  | O => fun _ => 0
  | S t => fun w => visits sel z t (fst w) + (if dec (sel t (fst w) = z) then 1 else 0)
  end.

(** The expected number of draws from [z] under [q]. *)
Definition mean_visits `{ua : Univalence}
    {Z : Type} `{DecidablePaths Z} (q : Z -> R) (sel : sampler Z) (z : Z)
  (t : nat) : R
  := fsum (fun w => adapt_mass q sel t w * visits sel z t w).

Section Visits.

  Context {Z : Type} `{Finite Z} `{DecidablePaths Z} (sel : sampler Z).

  Lemma visits_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (z : Z) (t : nat) (w : hist t) : 0 ≤ visits sel z t w.
  Proof.
    induction t as [| t IH]; cbn.
    - linarith.
    - pose proof (IH (fst w)). destruct (dec (sel t (fst w) = z)); linarith.
  Qed.

  (** Each draw visits one pair, so the visits of a record add up to [t]. *)
  Lemma visits_sum `{ua : Univalence}
      (t : nat) (w : hist t) : fsum (fun z => visits sel z t w) = INR t.
  Proof.
    induction t as [| t IH]; cbn.
    - exact fsum_zero.
    - refine (fsum_plus _ _ @ _). rewrite IH.
      assert (e : fsum (fun z => if dec (sel t (fst w) = z) then 1 else 0) = 1).
      { refine (fsum_single _ (sel t (fst w)) _ @ _).
        - intros z n. destruct (dec (sel t (fst w) = z)) as [p | _];
            [destruct (n p^) | reflexivity].
        - destruct (dec (sel t (fst w) = sel t (fst w))) as [_ | n];
            [reflexivity | destruct (n idpath)]. }
      rewrite e. cring_paths.
  Qed.

  Context (q : Z -> R) (h0 : forall z, 0 ≤ q z) (h1 : forall z, q z ≤ 1).

  Lemma mean_visits_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (z : Z) (t : nat) : 0 ≤ mean_visits q sel z t.
  Proof.
    apply fsum_nonneg; intro w.
    exact (Rmult_le_pos _ _ (adapt_mass_nonneg q h0 h1 sel t w) (visits_nonneg z t w)).
  Qed.

  (** The expected visits add up to [t]. *)
  Lemma mean_visits_sum `{ua : Univalence}
      (t : nat) : fsum (fun z => mean_visits q sel z t) = INR t.
  Proof.
    unfold mean_visits. refine (fsum_swap _ @ _).
    assert (e : fsum (fun w => fsum (fun z => adapt_mass q sel t w * visits sel z t w))
                = fsum (fun w => adapt_mass q sel t w * INR t)).
    { apply fsum_ext; intro w. rewrite <- fsum_mult_l, visits_sum. reflexivity. }
    rewrite e, <- fsum_mult_r, adapt_mass_sum. cring_paths.
  Qed.

End Visits.

(** * 4. Examples *)

(** One draw from the pair the algorithm starts with. *)
Example adapt_mass_one {Z : Type} (q : Z -> R) (sel : sampler Z)
  : adapt_mass q sel 1%nat (tt, true) = 1 * q (sel 0%nat tt) := idpath.

Example visits_one_bool (sel : sampler Bool)
  : visits sel (sel 0%nat tt) 1%nat (tt, false) = 0 + 1.
Proof. cbn. destruct (sel 0%nat tt); reflexivity. Qed.
