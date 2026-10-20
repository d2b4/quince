(** Finite lists over the reals, as the bandit's arms. The square of a
    sum over a list is at most the length times the sum of the squares
    (Cauchy-Schwarz), and a nonempty list has length at least 1; a
    listed term of a sum non-negative on the list is
    at most the sum; a decidable property either fails on every listed
    element or holds at a listed element least in a given real order; a
    function positive on a list has a positive lower bound on it, and a
    function positive on [nat] one on [0, ..., n]; any function has a
    lower bound on a list, is at most [c] on it or exceeds [c] at a
    listed element, and, at most [c] on it, sums to at most the length
    times [c]; and properties of
    times that persist once true and each eventually hold at a listed
    element hold together at one time. The files from BanditPotential
    to BanditLower use them for the softmax bandit from any start. Example: on a list
    of one element the Cauchy-Schwarz bound is an equality.

    Original; nothing copied.

    Contents:
    1. Sums of squares
    2. Least elements and lower bounds
    3. A common time
    4. Examples

    Layer: MDP.
    Dependencies: BanditSoftmax, SoftmaxGradient, SoftmaxPartial,
    StochasticPolicy, Pmf;
    Combinatorics ListSum, ListSumMap; Reals Axioms, Ring, Order,
    Inequalities, MinMax; Numbers Linarith; Hierarchy Operations,
    Notations, Orders, Ring, OrderedRing, OrderedField; HoTT Basics,
    Types, Truncations, Spaces.List, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.List.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Orders Ring OrderedRing OrderedField.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms Ring Order Inequalities MinMax.
From Quince.Numbers Require Import Linarith.
From Quince.MDP Require Import Pmf StochasticPolicy SoftmaxPartial SoftmaxGradient BanditSoftmax.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** * 1. Sums of squares *)

Section Lists.

  Context {B : Type}.

  Lemma list_sum_map_const_R (l : list B) (c : R)
    : list_sum (list_map (fun _ => c) l) = INR (length l) * c.
  Proof.
    refine (list_sum_map_const (A := R) _ l @ _).
    - exact Pmf.issemiring_R.
    - rewrite INR_of_nat. reflexivity.
  Qed.

  (** A listed term of a sum non-negative on the list is at most the
      sum. *)
  Lemma list_sum_map_inlist_le (l : list B) (f : B -> R) (hf : forall b, InList b l -> 0 ≤ f b)
    (b : B) (i : InList b l)
    : f b ≤ list_sum (list_map f l).
  Proof.
    induction l as [| x l IH]; [destruct i |].
    change (f b ≤ f x + list_sum (list_map f l)).
    pose proof (hf x (inl idpath)) as hx.
    pose proof (list_sum_map_le_inlist l (fun _ => 0) f (fun c j => hf c (inr j))) as hl.
    rewrite list_sum_map_zero in hl.
    destruct i as [e | j].
    - destruct e. linarith.
    - pose proof (IH (fun c j => hf c (inr j)) j). linarith.
  Qed.

  (** [(Σ_l f)² ≤ |l| Σ_l f²], from [Σ_a Σ_b (f a - f b)² ≥ 0]. *)
  Theorem list_sum_sq_le (l : list B) (f : B -> R)
    : list_sum (list_map f l) * list_sum (list_map f l)
      ≤ INR (length l) * list_sum (list_map (fun b => f b * f b) l).
  Proof.
    set (S := list_sum (list_map f l)). set (Q := list_sum (list_map (fun b => f b * f b) l)).
    set (n := INR (length l)).
    assert (e : forall a, list_sum (list_map (fun b => (f a - f b) * (f a - f b)) l)
                          = n * (f a * f a) + ((0 - 2 * S) * f a + Q)).
    { intros a.
      transitivity (list_sum (list_map (fun b => f a * f a
                                                  + ((0 - 2 * f a) * f b + f b * f b)) l)).
      { apply list_sum_map_ext'. intros b. ring_paths. }
      rewrite list_sum_map_add, list_sum_map_add, list_sum_map_const_R,
        (list_sum_map_scal l (0 - 2 * f a) f).
      unfold S, Q, n. ring_paths. }
    assert (h : 0 ≤ list_sum (list_map (fun a => list_sum (list_map
                                          (fun b => (f a - f b) * (f a - f b)) l)) l)).
    { apply list_sum_map_nonneg. intros a. apply list_sum_map_nonneg. intros b.
      exact (Rle_0_sqr _). }
    rewrite (list_sum_map_ext' l _ _ e) in h.
    rewrite list_sum_map_add, list_sum_map_add, (list_sum_map_scal l n),
      (list_sum_map_scal l (0 - 2 * S) f), list_sum_map_const_R in h.
    change (list_sum (list_map (fun b => f b * f b) l)) with Q in h.
    change (list_sum (list_map f l)) with S in h. fold n in h.
    assert (e2 : n * Q + ((0 - 2 * S) * S + n * Q) = 2 * (n * Q - S * S)) by ring_paths.
    rewrite e2 in h. clearbody S Q n.
    pose proof Rlt_0_2. linarith.
  Qed.

  Lemma list_length_ge_one (l : list B) (ne : l <> nil) : 1 ≤ INR (length l).
  Proof.
    destruct l as [| x l]; [destruct (ne idpath) |].
    change (1 ≤ 1 + INR (length l)). pose proof (INR_nonneg (length l)). linarith.
  Qed.

  (** * 2. Least elements and lower bounds *)

  (** A decidable property fails on the whole list, or holds at a listed
      element where [f] is least among those where it holds. *)
  Lemma list_least (l : list B) (P : B -> Type) (dP : forall b, P b + (P b -> Empty))
    (f : B -> R)
    : (forall b, InList b l -> P b -> Empty)
      + {b : B & (InList b l * P b * (forall b', InList b' l -> P b' -> f b ≤ f b'))%type}.
  Proof.
    induction l as [| x l IH].
    - left. intros b [].
    - destruct IH as [n | [b [[ib pb] mb]]]; destruct (dP x) as [px | nx].
      + right. exists x. refine ((inl idpath, px), _). intros b' [e | i] pb'.
        * destruct e. exact (Rle_refl _).
        * destruct (n b' i pb').
      + left. intros b' [e | i] pb'.
        * destruct e. exact (nx pb').
        * exact (n b' i pb').
      + destruct (Rle_lt_dec (f x) (f b)) as [k | k].
        * right. exists x. refine ((inl idpath, px), _). intros b' [e | i] pb'.
          -- destruct e. exact (Rle_refl _).
          -- exact (Rle_trans _ _ _ k (mb b' i pb')).
        * right. exists b. refine ((inr ib, pb), _). intros b' [e | i] pb'.
          -- destruct e. exact (Rlt_le_incl _ _ k).
          -- exact (mb b' i pb').
      + right. exists b. refine ((inr ib, pb), _). intros b' [e | i] pb'.
        * destruct e. destruct (nx pb').
        * exact (mb b' i pb').
  Qed.

  Lemma list_pos_lower (l : list B) (g : B -> R) (h : forall b, InList b l -> 0 < g b)
    : {ε : R & ((0 < ε) * (forall b, InList b l -> ε ≤ g b))%type}.
  Proof.
    induction l as [| x l IH].
    - exists 1. split; [exact Rlt_0_1 | intros b []].
    - destruct (IH (fun b i => h b (inr i))) as [ε [hε hb]].
      exists (Rmin ε (g x)). split; [exact (Rmin_pos _ _ hε (h x (inl idpath))) |].
      intros b [e | i].
      + destruct e. exact (Rmin_r _ _).
      + exact (Rle_trans _ _ _ (Rmin_l _ _) (hb b i)).
  Qed.

  (** A function on a list has a lower bound on it. *)
  Lemma list_lower (l : list B) (g : B -> R) : {m : R & forall b, InList b l -> m ≤ g b}.
  Proof.
    induction l as [| x l IH].
    - exists 0. intros b [].
    - destruct IH as [m hm]. exists (Rmin m (g x)). intros b [e | i].
      + destruct e. exact (Rmin_r _ _).
      + exact (Rle_trans _ _ _ (Rmin_l _ _) (hm b i)).
  Qed.

  (** A function on a list is at most [c] on it, or exceeds [c] at a
      listed element. *)
  Lemma list_find_gt (l : list B) (f : B -> R) (c : R)
    : (forall b, InList b l -> f b ≤ c) + {b : B & (InList b l * (c < f b))%type}.
  Proof.
    induction l as [| x l IH].
    - left. intros b [].
    - destruct (Rle_lt_dec (f x) c) as [hx | hx].
      + destruct IH as [hl | [b [i hb]]].
        * left. intros b [e | i]; [destruct e; exact hx | exact (hl b i)].
        * right. exact (b; (inr i, hb)).
      + right. exact (x; (inl idpath, hx)).
  Qed.

  Lemma list_sum_map_le_const (l : list B) (f : B -> R) (c : R)
    (h : forall b, InList b l -> f b ≤ c)
    : list_sum (list_map f l) ≤ INR (length l) * c.
  Proof.
    rewrite <- list_sum_map_const_R.
    induction l as [| x l IH]; [exact (Rle_refl _) |].
    exact (Rplus_le_compat _ _ _ _ (h x (inl idpath)) (IH (fun b i => h b (inr i)))).
  Qed.

  (** * 3. A common time *)

  Lemma list_common_time (l : list B) (P : B -> nat -> Type)
    (mono : forall b s t, (s <= t)%nat -> P b s -> P b t)
    (h : forall b, InList b l -> merely {t : nat & P b t})
    : merely {t : nat & forall b, InList b l -> P b t}.
  Proof.
    induction l as [| x l IH].
    - exact (tr (O; fun b i => Empty_rec i)).
    - pose proof (h x (inl idpath)) as hx. pose proof (IH (fun b i => h b (inr i))) as hl.
      strip_truncations. destruct hx as [s ps], hl as [t pt].
      refine (tr ((s + t)%nat; _)). intros b [e | i].
      + destruct e. exact (mono _ _ _ (leq_add_r s t) ps).
      + exact (mono _ _ _ (leq_add_l t s) (pt b i)).
  Qed.

End Lists.

Lemma nat_pos_lower (f : nat -> R) (h : forall t, 0 < f t) (n : nat)
  : {c : R & ((0 < c) * (forall t, (t <= n)%nat -> c ≤ f t))%type}.
Proof.
  induction n as [| n IH].
  - exists (f O). split; [exact (h O) |]. intros t p.
    rewrite (path_zero_leq_zero_r t p). exact (Rle_refl _).
  - destruct IH as [c [hc hb]]. exists (Rmin c (f (S n))).
    split; [exact (Rmin_pos _ _ hc (h (S n))) |]. intros t p.
    destruct (leq_succ_dichotomy p) as [e | q].
    + rewrite e. exact (Rmin_r _ _).
    + exact (Rle_trans _ _ _ (Rmin_l _ _) (hb t q)).
Qed.

(** * 4. Examples *)

Section Examples.

  Context {B : Type} (b : B) (f : B -> R).

  (** On one element both sides are [f(b)²]. *)
  Example list_sum_sq_one
    : list_sum (list_map f [b]) * list_sum (list_map f [b])
      = INR (length [b]) * list_sum (list_map (fun b => f b * f b) [b]).
  Proof. rewrite INR_of_nat. cbn. ring_paths. Qed.

End Examples.
