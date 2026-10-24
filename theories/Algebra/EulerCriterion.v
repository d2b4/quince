(** Euler's criterion in a finite field. Let the units of a finite
    field [K] number [2m]. A non-zero [x] is a square exactly when
    [xᵐ = 1]; otherwise [xᵐ = −1], since [(xᵐ)² = x²ᵐ = 1]. One way
    holds in every finite abelian group: a square [y²] has
    [(y²)ᵐ = y²ᵐ = 1]. For the other, the units are cyclic
    ([CyclicUnits]): [x = cⁱ] for a generator [c] of order [2m], and
    [c^(im) = 1] makes [2m] divide [im], so [i] is even and [x] is the
    square of [c^(i/2)].

    Original. The statements are Mathlib's [ZMod.euler_criterion_units],
    [ZMod.euler_criterion] and [ZMod.pow_div_two_eq_neg_one_or_one]
    (NumberTheory.LegendreSymbol.Basic), over any finite field rather
    than [ZMod p]; nothing is copied.

    Contents:
    1. Squares among the units
    2. Squares among the non-zero elements
    3. The power [xᵐ] is [±1]

    Layer: Algebra.
    Dependencies: ElementOrder, RingUnits, CyclicUnits,
    FiniteAbelianPower; Hierarchy Operations, Notations, Monoid, Group,
    Ring, Field, DecField, Power; Combinatorics FiniteTypes; HoTT
    Basics, Types, Truncations, Spaces.Nat.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Field DecField
  Power.
From Quince.Algebra Require Import ElementOrder RingUnits CyclicUnits FiniteAbelianPower.

Local Open Scope hierarchy_scope.

Section EulerCriterion.
  Context `{Funext} {K : Type} `{IsDecField K} `{DecidablePaths K} `{Finite K}.

  Local Notation G := (ring_units (A := K)).
  Local Notation upow := (@npow G units_mult units_one).
  Local Notation uord := (elem_order (op := units_mult) (e := units_one) (inv := units_inv)).

  Context (m : nat) (hm : fcard G = (2 * m)%nat).

  (** * 1. Squares among the units *)

  (** Every unit to the power [2m] is one. *)
  Lemma units_pow_two_m (y : G) : upow y (2 * m) = units_one.
  Proof.
    refine (ap (upow y) hm^ @ _).
    exact (abgroup_pow_card (op := units_mult) (e := units_one) (inv := units_inv) y).
  Qed.

  Theorem units_euler_criterion (x : G)
    : merely {y : G & units_mult y y = x} <-> upow x m = units_one.
  Proof.
    split.
    - intro s. strip_truncations. destruct s as [y q]. destruct q.
      refine (ap (fun z => upow (units_mult y z) m)
                (@npow_one_r G units_mult units_one _ y)^ @ _).
      refine ((@npow_mul G units_mult units_one _ y m 2)^ @ _).
      exact (ap (upow y) (nat_mul_comm m 2) @ units_pow_two_m y).
    - intro q. pose proof (units_cyclic (K := K)) as g. strip_truncations.
      destruct g as [c [h ho]]. destruct (h x) as [i [_ e]]. destruct e.
      (** The order [2m] of [c] divides [mi], so [i = 2k]. *)
      destruct (fst (pow_unit_iff_divides c (m * i))
                  (@npow_mul G units_mult units_one _ c m i @ q)) as [k hk].
      pose proof (ho @ hm) as hc.
      assert (m0 : (0 < m)%nat).
      { pose proof (elem_order_pos c) as l. rewrite hc in l.
        destruct m; [exact (Empty_rec (lt_irrefl _ l)) | exact _]. }
      assert (ki : (k * 2)%nat = i).
      { apply (isinj_nat_mul_r m m0). refine ((nat_mul_assoc _ _ _)^ @ _ @ nat_mul_comm _ _).
        exact ((ap (fun w => (k * w)%nat) hc)^ @ hk). }
      destruct ki. apply tr. exists (upow c k).
      refine ((@npow_add G units_mult units_one _ c k k)^ @ ap (upow c) _).
      exact (ap (fun w => (k + w)%nat) (nat_add_zero_r k)^ @ nat_mul_comm 2 k).
  Qed.

  (** * 2. Squares among the non-zero elements *)

  (** Euler's criterion: a non-zero [x] is a square exactly when [xᵐ = 1]. *)
  Theorem euler_criterion (x : K) (nx : x <> 0)
    : merely {y : K & y * y = x} <-> npow x m = 1.
  Proof.
    pose (u := unit_of_nonzero x nx). split.
    - intro s. strip_truncations. destruct s as [y q].
      assert (ny : y <> 0).
      { intro z. apply nx. exact (q^ @ ap (fun w => w * y) z @ ring_mult_0_l y). }
      refine ((ring_units_npow_pr1 u m)^ @ ap pr1 (fst (units_euler_criterion u) _)).
      pose (v := unit_of_nonzero y ny). exact (tr (v; path_ring_units (units_mult v v) u q)).
    - intro q.
      pose proof (snd (units_euler_criterion u)
                    (path_ring_units (upow u m) units_one (ring_units_npow_pr1 u m @ q))) as s.
      strip_truncations. destruct s as [y r]. exact (tr (y.1; ap pr1 r)).
  Qed.

  (** * 3. The power [xᵐ] is [±1] *)

  Theorem euler_pow_cases (x : K) (nx : x <> 0) : (npow x m = 1) + (npow x m = - one).
  Proof.
    apply decfield_square_one. pose (u := unit_of_nonzero x nx).
    refine ((npow_add x m m)^ @ ap (fun w => npow x (m + w)%nat) (nat_add_zero_r m)^ @ _).
    exact ((ring_units_npow_pr1 u (2 * m))^ @ ap pr1 (units_pow_two_m u)).
  Qed.

  (** Where [1 ≠ −1], a non-zero [x] is not a square exactly when
      [xᵐ = −1]. *)
  Corollary euler_criterion_nonsquare (h2 : (1 : K) <> - one) (x : K) (nx : x <> 0)
    : ~ merely {y : K & y * y = x} <-> npow x m = - one.
  Proof.
    split.
    - intro ns. destruct (euler_pow_cases x nx) as [q | q]; [| exact q].
      exact (Empty_rec (ns (snd (euler_criterion x nx) q))).
    - intros q s. exact (h2 ((fst (euler_criterion x nx) s)^ @ q)).
  Qed.

End EulerCriterion.
