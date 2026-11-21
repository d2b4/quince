(** Products of linear factors, and factoring a polynomial into them. Over a commutative
    ring, [linear_prod l] is the product of the linear factors [x - a] over the list [l]; it
    is monic of degree [length l] ([ismonicdeg_linear_prod]) and vanishes at each member of
    [l] ([eval_linear_prod_root]). If every polynomial of degree [m + 1] has a root, given
    as a value, then a polynomial [F] of degree [n] (its coefficient of [xⁿ] nonzero, those
    above it zero) is [F = c · (x - a₁) ⋯ (x - aₙ)] with [c] that coefficient and a list of
    [n] roots ([linear_factorization]): split off a root [a] by the factor theorem, and the
    quotient has degree [n - 1] and the same top coefficient ([quotient_top]). Over a ring
    with decidable paths, a nonzero polynomial has a degree as a value ([poly_top_nonzero]):
    the degree is unique, so a degree bound that exists merely suffices.

    Original, following M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in
    Complex Analysis*, edition 1.6 (August 2025), p. 86, the paragraph after the proof of
    Theorem 5.3.2 (rendered 2026-11-20): a root [a] of [p], then [p(z) / (z - a)], a
    polynomial by the division algorithm, and so on. Beck states it for [C]; here the ring is any
    commutative ring and the roots are a hypothesis.

    Contents:
    1. The product of linear factors
    2. Splitting off a root
    3. The degree of a nonzero polynomial

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Monoid Ring CRingTactic.
From Quince.Algebra Require Import Polynomial PolyRing PolyDegree PolyDivision PolyEval
  PolyRoots.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section LinearProduct.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. The product of linear factors *)

  Fixpoint linear_prod (l : list R) : P
    := match l with
       | nil => 1
       | a :: l => linear_factor a * linear_prod l
       end.

  Example linear_prod_one (a : R) : linear_prod [a] = linear_factor a * 1 := idpath.

  Lemma eval_linear_prod_cons (a : R) (l : list R) (z : R)
    : eval (linear_prod (a :: l)) z = (z - a) * eval (linear_prod l) z.
  Proof. exact (eval_mult _ _ z @ ap (fun x => x * _) (eval_linear_factor a z)). Qed.

  Lemma ismonicdeg_linear_prod (l : list R) : IsMonicDeg (linear_prod l) (length l).
  Proof.
    induction l as [| a l IH]; [exact ismonicdeg_one |].
    exact (ismonicdeg_mult _ _ 1 _ (ismonicdeg_linear_factor a) IH).
  Qed.

  Lemma eval_linear_prod_root (l : list R) (z : R) (h : InList z l)
    : eval (linear_prod l) z = 0.
  Proof.
    induction l as [| a l IH]; [destruct h |].
    rewrite eval_linear_prod_cons. destruct h as [e | h].
    - destruct e. assert (e : a - a = 0) by cring_paths. rewrite e. cring_paths.
    - rewrite (IH h). cring_paths.
  Qed.

  (** * 2. Splitting off a root *)

  (** If [F = Q (x - a)] has degree below [n + 2], then [Q] has degree below [n + 1] and
      the coefficient of [xⁿ] in [Q] is that of [xⁿ⁺¹] in [F]. *)
  Lemma quotient_top (F Q : P) (a : R) (n : nat) (hF : deg_lt F (S (S n)))
    (e : F = Q * linear_factor a)
    : deg_lt Q (S n) * (pcoeff Q n = pcoeff F (S n)).
  Proof.
    destruct e^.
    pose proof (deg_lt_mult_monic (linear_factor a) Q 1 (S n) (ismonicdeg_linear_factor a) hF)
      as dQ.
    refine (dQ, _).
    pose proof (pcoeff_mult_monic Q (linear_factor a) n 1 dQ (ismonicdeg_linear_factor a)) as c.
    rewrite nat_add_succ_r, nat_add_zero_r in c. exact c^.
  Qed.

  (** Given a root of every polynomial of degree [m + 1], a polynomial of degree [n] is its
      top coefficient times a product of [n] linear factors. *)
  Theorem linear_factorization
    (roots : forall (m : nat) (F : P), deg_lt F (S (S m)) -> pcoeff F (S m) <> 0
             -> {z : R & eval F z = 0})
    : forall (n : nat) (F : P), deg_lt F (S n) -> pcoeff F n <> 0
      -> {l : list R & prod (length l = n) (F = const (pcoeff F n) * linear_prod l)}.
  Proof.
    induction n as [| n IH]; intros F hF hn.
    - refine (nil; (idpath, _)).
      transitivity (const (pcoeff F 0)); [exact (deg_lt_one_const F hF) |].
      change (linear_prod nil) with (1 : P). exact (monoid_unit_r _)^.
    - destruct (roots n F hF hn) as [a ha].
      pose proof (factor_theorem F a ha) as e.
      set (Q := PolyDivision.pdiv (linear_factor a) 1 (ismonicdeg_linear_factor a) F) in e.
      destruct (quotient_top F Q a n hF e) as [dQ cQ].
      assert (hQ : pcoeff Q n <> 0) by (rewrite cQ; exact hn).
      destruct (IH Q dQ hQ) as [l [hl eQ]].
      refine (a :: l; (ap S hl, _)).
      refine (e @ _). rewrite eQ, cQ.
      change (linear_prod (a :: l)) with (linear_factor a * linear_prod l). cring_paths.
  Qed.

  (** * 3. The degree of a nonzero polynomial *)

  (** [n] with the coefficient of [xⁿ] nonzero and those above it zero: the degree. *)
  Definition poly_top (F : P) : Type
    := {n : nat & prod (pcoeff F n <> 0) (deg_lt F (S n))}.

  Example poly_top_const (a : R) (ha : a <> 0) : poly_top (const a)
    := (0%nat; (ha, deg_lt_class [a])).

  Lemma ishprop_poly_top (F : P) : IsHProp (poly_top F).
  Proof.
    apply hprop_allpath. intros [n [hn dn]] [m [hm dm]].
    apply path_sigma_hprop. cbn.
    destruct (nat_trichotomy n m) as [[lt | e] | gt].
    - destruct (hm (deg_lt_pcoeff F (S n) m dn lt)).
    - exact e.
    - destruct (hn (deg_lt_pcoeff F (S m) n dm gt)).
  Qed.

  (** Down from a degree bound [d], to the first nonzero coefficient. *)
  Lemma poly_top_search `{DecidablePaths R} (d : nat)
    : forall F : P, deg_lt F d -> F <> 0 -> poly_top F.
  Proof.
    induction d as [| d IH]; intros F hd hF.
    - destruct (hF (deg_lt_zero_path F hd)).
    - destruct (dec_paths (pcoeff F d) 0) as [z | nz].
      + refine (IH F _ hF). intros [| k].
        * rewrite nat_add_zero_r. exact z.
        * rewrite nat_add_succ_r. exact (hd k).
      + exact (d; (nz, hd)).
  Qed.

  Theorem poly_top_nonzero `{DecidablePaths R} (F : P) (hF : F <> 0) : poly_top F.
  Proof.
    pose proof (ishprop_poly_top F).
    exact (Trunc_rec (fun b => poly_top_search b.1 F b.2 hF) (deg_bound F)).
  Qed.

End LinearProduct.
