(** Factoring a polynomial over [C] into powers of distinct linear factors, and partial
    fractions over [C]. A polynomial [q] of degree [n], its top coefficient [a ≠ 0], is
    [q = a · (z - λ₁)^{m₁} ⋯ (z - λₛ)^{mₛ}] with the [λⱼ] distinct, every [mⱼ ≥ 1] and
    [m₁ + ⋯ + mₛ = n], and the [λⱼ] are exactly the roots of [q] ([C_factor_powers]).
    For such a factorization and any polynomial [f] there are a polynomial [Q] and
    constants [c_{j,k}] with
    [f(z) / q(z) = Q(z) + Σⱼ Σ_{k=1}^{mⱼ} c_{j,k} / (z - λⱼ)ᵏ] at every [z] with
    [q(z) ≠ 0] ([C_pfrac]), and these are the only ones ([C_pfrac_unique]). A nonzero
    polynomial factors so, with [a] its top coefficient ([C_factor_powers_nonzero]). A polynomial
    over [C] whose value is [0] everywhere is [0] ([C_poly_zero_of_eval_zero]).

    Original, following M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in
    Complex Analysis*, edition 1.6 (August 2025), Exercise 5.4.11 (p. 89), and O. R. B. de
    Oliveira, "The Exponential Matrix: an explicit formula by an elementary method",
    arXiv 1803.11250v1, Theorem 1 (p. 6), both pages rendered 2026-11-20. Beck asks for
    [p = c (z - z₁)^{j₁} ⋯ (z - z_k)^{j_k}] with [j₁ + ⋯ + j_k = n] for [n > 0] and does
    not ask the [zᵢ] to be distinct; here they are distinct, and [n = 0] is included with
    no factors. De Oliveira's [f] is a power series and his denominator [p] is monic of
    positive degree, with the decomposition off its zeros; here [f] is a polynomial, [q]
    is any polynomial with its top coefficient divided out, and the hypothesis is
    [q(z) ≠ 0]. His formula for the constants by derivatives is not proved here. The
    uniqueness is for the factorization given; that the factorization itself is unique up
    to order is not proved here.

    Contents:
    1. Powers of distinct linear factors
    2. A polynomial that vanishes everywhere
    3. Partial fractions: existence
    4. Partial fractions: uniqueness

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Notations Ring Field DecField CRingTactic.
From Quince.Reals Require Import Laws Archimedean.
From Quince.Algebra Require Import Polynomial PolyRing PolyDegree PolyEval PolyRoots
  PolyDivision PolyLinearProduct PolyRootGroup PartialFractionsDef PartialFractions
  PartialFractionsEval PartialFractionsUnique.
From Quince.Analysis Require Import Complex.
From Quince.Complex Require Import CFactor.
From Quince.Combinatorics Require Import ListNoDup.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

(** * 1. Powers of distinct linear factors *)

(** Beck's Exercise 5.4.11, with the roots distinct. *)
Theorem C_factor_powers `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (q : poly (R := C)) (hq : deg_lt q (S n)) (hn : pcoeff q n <> 0)
  : {l : list (C * nat) &
      prod (q = const (pcoeff q n) * pfrac_den l)
      (prod (list_nodup (list_map fst l))
      (prod (for_all (fun p => (0 < snd p)%nat) l)
      (prod (pfrac_deg l = n)
      (forall z, prod (eval q z = 0 -> InList z (list_map fst l))
                      (InList z (list_map fst l) -> eval q z = 0)))))}.
Proof.
  destruct (C_linear_factorization n q hq hn) as [rs [hlen e]].
  refine (group_roots rs; (_, (nodup_group_roots rs, (group_roots_pos rs, (_, _))))).
  - rewrite pfrac_den_group_roots. exact e.
  - rewrite group_roots_total. exact hlen.
  - intro z. destruct (C_factorization_roots _ hn rs q e z) as [h1 h2]. split.
    + intro h. exact (snd (inlist_group_roots rs z) (h1 h)).
    + intro i. exact (h2 (fst (inlist_group_roots rs z) i)).
Qed.

(** A nonzero polynomial has a degree ([poly_top_nonzero]), so it factors so; this is
    what [C_pfrac] and [C_pfrac_unique] take. *)
Corollary C_factor_powers_nonzero `{lem : ExcludedMiddle} `{ua : Univalence}
  (q : poly (R := C)) (hq : q <> 0)
  : {a : C & {l : list (C * nat) & prod (a <> 0)
      (prod (q = const a * pfrac_den l)
      (prod (list_nodup (list_map fst l))
      (prod (for_all (fun p => (0 < snd p)%nat) l)
      (forall z, prod (eval q z = 0 -> InList z (list_map fst l))
                      (InList z (list_map fst l) -> eval q z = 0)))))}}.
Proof.
  destruct (poly_top_nonzero q hq) as [n [hn dn]].
  destruct (C_factor_powers n q dn hn) as [l [e [hl [hp [_ hr]]]]].
  exact (pcoeff q n; (l; (hn, (e, (hl, (hp, hr)))))).
Qed.

(** * 2. A polynomial that vanishes everywhere *)

(** [eval] and [pfrac_den] take the ring proof, and the one [C_decfield] gives is not
    [C_cring] by conversion; the lemmas over a decidable field use the first. *)
Lemma C_decfield_cring `{lem : ExcludedMiddle} `{ua : Univalence}
  : @decfield_cring C _ _ _ _ _ _ C_decfield = C_cring.
Proof. apply path_ishprop. Qed.

Theorem C_poly_zero_of_eval_zero `{lem : ExcludedMiddle} `{ua : Univalence}
  (F : poly (R := C)) (hF : forall z, eval F z = 0) : F = 0.
Proof.
  refine (poly_zero_of_eval_zero (fun k => C_of_R (INR k)) _ F _).
  - intros i j e. apply INR_inj. exact ((Re_C_of_R _)^ @ ap Re e @ Re_C_of_R _).
  - intro z. rewrite C_decfield_cring. exact (hF z).
Qed.

(** * 3. Partial fractions: existence *)

Section PartialFractions.

  Context `{lem : ExcludedMiddle} `{ua : Univalence}.

  (** A factorization of [q] as [C_factor_powers] gives one. *)
  Context (q : poly (R := C)) (a : C) (ha : a <> 0) (l : list (C * nat))
    (hl : list_nodup (list_map fst l)) (e : q = const a * pfrac_den l)
    (hr : forall z, InList z (list_map fst l) -> eval q z = 0).

  Lemma pfrac_den_off_roots (z : C) (hz : eval q z <> 0)
    : prod (~ InList z (list_map fst l)) (eval (pfrac_den l) z <> 0).
  Proof.
    split; [exact (fun i => hz (hr z i)) |].
    intro h. apply hz. rewrite e, eval_mult, eval_const, h. cring_paths.
  Qed.

  (** de Oliveira's Theorem 1 over [C]. *)
  Theorem C_pfrac (f : poly (R := C))
    : {Q : poly (R := C) & {css : list (list C) & prod (pfrac_fits l css)
        (forall z, eval q z <> 0 -> eval f z / eval q z = eval Q z + pfrac_value z l css)}}.
  Proof.
    destruct (pfrac_exists l hl (const (/ a) * f)) as [Q [css [hf e']]].
    refine (Q; (css; (hf, _))). intros z hz.
    destruct (pfrac_den_off_roots z hz) as [ni nd].
    pose proof (pfrac_eval l _ Q css hf e' z ni) as h. rewrite C_decfield_cring in h.
    refine (_ @ h). rewrite e, !eval_mult, !eval_const, (decfield_inv_mult _ _ ha nd).
    cring_paths.
  Qed.

  (** * 4. Partial fractions: uniqueness *)

  (** Two decompositions of [f / q] for the same factorization have the same [Q] and the
      same constants. *)
  Theorem C_pfrac_unique (f Q Q' : poly (R := C)) (css css' : list (list C))
    (hf : pfrac_fits l css) (hf' : pfrac_fits l css')
    (h : forall z, eval q z <> 0 -> eval f z / eval q z = eval Q z + pfrac_value z l css)
    (h' : forall z, eval q z <> 0 -> eval f z / eval q z = eval Q' z + pfrac_value z l css')
    : prod (Q = Q') (css = css').
  Proof.
    pose proof (pfrac_eval (K := C) l) as pe.
    pose proof (pfrac_unique_consts (K := C) l hl) as pu.
    rewrite C_decfield_cring in pe, pu.
    apply (pu Q Q' css css' hf hf').
    set (F := Q * pfrac_den l + pfrac_sum l (pfrac_nums l css)).
    set (F' := Q' * pfrac_den l + pfrac_sum l (pfrac_nums l css')).
    (* Off the roots both are [f / q] times the denominator. *)
    assert (ev : forall z, eval (pfrac_den l) z <> 0 -> eval F z = eval F' z).
    { intros z nd.
      assert (nq : eval q z <> 0)
        by (rewrite e, eval_mult, eval_const; exact (decfield_mult_nonzero _ _ ha nd)).
      destruct (pfrac_den_off_roots z nq) as [ni _].
      pose proof (pe F Q css hf idpath z ni) as k.
      pose proof (pe F' Q' css' hf' idpath z ni) as k'.
      rewrite <- (h z nq) in k. rewrite <- (h' z nq) in k'.
      exact ((decfield_div_cancel _ _ nd)^ @ ap (fun t => eval (pfrac_den l) z * t) (k @ k'^)
        @ decfield_div_cancel _ _ nd). }
    (* So [(F - F') · den] vanishes everywhere, and [den] is monic. *)
    assert (z0 : (F - F') * pfrac_den l = 0).
    { apply C_poly_zero_of_eval_zero. intro z. rewrite eval_mult.
      destruct (dec_paths (eval (pfrac_den l) z) 0) as [d0 | nd].
      - rewrite d0. cring_paths.
      - rewrite eval_minus, (ev z nd). cring_paths. }
    assert (d : F - F' = 0).
    { refine (monic_mult_vanish (pfrac_den l) (pfrac_deg l) (ismonicdeg_pfrac_den l) _ _).
      rewrite z0. intro k. reflexivity. }
    transitivity ((F - F') + F'); [cring_paths | rewrite d; cring_paths].
  Qed.

End PartialFractions.
