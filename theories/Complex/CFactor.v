(** Every polynomial over [C] factors into linear terms. A polynomial [F] of degree [n] is
    [F = c · (z - a₁) ⋯ (z - aₙ)], with [c] its top coefficient and the list [a₁, …, aₙ] a
    value ([C_linear_factorization]); a nonzero [F] has a degree, so it factors so
    ([C_linear_factorization_nonzero]). In such a factorization with [c ≠ 0], [F(z) = 0]
    exactly when [z] is in the list ([C_factorization_roots]), so [F] has [n] roots counted
    with multiplicity. The roots come from [fta], which gives each as a value.

    Original, following M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in
    Complex Analysis*, edition 1.6 (August 2025): Theorem 5.3.2 (p. 85), every nonconstant
    polynomial has a root in [C]; the paragraph after its proof (p. 86), that any
    polynomial factors into linear terms [z - a] with [a] a root; and Theorem 1.1.4 (p. 4),
    that a nonconstant polynomial of degree [d] has [d] roots counting multiplicity (pages
    read 2026-11-20). Beck's paragraph leaves out the leading coefficient; here it is
    written, and the constant polynomials, [n = 0], are included.

    Contents:
    1. The factorization
    2. Its roots

    Layer: Complex.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import List Notations Ring DecField CRingTactic.
From Quince.Algebra Require Import Polynomial PolyDegree PolyEval PolyRoots
  PolyLinearProduct.
From Quince.Analysis Require Import Complex.
From Quince.Complex Require Import KneserFta CArgument.
From Quince.Combinatorics Require Import ListNoDup.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

(** * 1. The factorization *)

Theorem C_linear_factorization `{lem : ExcludedMiddle} `{ua : Univalence}
  (n : nat) (F : poly (R := C)) (hF : deg_lt F (S n)) (hn : pcoeff F n <> 0)
  : {l : list C & prod (length l = n) (F = const (pcoeff F n) * linear_prod l)}.
Proof. exact (linear_factorization (fun m G d h => fta G m d h) n F hF hn). Qed.

Corollary C_linear_factorization_nonzero `{lem : ExcludedMiddle} `{ua : Univalence}
  (F : poly (R := C)) (hF : F <> 0)
  : {n : nat & {l : list C & prod (pcoeff F n <> 0)
      (prod (length l = n) (F = const (pcoeff F n) * linear_prod l))}}.
Proof.
  destruct (poly_top_nonzero F hF) as [n [hn dn]].
  destruct (C_linear_factorization n F dn hn) as [l hl].
  exact (n; (l; (hn, hl))).
Qed.

(** * 2. Its roots *)

(** The value of [linear_prod l] is [Π (z - a)] over [l], as [zero_poly_fun] writes it. *)
Lemma eval_linear_prod_zero_poly `{lem : ExcludedMiddle} `{ua : Univalence} (l : list C) (z : C)
  : eval (linear_prod l) z = zero_poly_fun l z.
Proof.
  induction l as [| a l IH].
  - exact (eval_const 1 z).
  - rewrite eval_linear_prod_cons, IH. reflexivity.
Qed.

Theorem C_factorization_roots `{lem : ExcludedMiddle} `{ua : Univalence}
  (a : C) (ha : a <> 0) (l : list C) (F : poly (R := C)) (e : F = const a * linear_prod l)
  (z : C)
  : prod (eval F z = 0 -> InList z l) (InList z l -> eval F z = 0).
Proof.
  assert (ev : eval F z = a * eval (linear_prod l) z)
    by (rewrite e, eval_mult, eval_const; reflexivity).
  split.
  - intro h. destruct (inlist_dec z l) as [i | ni]; [exact i |].
    assert (nz : zero_poly_fun l z <> 0).
    { refine (zero_poly_neq l z (fun b hb ezb => ni _)). destruct ezb^. exact hb. }
    rewrite eval_linear_prod_zero_poly in ev.
    destruct (decfield_mult_nonzero _ _ ha nz (ev^ @ h)).
  - intro i. rewrite ev, (eval_linear_prod_root l z i). cring_paths.
Qed.
