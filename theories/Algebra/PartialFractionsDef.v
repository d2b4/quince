(** The pieces of a partial fraction decomposition with linear factors.
    A shape is a list [l = [(λ₁, m₁), …, (λₛ, mₛ)]] of roots with
    exponents. Its denominator [pfrac_den l] is
    [(x - λ₁)^{m₁} ⋯ (x - λₛ)^{mₛ}], built from the front; with
    numerators [A₁, …, Aₛ] its sum [pfrac_sum l As] is
    [Σⱼ Aⱼ · pfrac_den l / (x - λⱼ)^{mⱼ}], built by the same recursion,
    so that no cofactor is ever divided out. The numerator of a root
    [λ] with constants [cs = [a₀, …, a_{m-1}]] is
    [pfrac_num λ cs = a₀ + (x - λ)(a₁ + (x - λ)(⋯))], by Horner's rule:
    its value at [z] is the polynomial with coefficients [cs] at
    [z - λ] ([eval_pfrac_num]), and at [λ] it is [a₀]. Divided by
    [(x - λ)^m], it is [a₀/(x - λ)^m + ⋯ + a_{m-1}/(x - λ)], so
    de Oliveira's constant [C_{jk}] is [a_{j, mⱼ - k}]. Over a decidable
    field the denominator does not vanish at a point that is none of
    its roots ([pfrac_den_ne]).

    Original, the definitions for the decomposition of de Oliveira,
    "The exponential matrix: an explicit formula by an elementary
    method", arXiv 1803.11250v1, Theorem 1 (p. 6), with the polynomial
    [p] written as a shape and the fractions multiplied out.

    Contents:
    1. Shapes, denominators, numerators and sums
    2. Values

    Layer: Algebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Monoid Group
  Ring Field DecField Power CRingNormal CRingTactic.
From Quince.Algebra Require Import RingHom PolyList Polynomial PolyRing PolyEval
  PolyRoots.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section Shapes.

  Context {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. Shapes, denominators, numerators and sums *)

  (** [(x - λ₁)^{m₁} ⋯ (x - λₛ)^{mₛ}]. *)
  Fixpoint pfrac_den (l : list (R * nat)) : P
    := match l with
       | nil => 1
       | (a, m) :: l => npow (linear_factor a) m * pfrac_den l
       end.

  (** [Σⱼ Aⱼ · pfrac_den l / (x - λⱼ)^{mⱼ}]; numerators past the end of
      [l] are dropped, missing ones count as [0]. *)
  Fixpoint pfrac_sum (l : list (R * nat)) (As : list P) : P
    := match l, As with
       | (a, m) :: l, A :: As => A * pfrac_den l + npow (linear_factor a) m * pfrac_sum l As
       | _, _ => 0
       end.

  (** [a₀ + (x - λ)(a₁ + (x - λ)(⋯))]. *)
  Fixpoint pfrac_num (a : R) (cs : list R) : P
    := match cs with
       | nil => 0
       | c :: cs => const c + linear_factor a * pfrac_num a cs
       end.

  (** The [j]-th list of constants has [mⱼ] entries. *)
  Fixpoint pfrac_fits (l : list (R * nat)) (css : list (list R)) : Type
    := match l, css with
       | nil, nil => Unit
       | (a, m) :: l, cs :: css => (length cs = m) * pfrac_fits l css
       | _, _ => Empty
       end.

  (** The numerators of a list of constants. *)
  Fixpoint pfrac_nums (l : list (R * nat)) (css : list (list R)) : list P
    := match l, css with
       | (a, m) :: l, cs :: css => pfrac_num a cs :: pfrac_nums l css
       | _, _ => nil
       end.

  Example pfrac_den_nil : pfrac_den nil = 1 := idpath.

  Example pfrac_num_cons (a c : R) (cs : list R)
    : pfrac_num a (c :: cs) = const c + linear_factor a * pfrac_num a cs
    := idpath.

  Example pfrac_sum_cons (a : R) (m : nat) (l : list (R * nat)) (A : P) (As : list P)
    : pfrac_sum ((a, m) :: l) (A :: As) = A * pfrac_den l + npow (linear_factor a) m * pfrac_sum l As
    := idpath.

  Example pfrac_fits_two (a b : R) (c d e : R)
    : pfrac_fits [(a, 2%nat), (b, 1%nat)] [[c, d], [e]]
    := ((idpath, (idpath, tt))).

  Example pfrac_nums_two (a b : R) (c d e : R)
    : pfrac_nums [(a, 2%nat), (b, 1%nat)] [[c, d], [e]] = [pfrac_num a [c, d], pfrac_num b [e]]
    := idpath.

  (** * 2. Values *)

  Context `{Funext}.

  Lemma eval_npow (F : P) (m : nat) (z : R) : eval (npow F m) z = npow (eval F z) m.
  Proof. exact (ringhom_npow (peval idmap z) F m). Qed.

  (** The numerator at [z] is the polynomial with coefficients [cs] at [z - λ]. *)
  Lemma eval_pfrac_num (a : R) (cs : list R) (z : R)
    : eval (pfrac_num a cs) z = leval idmap (z - a) cs.
  Proof.
    induction cs as [| c cs IH]; [exact (ringhom_zero (peval idmap z)) |].
    cbn [pfrac_num leval]. rewrite eval_plus, eval_const, eval_mult, eval_linear_factor, IH.
    reflexivity.
  Qed.

  (** At its root the numerator is its first constant. *)
  Lemma eval_pfrac_num_root (a c : R) (cs : list R) : eval (pfrac_num a (c :: cs)) a = c.
  Proof.
    cbn [pfrac_num]. rewrite eval_plus, eval_const, eval_mult, eval_linear_factor.
    cring_paths.
  Qed.

  Lemma eval_pfrac_den_cons (a : R) (m : nat) (l : list (R * nat)) (z : R)
    : eval (pfrac_den ((a, m) :: l)) z = npow (z - a) m * eval (pfrac_den l) z.
  Proof.
    cbn [pfrac_den]. rewrite eval_mult, eval_npow, eval_linear_factor. reflexivity.
  Qed.

End Shapes.

Section Nonzero.

  Context `{Funext} {K : Type} `{IsDecField K}.

  Lemma npow_nonzero (x : K) (hx : x <> 0) (m : nat) : npow x m <> 0.
  Proof.
    induction m as [| m IH]; [exact decfield_nontrivial |].
    exact (decfield_mult_nonzero x _ hx IH).
  Qed.

  (** The denominator does not vanish off its roots. *)
  Lemma pfrac_den_ne (l : list (K * nat)) (z : K) (hz : ~ InList z (list_map fst l))
    : eval (pfrac_den l) z <> 0.
  Proof.
    induction l as [| [a m] l IH].
    - change (eval (const 1) z <> 0). rewrite eval_const. exact decfield_nontrivial.
    - rewrite eval_pfrac_den_cons. apply decfield_mult_nonzero.
      + apply npow_nonzero. intro e. apply hz. left. cbn [fst].
        transitivity ((z - a) + a); [rewrite e |]; cring_paths.
      + apply IH. intro i. exact (hz (inr i)).
  Qed.

End Nonzero.
