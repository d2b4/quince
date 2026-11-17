(** Existence of the partial fraction decomposition with linear factors,
    over a decidable field [K]. For a shape [l] of roots [λⱼ] with
    exponents [mⱼ], the [λⱼ] distinct, every polynomial [f] is
    [f = Q · q + Σⱼ Aⱼ · q/(x - λⱼ)^{mⱼ}] with [q] the denominator of
    the shape and each numerator [Aⱼ] given by [mⱼ] constants
    ([pfrac_exists]); divided by [q], this is
    [f/q = Q + Σⱼ Σ_{k=1}^{mⱼ} C_{jk}/(x - λⱼ)ᵏ]. The constants and the
    quotient are values, computed root by root.

    One step ([pfrac_step]): for [P(λ) ≠ 0] and any [r], with
    [c = r(λ)/P(λ)], the polynomial [r - c · P] vanishes at [λ], so the
    factor theorem writes it as [(x - λ) · s]. Repeating the step [m]
    times on the quotient peels [λ] off [r]:
    [r = (a₀ + (x - λ)(a₁ + ⋯)) · P + (x - λ)^m · s] ([pfrac_peel]).
    Existence is by induction on the shape: peel the first root [λ]
    from [f] against the denominator of the rest, which does not vanish
    at [λ] since the roots are distinct, and decompose the remainder [s]
    over the rest.

    Original, following de Oliveira, "The exponential matrix: an
    explicit formula by an elementary method", arXiv 1803.11250v1,
    Theorem 1 (p. 6) and the part "Decomposition" of its proof (p. 7),
    whose step is [pfrac_step]. Departures: [f] is a polynomial, not a
    power series; [K] is any decidable field, not [C]; the identity is
    one of polynomials, with the fractions multiplied out; an exponent
    may be [0] and [f] may have any degree; the induction peels a whole
    root at a time, on the shape, where the paper inducts on the degree
    of the denominator; and the formula for the constants by
    derivatives is not proved.

    Contents:
    1. One step
    2. Peeling a root
    3. Existence

    Layer: Algebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Monoid Group
  Ring Field DecField Power CRingNormal CRingTactic.
From Quince.Algebra Require Import RingHom PolyList Polynomial PolyRing PolyDegree
  PolyDivision PolyEval PolyRoots PartialFractionsDef.
From Quince.Combinatorics Require Import ListNoDup.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section Exists.

  Context `{Funext} {K : Type} `{IsDecField K}.

  Local Notation P := (poly (R := K)).

  (** * 1. One step *)

  (** The quotient of [F] by [x - λ]. *)
  Definition pfrac_quot (a : K) (F : P) : P
    := pdiv (linear_factor a) 1 (ismonicdeg_linear_factor a) F.

  (** The constant of one step, [r(λ)/P(λ)]. *)
  Definition pfrac_step_const (Pd r : P) (a : K) : K := eval r a / eval Pd a.

  (** What one step leaves, the quotient of [r - c · P] by [x - λ]. *)
  Definition pfrac_step_rest (Pd r : P) (a : K) : P
    := pfrac_quot a (r - const (pfrac_step_const Pd r a) * Pd).

  Example pfrac_step_const_def (Pd r : P) (a : K)
    : pfrac_step_const Pd r a = eval r a * / eval Pd a
    := idpath.

  Lemma eval_minus (F G : P) (z : K) : eval (F - G) z = eval F z - eval G z.
  Proof. rewrite eval_plus. exact (ap (plus _) (ringhom_neg (peval idmap z) G)). Qed.

  (** [r = c · P + (x - λ) · s] for [P(λ) ≠ 0]. *)
  Theorem pfrac_step (Pd r : P) (a : K) (hP : eval Pd a <> 0)
    : r = const (pfrac_step_const Pd r a) * Pd + linear_factor a * pfrac_step_rest Pd r a.
  Proof.
    set (c := pfrac_step_const Pd r a).
    assert (h : eval (r - const c * Pd) a = 0).
    { rewrite eval_minus, eval_mult, eval_const.
      transitivity (eval r a - eval Pd a * c); [cring_paths |].
      rewrite (decfield_div_cancel _ _ hP). cring_paths. }
    unfold pfrac_step_rest, pfrac_quot. fold c.
    refine (_ @ ap (fun t => const c * Pd + t) (factor_theorem _ a h) @ _); cring_paths.
  Qed.

  (** * 2. Peeling a root *)

  (** [r = pfrac_num λ cs · P + (x - λ)^m · s] with [m] constants [cs]. *)
  Definition pfrac_peel (Pd : P) (a : K) (hP : eval Pd a <> 0) (m : nat)
    : forall r : P, {cs : list K & {s : P & prod (length cs = m)
        (r = pfrac_num a cs * Pd + npow (linear_factor a) m * s)}}.
  Proof.
    induction m as [| m IH]; intro r.
    - refine (nil; r; (idpath, _)). cbn [pfrac_num npow]. cring_paths.
    - destruct (IH (pfrac_step_rest Pd r a)) as [cs [s [hl e]]].
      refine (pfrac_step_const Pd r a :: cs; s; (ap S hl, _)).
      refine (pfrac_step Pd r a hP @ ap (fun t => _ + linear_factor a * t) e @ _).
      cbn [pfrac_num npow]. cring_paths.
  Defined. (* data: the constants [cs] and the rest [s] are values *)

  Example pfrac_peel_zero (Pd : P) (a : K) (hP : eval Pd a <> 0) (r : P)
    : (pfrac_peel Pd a hP 0 r).1 = nil
    := idpath.

  Example pfrac_peel_one (Pd : P) (a : K) (hP : eval Pd a <> 0) (r : P)
    : (pfrac_peel Pd a hP 1 r).1 = [pfrac_step_const Pd r a]
    := idpath.

  (** * 3. Existence *)

  (** de Oliveira, Theorem 1, the decomposition, with the fractions
      multiplied out by the denominator. *)
  Definition pfrac_exists (l : list (K * nat)) (hl : list_nodup (list_map fst l))
    : forall f : P, {Q : P & {css : list (list K) & prod (pfrac_fits l css)
        (f = Q * pfrac_den l + pfrac_sum l (pfrac_nums l css))}}.
  Proof.
    induction l as [| [a m] l IH]; intro f.
    - refine (f; nil; (tt, _)).
      exact ((monoid_unit_r _)^ @ (ap (fun t => t + 0) (monoid_unit_r f))^).
    - destruct hl as [ha hl].
      destruct (pfrac_peel (pfrac_den l) a (pfrac_den_ne l a ha) m f) as [cs [s [hc e]]].
      destruct (IH hl s) as [Q [css [hf e']]].
      refine (Q; cs :: css; ((hc, hf), _)).
      refine (e @ _). rewrite e'. cbn [pfrac_den pfrac_sum pfrac_nums]. cring_paths.
  Defined. (* data: the quotient [Q] and the constants [css] are values *)

  Example pfrac_exists_nil (f : P) : (pfrac_exists nil tt f).1 = f := idpath.

End Exists.
