(** Partial fractions with linear factors under a ring map. A
    decomposition [f = Q · q + Σⱼ Aⱼ · q/(x - λⱼ)^{mⱼ}] of
    [PartialFractions], with [q = Π (x - λⱼ)^{mⱼ}], is an identity of
    polynomials. Under a ring map [φ] out of [poly R] to a commutative ring
    [B], with elements [uⱼ] such that [uⱼ · φ(x - λⱼ) = 1], it reads
    [φ(f) · Π uⱼ^{mⱼ} = φ(Q) + Σⱼ Σ_{k=1}^{mⱼ} φ(c_{j,k}) uⱼᵏ]
    ([pfrac_ringhom]): [φ(q) · Π uⱼ^{mⱼ} = 1] ([pfrac_ringhom_den]), each
    term [Aⱼ · q/(x - λⱼ)^{mⱼ}] goes to [φ(Aⱼ) uⱼ^{mⱼ}]
    ([pfrac_ringhom_sum]), and a numerator [a₀ + a₁ (x - λ) + ⋯] to
    [Σ_k φ(a_{m-k}) uᵏ] ([pfrac_ringhom_num]). No distinctness of the
    roots is needed. Evaluation at a point off the roots is the case of
    [PartialFractionsEval].

    Original. The statement is Mathlib's
    [Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse]
    (commit 56a00585, [Mathlib/Algebra/Polynomial/PartialFractions.lean],
    line 341) for linear factors, taken as a statement only and proved
    afresh, by induction on the shape. Departures: the factors are
    [x - λⱼ], so Mathlib's coprimality and degree conditions are not
    needed; the shape is a list; the target is any commutative ring with
    a ring map from [poly R], not an [R[X]]-algebra; the inverses are a
    function [u] on the roots.

    Contents:
    1. Images of the pieces
    2. The image of a decomposition

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Monoid Group
  Ring Power CRingNormal CRingTactic.
From Quince.Algebra Require Import RingHom Polynomial PolyRing PolyRoots
  PartialFractionsDef.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section RingMap.

  Context `{Funext} {R : Type} `{IsCommutativeRing R} {B : Type} `{IsCommutativeRing B}
    (phi : poly (R := R) -> B) `{!IsRingHom phi}.

  Local Notation P := (poly (R := R)).

  (** * 1. Images of the pieces *)

  (** [u λⱼ] inverts [φ(x - λⱼ)] for every root of the shape. *)
  Fixpoint pfrac_units (u : R -> B) (l : list (R * nat)) : Type
    := match l with
       | nil => Unit
       | (a, m) :: l => (u a * phi (linear_factor a) = 1) * pfrac_units u l
       end.

  (** [Π uⱼ^{mⱼ}], the image of [1/q]. *)
  Fixpoint pfrac_uden (u : R -> B) (l : list (R * nat)) : B
    := match l with
       | nil => 1
       | (a, m) :: l => npow (u a) m * pfrac_uden u l
       end.

  (** [Σⱼ φ(Aⱼ) uⱼ^{mⱼ}], the image of [Σⱼ Aⱼ/(x - λⱼ)^{mⱼ}]. *)
  Fixpoint pfrac_uterms (u : R -> B) (l : list (R * nat)) (As : list P) : B
    := match l, As with
       | (a, m) :: l, A :: As => phi A * npow (u a) m + pfrac_uterms u l As
       | _, _ => 0
       end.

  (** [Σ_{k=1}^{m} φ(a_{m-k}) vᵏ] for [cs = [a₀, …, a_{m-1}]], the image
      of [pfrac_num λ cs / (x - λ)^m] when [v] inverts [φ(x - λ)]. *)
  Fixpoint pfrac_uconsts (v : B) (cs : list R) : B
    := match cs with
       | nil => 0
       | c :: cs => phi (const c) * npow v (S (length cs)) + pfrac_uconsts v cs
       end.

  (** [Σⱼ Σ_{k=1}^{mⱼ} φ(c_{j,k}) uⱼᵏ]. *)
  Fixpoint pfrac_uvalue (u : R -> B) (l : list (R * nat)) (css : list (list R)) : B
    := match l, css with
       | (a, m) :: l, cs :: css => pfrac_uconsts (u a) cs + pfrac_uvalue u l css
       | _, _ => 0
       end.

  Example pfrac_uconsts_two (v : B) (c d : R)
    : pfrac_uconsts v [c, d] = phi (const c) * npow v 2 + (phi (const d) * npow v 1 + 0)
    := idpath.

  Example pfrac_uden_two (u : R -> B) (a b : R)
    : pfrac_uden u [(a, 2%nat), (b, 1%nat)] = npow (u a) 2 * (npow (u b) 1 * 1)
    := idpath.

  Example pfrac_units_one (u : R -> B) (a : R) (m : nat)
    : pfrac_units u [(a, m)] = ((u a * phi (linear_factor a) = 1) * Unit)
    := idpath.

  Example pfrac_uterms_one (u : R -> B) (a : R) (m : nat) (A : P)
    : pfrac_uterms u [(a, m)] [A] = phi A * npow (u a) m + 0
    := idpath.

  Example pfrac_uvalue_one (u : R -> B) (a c : R)
    : pfrac_uvalue u [(a, 1%nat)] [[c]] = (phi (const c) * npow (u a) 1 + 0) + 0
    := idpath.

  Lemma ringhom_npow_unit (a : R) (v : B) (hv : v * phi (linear_factor a) = 1) (m : nat)
    : phi (npow (linear_factor a) m) * npow v m = 1.
  Proof.
    rewrite (ringhom_npow phi), <- (npow_mult_distrib (IsCommutativeMonoid0 := iscommutativemonoid_mult_iscommutativering)).
    refine (ap (fun t => npow t m) (_ @ hv) @ npow_one_l m). cring_paths.
  Qed.

  Lemma pfrac_ringhom_den (u : R -> B) (l : list (R * nat)) (hu : pfrac_units u l)
    : phi (pfrac_den l) * pfrac_uden u l = 1.
  Proof.
    induction l as [| [a m] l IH].
    { cbn [pfrac_den pfrac_uden]. rewrite (ringhom_one phi). cring_paths. }
    destruct hu as [ha hu]. cbn [pfrac_den pfrac_uden]. rewrite (ringhom_mult phi).
    transitivity ((phi (npow (linear_factor a) m) * npow (u a) m) * (phi (pfrac_den l) * pfrac_uden u l));
      [cring_paths |].
    rewrite (ringhom_npow_unit a (u a) ha m), (IH hu). cring_paths.
  Qed.

  Lemma pfrac_ringhom_sum (u : R -> B) (l : list (R * nat)) (hu : pfrac_units u l) (As : list P)
    : phi (pfrac_sum l As) * pfrac_uden u l = pfrac_uterms u l As.
  Proof.
    revert As. induction l as [| [a m] l IH]; intros [| A As];
      try exact (ap (fun t => t * _) (ringhom_zero phi) @ ring_mult_0_l _).
    destruct hu as [ha hu]. cbn [pfrac_sum pfrac_uden pfrac_uterms].
    rewrite (ringhom_plus phi), !(ringhom_mult phi).
    transitivity (phi A * npow (u a) m * (phi (pfrac_den l) * pfrac_uden u l)
      + (phi (npow (linear_factor a) m) * npow (u a) m) * (phi (pfrac_sum l As) * pfrac_uden u l));
      [cring_paths |].
    rewrite (pfrac_ringhom_den u l hu), (ringhom_npow_unit a (u a) ha m), (IH hu As).
    cring_paths.
  Qed.

  Lemma pfrac_ringhom_num (a : R) (v : B) (hv : v * phi (linear_factor a) = 1) (cs : list R)
    : phi (pfrac_num a cs) * npow v (length cs) = pfrac_uconsts v cs.
  Proof.
    induction cs as [| c cs IH]; [exact (ap (fun t => t * _) (ringhom_zero phi) @ ring_mult_0_l _) |].
    cbn [pfrac_num pfrac_uconsts length npow]. rewrite (ringhom_plus phi), (ringhom_mult phi).
    transitivity (phi (const c) * (v * npow v (length cs))
      + (v * phi (linear_factor a)) * (phi (pfrac_num a cs) * npow v (length cs)));
      [cring_paths |].
    rewrite hv, IH. cring_paths.
  Qed.

  Lemma pfrac_uterms_nums (u : R -> B) (l : list (R * nat)) (hu : pfrac_units u l)
    (css : list (list R)) (hf : pfrac_fits l css)
    : pfrac_uterms u l (pfrac_nums l css) = pfrac_uvalue u l css.
  Proof.
    revert css hf. induction l as [| [a m] l IH]; intros [| cs css] hf;
      try solve [destruct hf | reflexivity].
    destruct hu as [ha hu], hf as [hc hf]. cbn [pfrac_nums pfrac_uterms pfrac_uvalue].
    destruct hc. rewrite (pfrac_ringhom_num a (u a) ha cs), (IH hu css hf). reflexivity.
  Qed.

  (** * 2. The image of a decomposition *)

  (** The image of a decomposition under a ring map that inverts each
      [x - λⱼ]: [φ(f) Π uⱼ^{mⱼ} = φ(Q) + Σⱼ Σ_{k=1}^{mⱼ} φ(c_{j,k}) uⱼᵏ].
      Mathlib's [mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse]
      for linear factors. *)
  Theorem pfrac_ringhom (u : R -> B) (l : list (R * nat)) (hu : pfrac_units u l)
    (f Q : P) (css : list (list R)) (hf : pfrac_fits l css)
    (e : f = Q * pfrac_den l + pfrac_sum l (pfrac_nums l css))
    : phi f * pfrac_uden u l = phi Q + pfrac_uvalue u l css.
  Proof.
    rewrite e, (ringhom_plus phi), (ringhom_mult phi).
    transitivity (phi Q * (phi (pfrac_den l) * pfrac_uden u l)
      + phi (pfrac_sum l (pfrac_nums l css)) * pfrac_uden u l); [cring_paths |].
    rewrite (pfrac_ringhom_den u l hu), (pfrac_ringhom_sum u l hu), (pfrac_uterms_nums u l hu css hf).
    cring_paths.
  Qed.

End RingMap.
