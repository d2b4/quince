(** Partial fractions with linear factors, as values. A decomposition
    [f = Q · q + Σⱼ Aⱼ · q/(x - λⱼ)^{mⱼ}] of [PartialFractions], with
    [q = Π (x - λⱼ)^{mⱼ}], is an identity of polynomials. Evaluation at a
    point [z] of a decidable field off the roots is the ring map of
    [PartialFractionsRingHom] with [uⱼ = 1/(z - λⱼ)], which gives de
    Oliveira's decomposition
    [f(z)/q(z) = Q(z) + Σⱼ Σ_{k=1}^{mⱼ} c_{j,k}/(z - λⱼ)ᵏ] ([pfrac_eval]).
    The denominator is monic of degree [Σ mⱼ] ([ismonicdeg_pfrac_den]) and
    the sum of degree below it ([deg_lt_pfrac_sum]), so [Q] and the sum
    are the quotient and remainder of [f] by [q] ([pfrac_division]), and
    [Q = 0] when [deg f < Σ mⱼ] ([pfrac_proper]).

    Original, following de Oliveira, "The exponential matrix: an explicit
    formula by an elementary method", arXiv 1803.11250v1, Theorem 1
    (p. 6), for [pfrac_eval], and Bradley and Cook, "Two proofs of the
    existence and uniqueness of the partial fraction decomposition",
    International Mathematical Forum 7 (2012), no. 31, 1517–1535,
    Corollary 4.9 (p. 1529), for [pfrac_proper], proved by the uniqueness
    of division instead of their norm argument. Departures from de
    Oliveira: [f] is a polynomial, not a power series; the field is any
    decidable field, not [C]; the theorem holds for any decomposition, with
    no distinctness of the roots; an exponent may be [0]; the formula for
    the constants by derivatives is not proved.

    Contents:
    1. Degrees
    2. Values
    3. Quotient and remainder

    Layer: Algebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List Operations Notations Monoid Group
  Ring Field DecField Power CRingNormal CRingTactic.
From Quince.Algebra Require Import RingHom Polynomial PolyRing PolyDegree
  PolyEval PolyDivision PolyRoots PartialFractionsDef PartialFractions
  PartialFractionsUnique PartialFractionsRingHom.
From Quince.Combinatorics Require Import ListNoDup.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section Degrees.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. Degrees *)

  (** [Σⱼ mⱼ], the degree of the denominator. *)
  Fixpoint pfrac_deg (l : list (R * nat)) : nat
    := match l with
       | nil => 0
       | (a, m) :: l => Core.nat_add m (pfrac_deg l)
       end.

  Example pfrac_deg_two (a b : R) : pfrac_deg [(a, 2%nat), (b, 3%nat)] = 5%nat
    := idpath.

  Lemma ismonicdeg_mult (F G : P) (m d : nat) (hF : IsMonicDeg F m) (hG : IsMonicDeg G d)
    : IsMonicDeg (F * G) (Core.nat_add m d).
  Proof.
    destruct (pcoeff_mult_top F G m d (snd hF) (snd hG)) as [e h].
    refine (_, h). rewrite e, (fst hF), (fst hG). exact (monoid_unit_l 1).
  Qed.

  Lemma ismonicdeg_npow_linear_factor (a : R) (m : nat)
    : IsMonicDeg (npow (linear_factor a) m) m.
  Proof.
    induction m as [| m IH]; [exact ismonicdeg_one |].
    exact (ismonicdeg_mult _ _ 1 m (ismonicdeg_linear_factor a) IH).
  Qed.

  Lemma ismonicdeg_pfrac_den (l : list (R * nat)) : IsMonicDeg (pfrac_den l) (pfrac_deg l).
  Proof.
    induction l as [| [a m] l IH]; [exact ismonicdeg_one |].
    exact (ismonicdeg_mult _ _ m _ (ismonicdeg_npow_linear_factor a m) IH).
  Qed.

  (** A product with a monic factor of degree [d] adds [d] to a degree bound. *)
  Lemma deg_lt_mult_monic_r (F G : P) (a d : nat) (hF : deg_lt F a) (hG : IsMonicDeg G d)
    : deg_lt (F * G) (Core.nat_add a d).
  Proof.
    destruct a as [| a].
    - rewrite (deg_lt_zero_path F hF), ring_mult_0_l. intros k. reflexivity.
    - exact (snd (pcoeff_mult_top F G a d hF (snd hG))).
  Qed.

End Degrees.

Section Values.

  Context `{Funext} {K : Type} `{IsDecField K}.

  Local Notation P := (poly (R := K)).

  (** * 2. Values *)

  (** [Σ_{k=1}^{m} a_{m-k} / (z - λ)ᵏ] for [cs = [a₀, …, a_{m-1}]]. *)
  Fixpoint pfrac_value_consts (z a : K) (cs : list K) : K
    := match cs with
       | nil => 0
       | c :: cs => c / npow (z - a) (S (length cs)) + pfrac_value_consts z a cs
       end.

  (** [Σⱼ Σ_{k=1}^{mⱼ} c_{j,k} / (z - λⱼ)ᵏ]. *)
  Fixpoint pfrac_value (z : K) (l : list (K * nat)) (css : list (list K)) : K
    := match l, css with
       | (a, m) :: l, cs :: css => pfrac_value_consts z a cs + pfrac_value z l css
       | _, _ => 0
       end.

  Example pfrac_value_one (z a c : K)
    : pfrac_value z [(a, 1%nat)] [[c]] = (c / npow (z - a) 1 + 0) + 0
    := idpath.

  Lemma decfield_inv_npow (x : K) (hx : x <> 0) (k : nat) : / npow x k = npow (/ x) k.
  Proof.
    apply decfield_inv_unique. rewrite <- (npow_mult_distrib (IsCommutativeMonoid0 := iscommutativemonoid_mult_iscommutativering)), (decfield_inv_l x hx).
    exact (npow_one_l k).
  Qed.

  Lemma pfrac_units_eval (z : K) (l : list (K * nat)) (hz : ~ InList z (list_map fst l))
    : pfrac_units (peval idmap z) (fun a => / (z - a)) l.
  Proof.
    induction l as [| [a m] l IH]; [exact tt |]. split.
    - change (/ (z - a) * eval (linear_factor a) z = 1).
      rewrite eval_linear_factor. apply decfield_inv_l. intro e. apply hz. left. cbn [fst].
      transitivity ((z - a) + a); [rewrite e |]; cring_paths.
    - apply IH. intro i. exact (hz (inr i)).
  Qed.

  Lemma pfrac_uvalue_eval (z : K) (l : list (K * nat)) (hz : ~ InList z (list_map fst l))
    (css : list (list K))
    : pfrac_uvalue (peval idmap z) (fun a => / (z - a)) l css = pfrac_value z l css.
  Proof.
    revert css. induction l as [| [a m] l IH]; intros [| cs css]; try reflexivity.
    cbn [pfrac_uvalue pfrac_value]. refine (ap011 plus _ (IH (fun i => hz (inr i)) css)).
    assert (ha : z - a <> 0).
    { intro e. apply hz. left. cbn [fst].
      transitivity ((z - a) + a); [rewrite e |]; cring_paths. }
    induction cs as [| c cs IHc]; [reflexivity |].
    cbn [pfrac_uconsts pfrac_value_consts]. refine (ap011 plus _ IHc).
    change (eval (const c) z * npow (/ (z - a)) (S (length cs))
      = c * / npow (z - a) (S (length cs))).
    rewrite eval_const, (decfield_inv_npow _ ha). reflexivity.
  Qed.

  (** de Oliveira, Theorem 1, the decomposition of [f(z)/q(z)] at every
      [z] off the roots, for any decomposition of [f] as an identity of
      polynomials. *)
  Theorem pfrac_eval (l : list (K * nat)) (f Q : P) (css : list (list K))
    (hf : pfrac_fits l css) (e : f = Q * pfrac_den l + pfrac_sum l (pfrac_nums l css))
    (z : K) (hz : ~ InList z (list_map fst l))
    : eval f z / eval (pfrac_den l) z = eval Q z + pfrac_value z l css.
  Proof.
    pose proof (hu := pfrac_units_eval z l hz).
    rewrite (decfield_inv_unique _ _ ((cring_mult_comm _ _) @ pfrac_ringhom_den (peval idmap z) _ l hu)).
    rewrite <- (pfrac_uvalue_eval z l hz css).
    exact (pfrac_ringhom (peval idmap z) _ l hu f Q css hf e).
  Qed.

  (** * 3. Quotient and remainder *)

  (** The sum has degree below [Σ mⱼ] when each [Aⱼ] has degree below [mⱼ]. *)
  Lemma deg_lt_pfrac_sum (l : list (K * nat)) (As : list P) (hd : pfrac_degs l As)
    : deg_lt (pfrac_sum l As) (pfrac_deg l).
  Proof.
    revert As hd. induction l as [| [a m] l IH]; intros [| A As] hd;
      try solve [destruct hd | exact (fun k => idpath)].
    destruct hd as [hA hd]. cbn [pfrac_sum pfrac_deg].
    apply deg_lt_plus.
    - exact (deg_lt_mult_monic_r A _ m _ hA (ismonicdeg_pfrac_den l)).
    - rewrite (cring_mult_comm (npow _ m) _), (nat_add_comm m).
      exact (deg_lt_mult_monic_r _ _ _ m (IH As hd) (ismonicdeg_npow_linear_factor a m)).
  Qed.

  (** In a decomposition, [Q] is the quotient and the sum the remainder of
      [f] by the monic [q]. *)
  Theorem pfrac_division (l : list (K * nat)) (f Q : P) (css : list (list K))
    (hf : pfrac_fits l css) (e : f = Q * pfrac_den l + pfrac_sum l (pfrac_nums l css))
    : prod (Q = pdiv (pfrac_den l) (pfrac_deg l) (ismonicdeg_pfrac_den l) f)
        (pfrac_sum l (pfrac_nums l css) = pmod (pfrac_den l) (pfrac_deg l) (ismonicdeg_pfrac_den l) f).
  Proof.
    exact (division_unique _ _ (ismonicdeg_pfrac_den l) _ _ _ _
      (e^ @ pdiv_pmod _ _ (ismonicdeg_pfrac_den l) f)
      (deg_lt_pfrac_sum l _ (pfrac_degs_nums l css hf)) (deg_lt_pmod _ _ _ f)).
  Qed.

  (** Bradley and Cook, Corollary 4.9: for [deg f < deg q] the quotient
      is [0]. *)
  Corollary pfrac_proper (l : list (K * nat)) (f Q : P) (css : list (list K))
    (hf : pfrac_fits l css) (e : f = Q * pfrac_den l + pfrac_sum l (pfrac_nums l css))
    (hdeg : deg_lt f (pfrac_deg l))
    : Q = 0.
  Proof.
    refine (fst (division_unique _ _ (ismonicdeg_pfrac_den l) Q 0 _ f (e^ @ _)
      (deg_lt_pfrac_sum l _ (pfrac_degs_nums l css hf)) hdeg)).
    rewrite ring_mult_0_l. exact (monoid_unit_l f)^.
  Qed.

  (** For the decomposition [pfrac_exists] computes. *)
  Corollary pfrac_exists_division (l : list (K * nat)) (hl : list_nodup (list_map fst l)) (f : P)
    : (pfrac_exists l hl f).1 = pdiv (pfrac_den l) (pfrac_deg l) (ismonicdeg_pfrac_den l) f.
  Proof.
    destruct (pfrac_exists l hl f) as [Q [css [hf e]]].
    exact (fst (pfrac_division l f Q css hf e)).
  Qed.

End Values.
