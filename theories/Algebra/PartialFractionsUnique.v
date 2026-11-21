(** Uniqueness of the partial fraction decomposition with linear
    factors, over a decidable field [K]. For a shape [l] with distinct
    roots, two decompositions
    [Q · q + Σⱼ Aⱼ · q/(x - λⱼ)^{mⱼ} = Q' · q + Σⱼ A'ⱼ · q/(x - λⱼ)^{mⱼ}]
    whose numerators have [deg Aⱼ < mⱼ] and [deg A'ⱼ < mⱼ] have [Q = Q']
    and [Aⱼ = A'ⱼ] ([pfrac_unique]); with the numerators written by
    their constants, the constants agree too ([pfrac_unique_consts]),
    so the decomposition of [pfrac_exists] is the only one
    ([pfrac_exists_unique]).

    The key step is Bradley and Cook's Lemma 2.1 ([pfrac_num_zero]): if
    [P(λ) ≠ 0], [deg A < m] and [A · P = (x - λ)^m · T], then [A = 0].
    Evaluating at [λ] gives [A(λ) = 0], so [A = A₁ (x - λ)]; cancel the
    monic [x - λ] and repeat. Uniqueness is then by induction on the
    shape: the terms of the first root that carry no [(x - λ)^m] are
    [(A - A') · q/(x - λ)^m], so the lemma gives [A = A'], and what
    remains is [(x - λ)^m] times the two decompositions over the rest of
    the shape, which cancels.

    Original, following Bradley and Cook, "Two proofs of the existence
    and uniqueness of the partial fraction decomposition", International
    Mathematical Forum 7 (2012), no. 31, 1517–1535: Lemma 2.1 (p. 1520),
    the collecting step of the proof of Proposition 2.3 (p. 1521) and
    Theorem 2.4 (p. 1522). Departures: linear factors only, over any
    decidable field, as their Remark 2.5 allows; the induction is on the
    shape, one root at a time, and the quotients are compared at the
    empty shape, where Theorem 2.4 compares degrees; an exponent may be
    [0].

    Contents:
    1. Degrees and cancellation
    2. Bradley and Cook's Lemma 2.1
    3. Uniqueness

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Monoid Group
  Ring Field DecField Power CRingNormal CRingTactic.
From Quince.Algebra Require Import RingHom PolyList Polynomial PolyRing PolyDegree
  PolyDivision PolyEval PolyRoots PartialFractionsDef PartialFractions.
From Quince.Combinatorics Require Import ListNoDup.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section Cancel.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. Degrees and cancellation *)

  (** The numerator of [m] constants has degree below [m]. *)
  Lemma deg_lt_pfrac_num (a : R) (cs : list R) : deg_lt (pfrac_num a cs) (length cs).
  Proof.
    induction cs as [| c cs IH]; [exact (fun _ => idpath) |].
    cbn [pfrac_num length]. apply deg_lt_plus.
    - exact (deg_lt_mono (const c) 1 (length cs) (fun _ => idpath)).
    - destruct (length cs) as [| n].
      + rewrite (deg_lt_zero_path _ IH), ring_mult_0_r. exact (fun _ => idpath).
      + exact (snd (pcoeff_mult_top (linear_factor a) _ 1 n
          (snd (ismonicdeg_linear_factor a)) IH)).
  Qed.

  (** A difference [u - v] of equals is [0]. *)
  Lemma zero_of_paths (x u v : P) (e : u = v) (h : x = u - v) : x = 0.
  Proof. refine (h @ _). rewrite e. cring_paths. Qed.

  Lemma cancel_linear_factor (a : R) (D : P) (e : D * linear_factor a = 0) : D = 0.
  Proof.
    apply (monic_mult_vanish (linear_factor a) 1 (ismonicdeg_linear_factor a)).
    rewrite e. exact (fun _ => idpath).
  Qed.

  (** [(x - λ)^m · D = 0] gives [D = 0]. *)
  Lemma cancel_npow_linear_factor (a : R) (m : nat) (D : P)
    (e : npow (linear_factor a) m * D = 0) : D = 0.
  Proof.
    induction m as [| m IH].
    - exact ((monoid_unit_l D)^ @ e).
    - apply IH, (cancel_linear_factor a). refine (_ @ e). cbn [npow]. cring_paths.
  Qed.

  (** The numerator of a root determines its constants. *)
  Lemma pfrac_num_inj (a : R) (cs cs' : list R) (hl : length cs = length cs')
    (e : pfrac_num a cs = pfrac_num a cs') : cs = cs'.
  Proof.
    revert cs' hl e. induction cs as [| c cs IH]; intros [| c' cs'] hl e.
    - reflexivity.
    - exact (Empty_rec (transport (fun n => match n with 0 => Unit | S _ => Empty end)%nat hl tt)).
    - exact (Empty_rec (transport (fun n => match n with 0 => Unit | S _ => Empty end)%nat hl^ tt)).
    - assert (hc : c = c').
      { exact ((eval_pfrac_num_root a c cs)^ @ ap (fun t => eval t a) e
               @ eval_pfrac_num_root a c' cs'). }
      destruct hc. apply (ap (cons c)), IH; [exact (ap (fun n => match n with 0 => 0 | S k => k end)%nat hl) |].
      apply (group_eq_of_op_inv (op := plus)), (cancel_linear_factor a).
      refine (zero_of_paths _ _ _ e _). cbn [pfrac_num]. cring_paths.
  Qed.

End Cancel.

Section Unique.

  Context `{Funext} {K : Type} `{IsDecField K}.

  Local Notation P := (poly (R := K)).

  (** * 2. Bradley and Cook's Lemma 2.1 *)

  (** Bradley and Cook, Lemma 2.1, with the numerator
      [A = A₁ (x - r)^{k-1} + ⋯ + A_k] of degree below [k] in place of its
      constants: if [P(λ) ≠ 0], [deg A < m] and [A · P = (x - λ)^m · T],
      then [A = 0]. *)
  Theorem pfrac_num_zero (Pd : P) (a : K) (hP : eval Pd a <> 0) (m : nat)
    : forall (A T : P), deg_lt A m -> A * Pd = npow (linear_factor a) m * T -> A = 0.
  Proof.
    induction m as [| m IH]; intros A T hA e; [exact (deg_lt_zero_path A hA) |].
    assert (h0 : eval A a = 0).
    { assert (e' : eval Pd a * eval A a = 0).
      { refine (_ @ ap (fun t => eval t a) e @ _).
        - rewrite eval_mult. cring_paths.
        - cbn [npow]. rewrite !eval_mult, eval_linear_factor. cring_paths. }
      refine (decfield_div_unique _ _ _ hP e' @ _). cring_paths. }
    pose proof (factor_theorem A a h0) as eA.
    set (A1 := pdiv (linear_factor a) 1 (ismonicdeg_linear_factor a) A) in eA.
    assert (hA1 : deg_lt A1 m).
    { apply (deg_lt_mult_monic (linear_factor a) A1 1 m (ismonicdeg_linear_factor a)).
      exact (transport (fun t => deg_lt t (S m)) eA hA). }
    rewrite eA. refine (_ @ ring_mult_0_l _). apply (ap (fun t => t * _)).
    apply (IH A1 T hA1), (group_eq_of_op_inv (op := plus)), (cancel_linear_factor a).
    refine (zero_of_paths _ _ _ e _). rewrite eA. cbn [npow]. cring_paths.
  Qed.

  (** * 3. Uniqueness *)

  (** The [j]-th numerator has degree below [mⱼ]. *)
  Fixpoint pfrac_degs (l : list (K * nat)) (As : list P) : Type
    := match l, As with
       | nil, nil => Unit
       | (a, m) :: l, A :: As => deg_lt A m * pfrac_degs l As
       | _, _ => Empty
       end.

  Example pfrac_degs_nil : pfrac_degs nil nil := tt.

  Example pfrac_degs_one (a c : K)
    : pfrac_degs [(a, 1%nat)] [const c]
    := ((fun _ => idpath), tt).

  (** The numerators of constants that fit a shape have the degrees it
      asks. *)
  Lemma pfrac_degs_nums (l : list (K * nat)) (css : list (list K)) (hf : pfrac_fits l css)
    : pfrac_degs l (pfrac_nums l css).
  Proof.
    revert css hf. induction l as [| [a m] l IH]; intros [| cs css] hf.
    - exact tt.
    - destruct hf.
    - destruct hf.
    - destruct hf as [hc hf]. split; [| exact (IH css hf)].
      destruct hc. apply deg_lt_pfrac_num.
  Qed.

  (** Bradley and Cook, Theorem 2.4, for linear factors: the quotient and
      the numerators are unique. *)
  Theorem pfrac_unique (l : list (K * nat)) (hl : list_nodup (list_map fst l))
    : forall (Q Q' : P) (As As' : list P), pfrac_degs l As -> pfrac_degs l As'
      -> Q * pfrac_den l + pfrac_sum l As = Q' * pfrac_den l + pfrac_sum l As'
      -> prod (Q = Q') (As = As').
  Proof.
    induction l as [| [a m] l IH]; intros Q Q' [| A As] [| A' As'] hd hd' e;
      try solve [destruct hd | destruct hd'].
    - split; [| reflexivity].
      cbn [pfrac_den pfrac_sum] in e.
      exact ((monoid_unit_r Q)^ @ (monoid_unit_r _)^ @ e @ monoid_unit_r _ @ monoid_unit_r Q').
    - destruct hl as [ha hl]. destruct hd as [hA hd], hd' as [hA' hd'].
      cbn [pfrac_den pfrac_sum] in e.
      assert (eA : A = A').
      { apply (group_eq_of_op_inv (op := plus)).
        refine (pfrac_num_zero (pfrac_den l) a (pfrac_den_ne l a ha) m _
          ((Q' - Q) * pfrac_den l + pfrac_sum l As' - pfrac_sum l As)
          (deg_lt_plus _ _ _ hA (deg_lt_neg _ _ hA')) _).
        apply (group_eq_of_op_inv (op := plus)). refine (zero_of_paths _ _ _ e _). cring_paths. }
      destruct eA.
      assert (e' : Q * pfrac_den l + pfrac_sum l As = Q' * pfrac_den l + pfrac_sum l As').
      { apply (group_eq_of_op_inv (op := plus)), (cancel_npow_linear_factor a m).
        refine (zero_of_paths _ _ _ e _). cring_paths. }
      destruct (IH hl Q Q' As As' hd hd' e') as [eQ eAs].
      exact (eQ, ap (cons A) eAs).
  Qed.

  (** The constants are unique too. *)
  Theorem pfrac_unique_consts (l : list (K * nat)) (hl : list_nodup (list_map fst l))
    (Q Q' : P) (css css' : list (list K)) (hf : pfrac_fits l css) (hf' : pfrac_fits l css')
    (e : Q * pfrac_den l + pfrac_sum l (pfrac_nums l css)
         = Q' * pfrac_den l + pfrac_sum l (pfrac_nums l css'))
    : prod (Q = Q') (css = css').
  Proof.
    destruct (pfrac_unique l hl Q Q' _ _ (pfrac_degs_nums l css hf)
      (pfrac_degs_nums l css' hf') e) as [eQ eN].
    refine (eQ, _). clear e eQ hl.
    revert css css' hf hf' eN. induction l as [| [a m] l IH];
      intros [| cs css] [| cs' css'] hf hf' eN;
      try solve [destruct hf | destruct hf'].
    - reflexivity.
    - destruct hf as [hc hf], hf' as [hc' hf'].
      cbn [pfrac_nums] in eN.
      refine (ap011 cons (pfrac_num_inj a cs cs' (hc @ hc'^) (ap (fun t : list P => match t with nil => 0 | x :: _ => x end) eN))
        (IH css css' hf hf' (ap (@tail P) eN))).
  Qed.

  (** The decomposition that [pfrac_exists] computes is the only one. *)
  Corollary pfrac_exists_unique (l : list (K * nat)) (hl : list_nodup (list_map fst l))
    (f Q : P) (css : list (list K)) (hf : pfrac_fits l css)
    (e : f = Q * pfrac_den l + pfrac_sum l (pfrac_nums l css))
    : prod (Q = (pfrac_exists l hl f).1) (css = (pfrac_exists l hl f).2.1).
  Proof.
    destruct (pfrac_exists l hl f) as [Q' [css' [hf' e']]]. cbn [proj1 proj2].
    exact (pfrac_unique_consts l hl Q Q' css css' hf hf' (e^ @ e')).
  Qed.

End Unique.
