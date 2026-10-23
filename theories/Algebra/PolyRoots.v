(** Roots of polynomials. The linear factor [x - a] is monic of degree
    [1], so dividing by it leaves a remainder of degree below [1], a
    constant, which evaluation at [a] shows is [F(a)]. So [a] is a root
    of [F] exactly when [x - a] divides [F] (the factor theorem), and
    then the quotient has degree one less. Over an integral domain the
    other roots of [F] are roots of the quotient, since [b - a] is not
    zero for [b <> a]; by induction on the list of roots, a list
    without repetition of roots of a non-zero polynomial of degree
    below [n + 1] has length at most [n]. A field with decidable paths
    is an integral domain, so the bound holds there too. The constant
    coefficient of a polynomial is its value at [0].

    Original. The statements are Mathlib's
    [Polynomial.modByMonic_X_sub_C_eq_C_eval],
    [Polynomial.mul_divByMonic_eq_iff_isRoot] (Algebra.Polynomial.Div)
    and [Polynomial.card_le_degree_of_subset_roots]
    (Algebra.Polynomial.Roots), the roots a list without repetition
    rather than a finite set; nothing is copied.

    Contents:
    1. The linear factor
    2. The factor theorem
    3. At most [n] roots

    Layer: Algebra.
    Dependencies: CRingNormal, CRingTactic, RingHom, Module, PolyList,
    Polynomial, PolyRing, PolyDegree, PolyDivision, PolyEval;
    Combinatorics ListNoDup; Hierarchy Operations, Notations, Monoid,
    Group, Ring, Field; HoTT Basics, Types, Truncations, Spaces.Nat,
    Spaces.List, Colimits.Quotient.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core Spaces.List.Core
  Colimits.Quotient.
From Quince.Hierarchy Require Import Operations Notations Monoid Group Ring Field.
From Quince.Algebra Require Import CRingNormal CRingTactic RingHom Module PolyList Polynomial
  PolyRing PolyDegree PolyDivision PolyEval.
From Quince.Combinatorics Require Import ListNoDup.

Local Open Scope list_scope.
Local Open Scope hierarchy_scope.

Section Factor.

  Context `{Funext} {R : Type} `{IsCommutativeRing R}.

  Local Notation P := (poly (R := R)).

  (** * 1. The linear factor *)

  Definition linear_factor (a : R) : P := pclass [- a, 1].

  Definition ismonicdeg_linear_factor (a : R) : IsMonicDeg (linear_factor a) 1
    := (idpath, fun _ => idpath).

  Example pcoeff_linear_factor (a : R) : pcoeff (linear_factor a) 0 = - a := idpath.

  Lemma eval_plus (F G : P) (x : R) : eval (F + G) x = eval F x + eval G x.
  Proof. exact (ringhom_plus (peval idmap x) F G). Qed.

  Lemma eval_mult (F G : P) (x : R) : eval (F * G) x = eval F x * eval G x.
  Proof. exact (ringhom_mult (peval idmap x) F G). Qed.

  Lemma eval_const (c x : R) : eval (const c) x = c.
  Proof. exact (peval_const idmap x c). Qed.

  (** The constant coefficient is the value at [0]. *)
  Lemma pcoeff_zero_eval (F : P) : pcoeff F 0 = eval F 0.
  Proof.
    revert F. srapply Quotient_ind_hprop. intros [| a p]; [reflexivity |].
    change (a = a + 0 * leval idmap 0 p). cring_paths.
  Qed.

  Lemma eval_linear_factor (a x : R) : eval (linear_factor a) x = x - a.
  Proof. change (- a + x * (1 + x * 0) = x - a). cring_paths. Qed.

  (** A polynomial of degree below [1] is a constant. *)
  Lemma deg_lt_one_const (r : P) (h : deg_lt r 1) : r = const (pcoeff r 0).
  Proof. apply poly_path. intros [| n]; [reflexivity | exact (h n)]. Qed.

  (** * 2. The factor theorem *)

  Local Notation pdiv_by a := (pdiv (linear_factor a) 1 (ismonicdeg_linear_factor a)).
  Local Notation pmod_by a := (pmod (linear_factor a) 1 (ismonicdeg_linear_factor a)).

  (** The remainder of [F] by [x - a] is the constant [F(a)]. *)
  Theorem pmod_linear_factor (F : P) (a : R) : pmod_by a F = const (eval F a).
  Proof.
    pose proof (deg_lt_one_const _ (deg_lt_pmod _ _ (ismonicdeg_linear_factor a) F)) as c.
    refine (c @ ap const _).
    refine (_ @ (ap (fun w => eval w a) (pdiv_pmod _ _ (ismonicdeg_linear_factor a) F))^).
    rewrite eval_plus, eval_mult, eval_linear_factor, c, eval_const. simpl pcoeff at 1.
    cring_paths.
  Qed.

  Theorem factor_theorem (F : P) (a : R) (h : eval F a = 0) : F = pdiv_by a F * linear_factor a.
  Proof.
    refine (pdiv_pmod _ _ (ismonicdeg_linear_factor a) F @ _).
    rewrite pmod_linear_factor, h, (ringhom_zero const). exact (monoid_unit_r _).
  Qed.

  (** Conversely a multiple of [x - a] vanishes at [a]. *)
  Lemma eval_mult_linear_factor (Q : P) (a : R) : eval (Q * linear_factor a) a = 0.
  Proof. rewrite eval_mult, eval_linear_factor. cring_paths. Qed.

  (** A multiple of a monic polynomial of degree [d] with degree below
      [d + n] is that of a polynomial of degree below [n]. *)
  Lemma deg_lt_mult_monic (G T : P) (d n : nat) (hG : IsMonicDeg G d) (h : deg_lt (T * G) (d + n))
    : deg_lt T n.
  Proof.
    refine (Trunc_rec _ (deg_bound T)). intros [m hm].
    assert (hm' : deg_lt T (n + m)).
    { exact (transport (deg_lt T) (nat_add_comm m n) (deg_lt_mono T m n hm)). }
    clear hm. induction m as [| m IH].
    - exact (transport (deg_lt T) (nat_add_zero_r n) hm').
    - apply IH. intros [| k].
      + refine (ap (pcoeff T) (nat_add_zero_r _) @ _).
        refine ((pcoeff_mult_monic T G (n + m) d _ hG)^ @ _).
        * exact (transport (deg_lt T) (nat_add_succ_r n m) hm').
        * refine (ap (pcoeff (T * G)) _ @ h m).
          exact (nat_add_comm _ _ @ nat_add_assoc d n m).
      + refine (ap (pcoeff T) _ @ hm' k).
        exact (nat_add_succ_r (n + m) k @ ap (fun w => (w + k)%nat) (nat_add_succ_r n m)^).
  Qed.

End Factor.

(** * 3. At most [n] roots *)

Section Roots.

  Context `{Funext} {R : Type} `{IsIntegralDomain R}.

  Local Notation P := (poly (R := R)).

  (** Every member of [l] is a root of [F]. *)
  Definition roots_in (F : P) (l : list R) : Type := forall x, InList x l -> eval F x = 0.

  Example roots_in_linear_factor (a : R) : roots_in (linear_factor a) [a].
  Proof.
    intros x [p | []]. destruct p. rewrite eval_linear_factor. cring_paths.
  Qed.

  Lemma intdom_cancel_r (x y : R) (p : x * y = 0) (q : y <> 0) : x = 0.
  Proof.
    pose proof (intdom_zero_product x y p) as m. strip_truncations.
    destruct m as [a | b]; [exact a | destruct (q b)].
  Qed.

  Theorem roots_in_length (l : list R) (hl : list_nodup l)
    : forall (n : nat) (F : P), deg_lt F (S n) -> F <> 0 -> roots_in F l -> (length l <= n)%nat.
  Proof.
    induction l as [| a l IH]; intros n F hF nz r; [exact _ |].
    destruct hl as [na hl].
    pose proof (factor_theorem F a (r a (inl idpath))) as f.
    set (Q := pdiv (linear_factor a) 1 (ismonicdeg_linear_factor a) F) in f.
    assert (hQ : deg_lt Q n).
    { apply (deg_lt_mult_monic (linear_factor a) Q 1 n (ismonicdeg_linear_factor a)).
      rewrite <- f. exact hF. }
    assert (nQ : Q <> 0).
    { intro z. apply nz. refine (f @ _). rewrite z. cring_paths. }
    destruct n as [| n].
    - destruct (nQ (deg_lt_zero_path Q hQ)).
    - apply leq_succ. apply (IH hl n Q hQ nQ). intros x i.
      apply (intdom_cancel_r _ (x - a)).
      + rewrite <- eval_linear_factor, <- eval_mult, <- f. exact (r x (inr i)).
      + intro z. apply na. assert (p : a = x).
        { refine (_ @ (ap (fun w => w + a) z)^ @ _); cring_paths. }
        destruct p. exact i.
  Qed.

End Roots.

Section DecField.

  Context `{Funext} {K : Type} `{IsDecField K} `{DecidablePaths K}.

  Local Instance isintegraldomain_K : IsIntegralDomain K := isintegraldomain_isdecfield.

  Corollary roots_in_length_decfield (l : list K) (hl : list_nodup l) (n : nat)
    (F : poly (R := K)) (hF : deg_lt F (S n)) (nz : F <> 0) (r : roots_in F l)
    : (length l <= n)%nat.
  Proof. exact (roots_in_length l hl n F hF nz r). Qed.

End DecField.
