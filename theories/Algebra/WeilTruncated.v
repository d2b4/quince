(** The truncated polynomial rings as Weil algebras. On [Fin m] the
    constants [weil_trunc_consts], with [γ i j l = 1] when
    [i = j + l + 1] and [0] otherwise, read [e_i] as [X^(i+1)]: the
    product [X^(j+1) · X^(l+1)] is [X^(j+l+2)], zero once the exponent
    passes [m]. They are a Weil structure ([isweilstructure_trunc]), and
    the presented ring [k[X]/(X^(m+2))] of [rpres_trunc k (S m)] is
    isomorphic, as a ring over [k], to the Weil algebra of the constants
    on [Fin (S m)], with [X] at the first basis vector
    ([rpres_trunc_equiv]).

    Original. Kock, Synthetic Differential Geometry, 2nd ed. (2006),
    I.16, p. 64: Axiom 1^W_k gives Axiom 1′ when [W = k[X]/(X^(k+1))],
    a Weil algebra. The constants and the route are those of
    docs/hints/09-algebra.md, "Weil algebras", W7 and route step 4: the
    isomorphism is built from the two universal properties, without
    division with remainder. The Kronecker delta on [nat] ([nat_delta])
    carries every computation with the constants.

    Contents:
    1. The Kronecker delta on [nat] and its sums
    2. The truncated constants are a Weil structure
    3. The presented truncated ring is their Weil algebra

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.Sum Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid Ring AlgebraStructures Fin FinNat
  Power CRingTactic.
From Quince.Combinatorics Require Import ListSum FiniteSum FiniteSumRing.
From Quince.Algebra Require Import RingHom FreeModule RingPresentation RingPresentationFree
  WeilStructure WeilAlgebra WeilAlgebraRec WeilPresentation.

Local Open Scope hierarchy_scope.

(** * 1. The Kronecker delta on [nat] and its sums *)

Definition nat_delta {A : Type} `{Zero A, One A} (a b : nat) : A
  := match dec_paths a b with inl _ => 1 | inr _ => 0 end.

Example nat_delta_example {A : Type} `{Zero A, One A}
  : (nat_delta 2 2 = (1 : A)) * (nat_delta 2 3 = (0 : A)) := (idpath, idpath).

Section Delta.
  Context {A : Type} `{IsRing A}.

  Lemma nat_delta_refl (a : nat) : nat_delta a a = (1 : A).
  Proof. unfold nat_delta. destruct (dec_paths a a) as [_ | q]; [reflexivity | destruct (q idpath)]. Qed.

  Lemma nat_delta_neq (a b : nat) (q : a <> b) : nat_delta a b = (0 : A).
  Proof. unfold nat_delta. destruct (dec_paths a b) as [p | _]; [destruct (q p) | reflexivity]. Qed.

  (** A delta at an index past the bound of [Fin r] is zero. *)
  Lemma nat_delta_fin_big {r : nat} (i : Fin r) (n : nat) (h : (r <= n)%nat)
    : nat_delta (fin_to_nat i) n = (0 : A).
  Proof.
    apply nat_delta_neq. intro p. pose proof (is_bounded_fin_to_nat i) as b. rewrite p in b.
    exact (lt_irrefl _ (lt_lt_leq_trans b h)).
  Qed.

  Lemma sum_fin_delta_ge (F : nat -> A) (s r : nat) (h : (r <= s)%nat)
    : sum_fin r (fun i => nat_delta (fin_to_nat i) s * F (fin_to_nat i)) = 0.
  Proof.
    refine (_ @ sum_fin_zero r). apply sum_fin_ext. intro i.
    exact (ap (fun y => y * _) (nat_delta_fin_big i s h) @ ring_mult_0_l _).
  Qed.

  Lemma sum_fin_delta_lt (F : nat -> A) (s r : nat) (h : (s < r)%nat)
    : sum_fin r (fun i => nat_delta (fin_to_nat i) s * F (fin_to_nat i)) = F s.
  Proof.
    induction r as [| r IH].
    - destruct (not_lt_zero_r _ h).
    - change (sum_fin r (fun i => nat_delta (fin_to_nat i) s * F (fin_to_nat i))
              + nat_delta r s * F r = F s).
      destruct (leq_succ_dichotomy h) as [p | h'].
      + destruct (path_nat_succ _ _ p).
        rewrite (sum_fin_delta_ge F s s (leq_refl s)), nat_delta_refl.
        exact (monoid_unit_l _ @ monoid_unit_l _).
      + rewrite (IH h'),
          (nat_delta_neq r s (fun q => lt_irrefl _ (transport (fun t => (s < t)%nat) q h'))).
        exact (ap (plus _) (ring_mult_0_l _) @ monoid_unit_r _).
  Qed.

  (** A sum against a delta picks out the value at its index, for a
      family that vanishes from the bound on. *)
  Lemma sum_fin_delta (F : nat -> A) (s r : nat) (hF : forall n, (r <= n)%nat -> F n = 0)
    : sum_fin r (fun i => nat_delta (fin_to_nat i) s * F (fin_to_nat i)) = F s.
  Proof.
    destruct (dec (s < r)%nat) as [h | h].
    - exact (sum_fin_delta_lt F s r h).
    - pose proof (fst geq_iff_not_lt h) as h'.
      exact (sum_fin_delta_ge F s r h' @ (hF s h')^).
  Qed.

  (** The basis vectors are deltas at their index. *)
  Lemma fbasis_nat_delta (r : nat) (j i : Fin r)
    : fbasis (R := A) r j i = nat_delta (fin_to_nat i) (fin_to_nat j).
  Proof.
    induction r as [| r IH].
    - destruct i.
    - destruct i as [i | []], j as [j | []].
      + exact (kronecker_inl_inl i j @ IH j i).
      + exact (kronecker_neq r.+1 (inl i) (inr tt) (inl_ne_inr i tt) @ (nat_delta_fin_big i r (leq_refl r))^).
      + refine (kronecker_neq r.+1 (inr tt) (inl j) (inr_ne_inl tt j) @ _).
        symmetry. apply nat_delta_neq. intro p.
        pose proof (is_bounded_fin_to_nat j) as b. change (r = fin_to_nat j) in p.
        rewrite <- p in b. exact (lt_irrefl _ b).
      + exact (kronecker_refl _ _ @ (nat_delta_refl _)^).
  Qed.
End Delta.

Lemma ringhom_nat_delta {A B : Type} `{IsRing A} `{IsRing B} (f : A -> B) `{!IsRingHom f}
  (a b : nat) : f (nat_delta a b) = nat_delta a b.
Proof.
  unfold nat_delta. destruct (dec_paths a b); [exact (ringhom_one f) | exact (ringhom_zero f)].
Qed.

(** * 2. The truncated constants are a Weil structure *)

(** [e_j e_l = e_(j+l+1)], read as [X^(j+1) X^(l+1) = X^(j+l+2)]. *)
Definition weil_trunc_consts (A : Type) `{Zero A, One A} (m : nat)
  : Fin m -> Fin m -> Fin m -> A
  := fun i j l => nat_delta (fin_to_nat i) (S (fin_to_nat j + fin_to_nat l)).

(** On [Fin 3]: [e_0 e_1 = e_2], and [e_0 e_0] is not [e_0]. *)
Example weil_trunc_consts_example {A : Type} `{Zero A, One A}
  : (weil_trunc_consts A 3 fin_last fin_zero (fsucc fin_zero) = 1)
    * (weil_trunc_consts A 3 fin_zero fin_zero fin_zero = 0)
  := (idpath, idpath).

Section Trunc.
  Context {A : Type} `{IsCommutativeRing A} (m : nat).

  Local Notation gam := (weil_trunc_consts A m).

  (** The vector with a single [1] at index [s], zero when [s ≥ m]. *)
  Definition weil_trunc_vec (s : nat) : Fin m -> A := fun i => nat_delta (fin_to_nat i) s.

  Lemma sum_fin_delta_shift (s p : nat) (i : Fin m)
    : sum_fin m (fun n => nat_delta (fin_to_nat n) s * nat_delta (fin_to_nat i) (S (fin_to_nat n + p)))
      = nat_delta (A := A) (fin_to_nat i) (S (s + p)).
  Proof.
    refine (sum_fin_delta (fun n => nat_delta (fin_to_nat i) (S (n + p))) s m _).
    intros n hn. apply (nat_delta_fin_big i).
    exact (leq_succ_r (leq_trans hn (leq_add_r n p))).
  Qed.

  (** The product of the vectors at [s] and [t] is the vector at [s + t + 1]. *)
  Lemma weil_nu_trunc_vec (s t : nat) (i : Fin m)
    : weil_nu gam (weil_trunc_vec s) (weil_trunc_vec t) i = weil_trunc_vec (S (s + t)) i.
  Proof.
    unfold weil_nu, weil_trunc_vec, weil_trunc_consts.
    refine (_ @ sum_fin_delta_shift s t i).
    apply sum_fin_ext; intro j.
    refine (_ @ ap (fun y => nat_delta (fin_to_nat j) s * y)
              (sum_fin_delta (fun n => nat_delta (fin_to_nat i) (S (fin_to_nat j + n))) t m _)).
    2:{ intros n hn. apply (nat_delta_fin_big i).
        exact (leq_succ_r (leq_trans hn (leq_add_l n _))). }
    refine (_ @ (sum_fin_mult_l _ _ _)^).
    apply sum_fin_ext; intro l. cring_paths.
  Qed.

  (** A product of [n + 1] basis vectors is the vector at an index at
      least [n]. *)
  Lemma weil_nu_prod_trunc (w : nat -> Fin m) (n : nat)
    : {s : nat & ((n <= s)%nat
                  * (forall i, weil_nu_prod gam (fun k => fbasis m (w k)) n i = weil_trunc_vec s i))%type}.
  Proof.
    induction n as [| n [s [hs e]]].
    - exists (fin_to_nat (w 0%nat)). split; [exact (leq_zero_l _) |].
      intro i. exact (fbasis_nat_delta m (w 0%nat) i).
    - exists (S (s + fin_to_nat (w (S n)))). split.
      + exact (leq_succ (leq_trans hs (leq_add_r _ _))).
      + intro i. refine (weil_nu_ext gam _ _ _ _ e (fun l => fbasis_nat_delta m (w (S n)) l) i @ _).
        exact (weil_nu_trunc_vec s _ i).
  Qed.

  (** Hint W7: the truncated constants are a Weil structure. *)
  Global Instance isweilstructure_trunc : IsWeilStructure gam.
  Proof.
    constructor.
    - intros i j l. unfold weil_trunc_consts.
      exact (ap (fun t => nat_delta _ (S t)) (nat_add_comm _ _)).
    - intros i j l p. unfold weil_trunc_consts.
      refine (sum_fin_delta_shift (S (fin_to_nat j + fin_to_nat l)) (fin_to_nat p) i @ _).
      refine (_ @ sum_fin_ext m
                (fun n => nat_delta (fin_to_nat n) (S (fin_to_nat l + fin_to_nat p))
                          * nat_delta (fin_to_nat i) (S (fin_to_nat n + fin_to_nat j))) _
                (fun n => ap (fun t => _ * nat_delta (fin_to_nat i) (S t)) (nat_add_comm _ _))).
      refine (_ @ (sum_fin_delta_shift (S (fin_to_nat l + fin_to_nat p)) (fin_to_nat j) i)^).
      apply (ap (fun t => nat_delta _ (S (S t)))).
      exact ((nat_add_assoc _ _ _)^ @ nat_add_comm _ _).
    - intros w i. destruct (weil_nu_prod_trunc w m) as [s [hs e]].
      exact (e i @ nat_delta_fin_big i s hs).
  Qed.
End Trunc.

(** * 3. The presented truncated ring is their Weil algebra *)

Example weil_trunc_vec_example {A : Type} `{IsCommutativeRing A}
  : (weil_trunc_vec (A := A) 3 1 (fsucc fin_zero) = 1) * (weil_trunc_vec (A := A) 3 1 fin_zero = 0)
  := (idpath, idpath).

(** A power that vanishes stays zero at every larger exponent. *)
Lemma npow_zero_from {A : Type} `{IsRing A} (x : A) (N : nat) (h : npow x N = 0)
  (n : nat) (hn : (N <= n)%nat) : npow x n = 0.
Proof.
  induction n as [| n IH].
  - destruct (path_zero_leq_zero_r _ hn). exact h.
  - destruct (leq_succ_dichotomy hn) as [p | hn'].
    + destruct p^. exact h.
    + exact (ap (mult x) (IH hn') @ ring_mult_0_r _).
Qed.

Section Equiv.
  Context `{Funext} (k : CommutativeRing) (m : nat).

  Local Notation gam := (weil_trunc_consts k (S m)).
  Local Notation W := (weil_carrier gam).
  Local Notation xi := (rpres_trunc k (S m)).
  Local Notation P := (rpres_cring xi).
  Local Notation X := (rpres_gen xi (inr tt)).

  (** The powers of the first generator run along the basis. *)
  Lemma weil_trunc_gen_npow (n : nat)
    : npow (weil_gen gam fin_zero) (S n) = Build_weil_carrier gam 0 (weil_trunc_vec (S m) n).
  Proof.
    induction n as [| n IH].
    - refine (npow_one_r _ @ _). apply (path_weil gam); [reflexivity |]. intro i.
      exact (fbasis_nat_delta _ _ _ @ ap (nat_delta _) path_nat_fin_zero).
    - refine (ap (mult (weil_gen gam fin_zero)) IH @ _). apply (path_weil gam).
      + exact (ring_mult_0_l _).
      + intro i.
        change (0 * weil_trunc_vec (S m) n i + 0 * fbasis (S m) fin_zero i
                + weil_nu gam (fbasis (S m) fin_zero) (weil_trunc_vec (S m) n) i
                = weil_trunc_vec (S m) (S n) i).
        refine (_ @ weil_nu_ext gam (fbasis (S m) fin_zero) (weil_trunc_vec (S m) 0) _ _ _
                      (fun _ => idpath) i
                  @ weil_nu_trunc_vec (S m) 0 n i).
        2:{ intro j. exact (fbasis_nat_delta _ _ _ @ ap (nat_delta _) path_nat_fin_zero). }
        cring_paths.
  Qed.

  (** So the first generator's [(m + 2)]nd power is zero. *)
  Lemma weil_trunc_gen_nil : npow (weil_gen gam fin_zero) (S (S m)) = 0.
  Proof.
    refine (weil_trunc_gen_npow (S m) @ _). apply (path_weil gam); [reflexivity |].
    intro i. exact (nat_delta_fin_big i (S m) (leq_refl _)).
  Qed.

  (** It is a solution of [X^(m+2)] in the Weil algebra. *)
  Definition weil_trunc_sol : rpres_sol xi (weil_iota gam)
    := ((fun _ => weil_gen gam fin_zero);
        snd (rpres_trunc_sol_iff k (S m) (weil_iota gam) _) weil_trunc_gen_nil).

  Example weil_trunc_sol_point : weil_trunc_sol.1 = fun _ => weil_gen gam fin_zero := idpath.

  Lemma rpres_trunc_npow_big (n : nat) (hn : (S (S m) <= n)%nat) : npow X n = 0.
  Proof. exact (npow_zero_from X _ (rpres_trunc_gen_npow k (S m)) n hn). Qed.

  (** The powers [X^(i+1)] are a point of the constants in [P]. *)
  Definition rpres_trunc_spec : weil_spec gam (rpres_const xi).
  Proof.
    refine ((fun i => npow X (S (fin_to_nat i))); _).
    intros j l. cbv beta.
    refine ((npow_add X _ _)^ @ _).
    refine (_ @ (sum_fin_ext _ (fun i => nat_delta (fin_to_nat i) (S (fin_to_nat j + fin_to_nat l))
                                         * npow X (S (fin_to_nat i))) _
                   (fun i => ap (fun y => y * _) (ringhom_nat_delta (rpres_const xi) _ _)^))).
    refine (_ @ (sum_fin_delta (fun n => npow X (S n)) _ (S m)
                   (fun n hn => rpres_trunc_npow_big (S n) (leq_succ hn)))^).
    exact (ap (fun t => npow X (S t)) (nat_add_succ_r _ _)).
  Defined. (* data: the point, read by rpres_trunc_from *)

  Example rpres_trunc_spec_point : rpres_trunc_spec.1 = fun i => npow X (S (fin_to_nat i))
    := idpath.

  Definition rpres_trunc_to : P -> W := rpres_rec xi (weil_iota gam) weil_trunc_sol.

  Definition rpres_trunc_from : W -> P := weil_rec gam (rpres_const xi) rpres_trunc_spec.

  Example rpres_trunc_from_at (u : W)
    : rpres_trunc_from u = rpres_const xi (weil_re u)
        + sum_fin (S m) (fun i => rpres_const xi (weil_nil u i) * npow X (S (fin_to_nat i)))
    := idpath.

  Lemma rpres_trunc_from_to (x : P) : rpres_trunc_from (rpres_trunc_to x) = x.
  Proof.
    refine (rpres_hom_ext xi (rpres_trunc_from o rpres_trunc_to) idmap
              (IsRingHom0 := isringhom_compose _ _) _ _ x).
    - intro a. exact (ap rpres_trunc_from (rpres_rec_const _ _ _ a) @ weil_rec_iota gam _ _ a).
    - intros [[] | []]. refine (ap rpres_trunc_from (rpres_rec_gen _ _ weil_trunc_sol (inr tt)) @ _).
      refine (weil_rec_gen gam (rpres_const xi) rpres_trunc_spec fin_zero @ _).
      change (npow X (S (fin_to_nat (@fin_zero m))) = X).
      exact (ap (fun t => npow X (S t)) path_nat_fin_zero @ npow_one_r X).
  Qed.

  Lemma rpres_trunc_to_from (u : W) : rpres_trunc_to (rpres_trunc_from u) = u.
  Proof.
    assert (hfrom : IsRingHom rpres_trunc_from)
      by exact (isringhom_weil_rec gam _ rpres_trunc_spec).
    assert (hto : IsRingHom rpres_trunc_to) by exact (isringhom_rpres_rec _ _ _).
    pose proof (hc := isringhom_compose rpres_trunc_from rpres_trunc_to).
    refine (weil_rec_unique gam (weil_iota gam) (weil_gen_spec gam)
              (rpres_trunc_to o rpres_trunc_from) _ _ u @ _).
    - intro a. exact (ap rpres_trunc_to (weil_rec_iota gam _ _ a) @ rpres_rec_const _ _ _ a).
    - intro i.
      refine (ap rpres_trunc_to (weil_rec_gen gam (rpres_const xi) rpres_trunc_spec i) @ _).
      refine (ringhom_npow rpres_trunc_to X _ @ _).
      refine (ap (fun y => npow y _) (rpres_rec_gen xi (weil_iota gam) weil_trunc_sol (inr tt))
              @ _).
      refine (weil_trunc_gen_npow (fin_to_nat i) @ _).
      apply (path_weil gam); [reflexivity |].
      intro j. exact (fbasis_nat_delta _ i j)^.
    - symmetry.
      exact (weil_rec_unique gam (weil_iota gam) (weil_gen_spec gam) idmap
               (IsRingHom1 := isringhom_id) (fun _ => idpath) (fun _ => idpath) u).
  Qed.

  (** Hint W7: [k[X]/(X^(m+2))] is the Weil algebra of the truncated
      constants on [Fin (S m)], with [X] at the first basis vector. *)
  Theorem rpres_trunc_equiv
    : {e : P <~> W & (IsRingHom e * (forall a, e (rpres_const xi a) = weil_iota gam a)
                      * (e X = weil_gen gam fin_zero))%type}.
  Proof.
    exists (equiv_adjointify rpres_trunc_to rpres_trunc_from rpres_trunc_to_from
              rpres_trunc_from_to).
    split; [split |].
    - exact _.
    - intro a. exact (rpres_rec_const xi (weil_iota gam) weil_trunc_sol a).
    - exact (rpres_rec_gen xi (weil_iota gam) weil_trunc_sol (inr tt)).
  Qed.
End Equiv.
