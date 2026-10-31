(** The iterates and the reflexive-transitive closure of a Diophantine
    relation are Diophantine: for [R] with [λν. R (ν 1) (ν 0)] a [Drel]
    and Diophantine [f], [g], [h], the relation [Rʰ⁽ᵛ⁾ (f ν) (g ν)] is
    a [Drel] (Lemma 2.9, [drel_iterate]), and so is [R* (f ν) (g ν)]
    (Theorem 2.10, [drel_rt_closure]). [Rⁱ] is [gpaths_of_length R]
    and [R*] is [gpaths R] ([Combinatorics/GraphPaths]), both truncated.

    A chain [u = d₀ R d₁ R ⋯ R dᵢ = v] is read from the base-[q] digits
    of one number [c] ([chain_digits_iff]): [is_digit c q n d] says that
    [d] is the digit of [c] at [n], and [is_seq R c q i] that each two
    consecutive digits below [i + 1] are related. The digits are unique
    ([is_digit_unique]); for completeness [q] is taken above every
    entry of the chain ([max_below]) and [c] is [base_val q d (i + 1)]
    ([base_val_digit]).

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 2.4, Lemma 2.9 and Theorem 2.10, p. 35:10,
    whose proof sketch gives [is_digit], [is_seq] and the equivalence;
    the proofs are written here.

    Contents:
    1. Digits in base [q]
    2. Chains
    3. Chains as digits
    4. Lemma 2.9 and Theorem 2.10

    Layer: Logic.
    Dependencies: Combinatorics GraphPaths, BaseDigits, BaseSquare, ChoiceBelow,
    NatNormalize;
    Logic DioLogic, DioFun, DioPow, DioMany, DioBoundedAll; HoTT
    Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import GraphPaths BaseDigits BaseSquare ChoiceBelow NatNormalize.
From Quince.Logic Require Import DioLogic DioFun DioPow DioMany DioBoundedAll.

Local Open Scope nat_scope.

(** * 1. Digits in base [q] *)

(** [d] is the digit of [c] at [n] in base [q]:
    [c = b + qⁿ·(d + q·a)] with [b < qⁿ] and [d < q]. *)
Definition is_digit (c q n d : nat) : Type
  := prod (d < q)
       (hexists (fun a => hexists (fun b =>
          prod (c = b + nat_pow q n * (d + q * a)) (b < nat_pow q n)))).

(** [2] is the digit of [123] at [1] in base [10]. *)
Example is_digit_example : is_digit 123 10 1 2
  := (_, tr (1; tr (3; (idpath, _)))).

Lemma is_digit_unique {c q n d d' : nat} (h : is_digit c q n d) (h' : is_digit c q n d')
  : d = d'.
Proof.
  destruct h as [hd s], h' as [hd' s']. strip_truncations.
  destruct s as [a s], s' as [a' s']. strip_truncations.
  destruct s as [b [e hb]], s' as [b' [e' hb']].
  exact (fst (base_digit_unique hd hd' (snd (base_digit_unique hb hb' (e^ @ e'))))).
Qed.

(** The digits of [base_val r d N] below [N] are those of [d]. *)
Lemma base_val_digit (r N n : nat) (d : nat -> nat) (hd : forall i, d i < r) (hn : n < N)
  : is_digit (base_val r d N) r n (d n).
Proof.
  destruct (equiv_leq_add _ _ hn) as [k e].
  assert (eN : N = n + S k) by (refine (e^ @ _); nat_norm).
  destruct eN^.
  refine (hd n, tr (base_val r (fun j => d (n + S j)) k; tr (base_val r d n; (_, _)))).
  - refine (base_val_split r n (S k) d @ _).
    change (base_val r d n + nat_pow r n * (d (n + 0) + r * base_val r (fun j => d (n + S j)) k)
            = base_val r d n + nat_pow r n * (d n + r * base_val r (fun j => d (n + S j)) k)).
    rewrite nat_add_zero_r. reflexivity.
  - exact (base_val_lt r n d hd).
Qed.

(** * 2. Chains *)

(** [u = d₀ R d₁ R ⋯ R dᵢ = v], with the entries as a sequence. *)
Definition nat_chain (R : nat -> nat -> Type) (i u v : nat) : Type
  := {d : nat -> nat & prod (d 0 = u) (prod (d i = v) (forall n, n < i -> R (d n) (d (S n))))}.

Example nat_chain_example : nat_chain (fun x y => S x = y) 3 2 5
  := (fun n => n + 2; (idpath, (idpath, fun n _ => idpath))).

(** A path of [i] steps is a chain of length [i]. *)
Lemma gpaths_of_length_chain (R : nat -> nat -> Type) (i u v : nat)
  : gpaths_of_length R u v i <-> nat_chain R i u v.
Proof.
  split.
  - revert u; induction i as [| i IH]; intros u p.
    + exact (fun _ => u; (idpath, (p, fun n l => Empty_rec (not_lt_zero_r n l)))).
    + destruct p as [w [r p]]. destruct (IH w p) as [d [d0 [di ds]]].
      refine (fun n => match n with 0 => u | S n => d n end; (idpath, (di, _))).
      intros [| n] l.
      * exact (transport (R u) d0^ r).
      * exact (ds n (leq_pred' l)).
  - revert u; induction i as [| i IH]; intros u [d [d0 [di ds]]].
    + exact (d0^ @ di).
    + refine (d 1; (transport (fun x => R x (d 1)) d0 (ds 0 _), _)).
      exact (IH (d 1) ((fun n => d (S n)); (idpath, (di, fun n l => ds (S n) (leq_succ l))))).
Qed.

(** * 3. Chains as digits *)

(** The digits of [c] in base [q] at [0] to [i] form an [R]-chain. *)
Definition is_seq (R : nat -> nat -> Type) (c q i : nat) : Type
  := forall n, n < i -> hexists (fun u => hexists (fun v =>
       prod (is_digit c q n u) (prod (is_digit c q (S n) v) (R u v)))).

(** [123] in base [10] reads [3, 2, 1]: each digit is the next one plus one. *)
Example is_seq_example : is_seq (fun x y => x = S y) 123 10 2.
Proof.
  intros [| [| n]] l.
  - exact (tr (3; tr (2; ((_, tr (12; tr (0; (idpath, _)))), ((_, tr (1; tr (3; (idpath, _)))),
                                                               idpath))))).
  - exact (tr (2; tr (1; ((_, tr (1; tr (3; (idpath, _)))), ((_, tr (0; tr (23; (idpath, _)))),
                                                              idpath))))).
  - destruct (not_lt_zero_r n (leq_pred' (leq_pred' l))).
Defined. (* data: the example computes *)

(** Lemma 2.9's equivalence: [Rⁱ u v ↔ ∃ q c, is_seq R c q i ∧ is_digit c q 0 u
    ∧ is_digit c q i v]. *)
Theorem chain_digits_iff (R : nat -> nat -> Type) (i u v : nat)
  : merely (nat_chain R i u v)
    <-> hexists (fun q => hexists (fun c =>
          prod (is_seq R c q i) (prod (is_digit c q 0 u) (is_digit c q i v)))).
Proof.
  split.
  - intro m. strip_truncations. destruct m as [d [d0 [di ds]]].
    pose (q := S (max_below d (S i))).
    pose (e := fun n => nat_clip q (d n)).
    assert (he : forall n, e n < q) by exact (fun n => nat_clip_lt q (d n) _).
    assert (hed : forall n, n < S i -> e n = d n)
      by exact (fun n l => nat_clip_eq q (d n) (leq_succ (le_max_below d (S i) n l))).
    assert (dig : forall n, n < S i -> is_digit (base_val q e (S i)) q n (d n))
      by exact (fun n l => transport (is_digit _ q n) (hed n l) (base_val_digit q (S i) n e he l)).
    refine (tr (q; tr (base_val q e (S i); (_, (_, _))))).
    + intros n l. refine (tr (d n; tr (d (S n); (_, (_, ds n l))))).
      * exact (dig n (leq_succ_r l)).
      * exact (dig (S n) (leq_succ l)).
    + exact (transport (is_digit _ q 0) d0 (dig 0 (leq_succ (leq_zero_l i)))).
    + exact (transport (is_digit _ q i) di (dig i (leq_refl _))).
  - intro m. strip_truncations. destruct m as [q m]. strip_truncations.
    destruct m as [c [hs [h0 hi]]].
    pose (P := fun n (φ : nat -> nat) =>
                 prod (is_digit c q n (φ 0)) (prod (is_digit c q (S n) (φ 1)) (R (φ 0) (φ 1)))).
    assert (hΦ : hexists (fun Φ : nat -> nat -> nat => forall n, n < i -> P n (Φ n))).
    { apply (fst (hexists_below_iff i P)). intros n l. pose proof (hs n l) as s.
      strip_truncations. destruct s as [x s]. strip_truncations. destruct s as [y s].
      exact (tr (fun k => match k with 0 => x | _ => y end; s)). }
    strip_truncations. destruct hΦ as [Φ hΦ]. apply tr.
    pose (D := below_or i v (fun n => Φ n 0)).
    assert (hD : forall n, n <= i -> is_digit c q n (D n)).
    { intros n l. destruct (leq_dichotomy (S n) i) as [l' | g].
      - exact (transport (is_digit c q n) (below_or_lt i v _ n l')^ (fst (hΦ n l'))).
      - destruct (leq_antisym l (leq_pred' g)).
        exact (transport (is_digit c q n) (below_or_eq n v _)^ hi). }
    refine (D; (is_digit_unique (hD 0 (leq_zero_l i)) h0, (below_or_eq i v _, _))).
    intros n l.
    refine (transport (fun x => R x (D (S n))) (below_or_lt i v _ n l)^ _).
    refine (transport (R (Φ n 0)) (is_digit_unique (fst (snd (hΦ n l))) (hD (S n) l)) _).
    exact (snd (snd (hΦ n l))).
Qed.

(** * 4. Lemma 2.9 and Theorem 2.10 *)

Lemma drel_is_digit {c q n d : (nat -> nat) -> nat} (hc : Dfun c) (hq : Dfun q) (hn : Dfun n)
  (hd : Dfun d)
  : Drel (fun ν => is_digit (c ν) (q ν) (n ν) (d ν)).
Proof.
  pose (s2 := fun i : nat => i.+2).
  refine (drel_and (drel_lt hd hq) _).
  refine (drel_ex (fun a ν => hexists (fun b => _)) (drel_ex (fun b ν => _) _)).
  exact (drel_and
           (drel_feq (dfun_ren s2 hc)
              (dfun_add (dfun_var 0)
                 (dfun_mul (dfun_pow (dfun_ren s2 hq) (dfun_ren s2 hn))
                    (dfun_add (dfun_ren s2 hd) (dfun_mul (dfun_ren s2 hq) (dfun_var 1))))))
           (drel_lt (dfun_var 0) (dfun_pow (dfun_ren s2 hq) (dfun_ren s2 hn)))).
Qed.

Lemma drel_is_seq {R : nat -> nat -> Type} (hR : Drel (fun ν => R (ν 1) (ν 0)))
  {c q i : (nat -> nat) -> nat} (hc : Dfun c) (hq : Dfun q) (hi : Dfun i)
  : Drel (fun ν => is_seq R (c ν) (q ν) (i ν)).
Proof.
  pose (s3 := fun j : nat => j.+3).
  refine (drel_bounded_all hi
            (T := fun n ν => hexists (fun u => hexists (fun v =>
                    prod (is_digit (c ν) (q ν) n u) (prod (is_digit (c ν) (q ν) (S n) v) (R u v)))))
            _).
  refine (drel_ex (fun u ν => hexists (fun v => _)) (drel_ex (fun v ν => _) _)).
  exact (drel_and (drel_is_digit (dfun_ren s3 hc) (dfun_ren s3 hq) (dfun_var 2) (dfun_var 1))
           (drel_and (drel_is_digit (dfun_ren s3 hc) (dfun_ren s3 hq)
                        (dfun_add (dfun_cst 1) (dfun_var 2)) (dfun_var 0))
              hR)).
Qed.

(** Lemma 2.9. *)
Theorem drel_iterate {R : nat -> nat -> Type} (hR : Drel (fun ν => R (ν 1) (ν 0)))
  {f g h : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g) (hh : Dfun h)
  : Drel (fun ν => merely (gpaths_of_length R (f ν) (g ν) (h ν))).
Proof.
  pose (s2 := fun j : nat => j.+2).
  refine (drel_equiv (fun ν => iff_compose
                                 (Trunc_functor (-1) (fst (gpaths_of_length_chain R _ _ _)),
                                  Trunc_functor (-1) (snd (gpaths_of_length_chain R _ _ _)))
                                 (chain_digits_iff R (h ν) (f ν) (g ν))) _).
  refine (drel_ex (fun q ν => hexists (fun c => _)) (drel_ex (fun c ν => _) _)).
  exact (drel_and (drel_is_seq hR (dfun_var 0) (dfun_var 1) (dfun_ren s2 hh))
           (drel_and (drel_is_digit (dfun_var 0) (dfun_var 1) (dfun_cst 0) (dfun_ren s2 hf))
              (drel_is_digit (dfun_var 0) (dfun_var 1) (dfun_ren s2 hh) (dfun_ren s2 hg)))).
Qed.

(** Theorem 2.10. *)
Theorem drel_rt_closure {R : nat -> nat -> Type} (hR : Drel (fun ν => R (ν 1) (ν 0)))
  {f g : (nat -> nat) -> nat} (hf : Dfun f) (hg : Dfun g)
  : Drel (fun ν => merely (gpaths R (f ν) (g ν))).
Proof.
  refine (drel_equiv (R := fun ν => hexists (fun i => merely (gpaths_of_length R (f ν) (g ν) i)))
            _ (drel_ex (fun i ν => merely (gpaths_of_length R (f ν) (g ν) i))
                 (drel_iterate hR (dfun_ren S hf) (dfun_ren S hg) (dfun_var 0)))).
  intro ν. split.
  - intro m. strip_truncations. destruct m as [i p]. exact (tr (i; tr p)).
  - intro m. strip_truncations. destruct m as [i p]. strip_truncations. exact (tr (i; p)).
Qed.
