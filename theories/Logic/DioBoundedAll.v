(** Bounded universal quantification is Diophantine (Theorem 2.8): for
    a Diophantine function [f] and a Diophantine relation [T u ν],
    [∀ u < f ν, T u ν] is Diophantine ([drel_bounded_all]).

    [T] is a list [l] of elementary constraints with [K] existential
    variables ([drel_elem]). By finite choice, [∀ i < n, T i w] holds
    exactly when one cipher per variable passes the tests of
    [Logic/DioCipherElem] ([bounded_all_iff]): the system [ba_sys]
    reads [y], [u], [u′], [q], [n] at [0] to [4] and the cipher of
    variable [x] at [5 + x]. For completeness [q] is chosen above [n + 1],
    every entry, constant and parameter ([max_below], [dcs_max]), and
    entries are kept below [2^q] by [nat_clip].

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, Theorem 2.8, p. 35:10, and section 5.2, p. 35:16,
    which state the theorem and name the cipher encoding and give no
    further detail; the system, the choice of [q] and the proof are
    written here.

    Contents:
    1. The tests read only the variables of their constraints
    2. Bounds
    3. The system
    4. Bounded quantification as a cipher system
    5. The system is Diophantine; Theorem 2.8

    Layer: Logic.
    Dependencies: Combinatorics NatPow, SparseCipher, CipherMask,
    CipherCode, CipherNat, ChoiceBelow; Logic DioLogic, DioFun, DioElem,
    DioElemNormal, DioCipher, DioCipherCode, DioCipherNat, DioMany,
    DioCipherElem; Hierarchy List; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Combinatorics Require Import NatPow SparseCipher CipherMask CipherCode CipherNat
  BinaryMeet ChoiceBelow.
From Quince.Logic Require Import DioLogic DioFun DioElem DioElemNormal DioCipher DioCipherCode
  DioCipherNat DioMany DioCipherElem.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The tests read only the variables of their constraints *)

Lemma dc_ctest_ext (c : dcstr) (C C' : nat -> nat) (y u u' q : nat) (ν ν' : nat -> nat)
  (hC : forall x, x < dc_bound c -> C x = C' x) (hν : forall j, ν j = ν' j)
  : dc_ctest c C y u u' q ν -> dc_ctest c C' y u u' q ν'.
Proof.
  assert (l1 : forall x v w : nat, x < S (nat_max x (nat_max v w)))
    by (intros; exact (leq_succ (leq_nat_max_l _ _))).
  assert (l2 : forall x v w : nat, v < S (nat_max x (nat_max v w)))
    by (intros; exact (leq_succ (leq_trans (leq_nat_max_l v w) (leq_nat_max_r _ _)))).
  assert (l3 : forall x v w : nat, w < S (nat_max x (nat_max v w)))
    by (intros; exact (leq_succ (leq_trans (leq_nat_max_r v w) (leq_nat_max_r _ _)))).
  destruct c as [x m|x v|x [|j]|x v w|x v w]; cbn [dc_ctest dc_bound] in *.
  - rewrite <- (hC x (leq_refl _)). exact idmap.
  - rewrite <- (hC x (leq_succ (leq_nat_max_l _ _))), <- (hC v (leq_succ (leq_nat_max_r _ _))).
    exact idmap.
  - rewrite <- (hC x (leq_refl _)). exact idmap.
  - rewrite <- (hC x (leq_refl _)), <- (hν j). exact idmap.
  - rewrite <- (hC x (l1 x v w)), <- (hC v (l2 x v w)), <- (hC w (l3 x v w)). exact idmap.
  - rewrite <- (hC x (l1 x v w)), <- (hC v (l2 x v w)), <- (hC w (l3 x v w)). exact idmap.
Qed.

Lemma dcs_ctest_ext (l : list dcstr) (C C' : nat -> nat) (y u u' q : nat) (ν ν' : nat -> nat)
  (hC : forall x, x < dcs_bound l -> C x = C' x) (hν : forall j, ν j = ν' j)
  : dcs_ctest l C y u u' q ν -> dcs_ctest l C' y u u' q ν'.
Proof.
  induction l as [|c l IH]; cbn [dcs_ctest dcs_bound] in *.
  - exact idmap.
  - intros [hc hl]. split.
    + exact (dc_ctest_ext c C C' y u u' q ν ν'
               (fun x hx => hC x (lt_lt_leq_trans hx (leq_nat_max_l _ _))) hν hc).
    + exact (IH (fun x hx => hC x (lt_lt_leq_trans hx (leq_nat_max_r _ _))) hl).
Qed.

(** * 2. Bounds *)

(** The largest constant or parameter a constraint names. *)
Definition dc_max (c : dcstr) (ν : nat -> nat) : nat
  := match c with
     | dc_cst _ m => m
     | dc_par _ (S j) => ν j
     | _ => 0
     end.

Example dc_max_par : dc_max (dc_par 0 2) (fun j => j + 7) = 8 := idpath.

Fixpoint dcs_max (l : list dcstr) (ν : nat -> nat) : nat
  := match l with nil => 0 | c :: l => nat_max (dc_max c ν) (dcs_max l ν) end.

Example dcs_max_example : dcs_max [dc_cst 0 3, dc_par 1 1] (fun _ => 2) = 3 := idpath.

Lemma dcs_small_max (l : list dcstr) (q : nat) (ν : nat -> nat) (h : dcs_max l ν < nat_pow 2 q)
  : dcs_small l q ν.
Proof.
  induction l as [|c l IH]; cbn [dcs_small dcs_max] in *.
  - exact tt.
  - split.
    + pose proof (lt_leq_lt_trans (leq_nat_max_l _ _) h) as hc.
      destruct c as [x m|x v|x [|j]|x v w|x v w]; first [exact hc | exact tt].
    + exact (IH (lt_leq_lt_trans (leq_nat_max_r _ _) h)).
Qed.

(** [a] if [a < B], else [0]. *)
Definition nat_clip (B a : nat) : nat
  := match dec (a < B) with inl _ => a | inr _ => 0 end.

Example nat_clip_example : nat_clip 4 7 = 0 := idpath.

Lemma nat_clip_lt (B a : nat) (hB : 0 < B) : nat_clip B a < B.
Proof.
  unfold nat_clip. destruct (dec (a < B)) as [h | _]; assumption.
Qed.

Lemma nat_clip_eq (B a : nat) (h : a < B) : nat_clip B a = a.
Proof.
  unfold nat_clip. destruct (dec (a < B)) as [_ | h']; [reflexivity | destruct (h' h)].
Qed.

(** * 3. The system *)

(** [c] holds [y], [u], [u′], [q], [n] at [0] to [4] and the cipher of
    variable [x] at [5 + x]; [w] holds the parameters. *)
Definition ba_sys (l : list dcstr) (w c : nat -> nat) : Type
  := prod (prod (cipher_ones (c 3) (c 4) (c 1) (c 2))
                (c 0 = cipher (nat_pow 2 (4 * c 3)) vec_pred (c 4)))
       (prod (forall x, x < dcs_bound l
                        -> c (5 + x) = nat_meet (c (5 + x)) ((nat_pow 2 (c 3) - 1) * c 1))
             (dcs_ctest l (fun x => c (5 + x)) (c 0) (c 1) (c 2) (c 3) w)).

(** For no constraints and [n = 0], every cipher is [0]. *)
Example ba_sys_nil : ba_sys nil (fun _ => 0) (fun p => match p with 3 => 2 | _ => 0 end)
  := (((_, (idpath, idpath)), idpath), (fun x h => Empty_rec (not_lt_zero_r _ h), tt)).

Lemma ba_sys_ext (l : list dcstr) (w w' c c' : nat -> nat)
  (hc : forall p, p < 5 + dcs_bound l -> c p = c' p) (hw : forall j, w j = w' j)
  : ba_sys l w c -> ba_sys l w' c'.
Proof.
  assert (h5 : forall p, p < 5 -> c p = c' p)
    by exact (fun p hp => hc p (lt_lt_leq_trans hp (leq_add_r 5 _))).
  assert (hx : forall x, x < dcs_bound l -> c (5 + x) = c' (5 + x))
    by exact (fun x h => hc (5 + x) (leq_succ (leq_succ (leq_succ (leq_succ (leq_succ h)))))).
  unfold ba_sys.
  rewrite <- (h5 0 _), <- (h5 1 _), <- (h5 2 _), <- (h5 3 _), <- (h5 4 _).
  intros [hn [hcode ht]]. refine (hn, (_, _)).
  - intros x h. rewrite <- (hx x h). exact (hcode x h).
  - exact (dcs_ctest_ext l _ _ _ _ _ _ w w' hx hw ht).
Qed.

(** [ba_sys] unfolded, the form [drel_ba_parts] proves Diophantine. *)
Lemma ba_sys_iff (l : list dcstr) (w c : nat -> nat)
  : ba_sys l w c
    <-> prod (prod (cipher_ones (c 3) (c 4) (c 1) (c 2))
                   (c 0 = cipher (nat_pow 2 (4 * c 3)) vec_pred (c 4)))
          (prod (forall x, x < dcs_bound l
                           -> c (5 + x) = nat_meet (c (5 + x)) ((nat_pow 2 (c 3) - 1) * c 1))
                (dcs_ctest l (fun x => c (5 + x)) (c 0) (c 1) (c 2) (c 3) w)).
Proof.
  exact (idmap, idmap).
Qed.

(** * 4. Bounded quantification as a cipher system *)

(** [T] is the list [l] read at [vcons i w]. *)
Theorem bounded_all_iff (l : list dcstr) (T : nat -> (nat -> nat) -> Type)
  (hl : forall i w, T i w <-> hexists (fun φ => dcs_sem l φ (vcons i w))) (n : nat)
  (w : nat -> nat)
  : (forall i, i < n -> T i w) <-> hexists (fun c => prod (c 4 = n) (ba_sys l w c)).
Proof.
  split.
  - intro h.
    pose proof (fst (hexists_below_iff n (fun i φ => dcs_sem l φ (vcons i w)))
                  (fun i hi => fst (hl i w) (h i hi))) as hΦ.
    strip_truncations. destruct hΦ as [Φ hΦ].
    set (K := dcs_bound l).
    set (M := nat_max (dcs_max l w) (max_below (fun i => max_below (Φ i) K) n)).
    set (q := S (S (n + M))).
    set (r := nat_pow 2 (4 * q)).
    set (b := fun x p => nat_clip (nat_pow 2 q) (Φ (vec_pred p) x)).
    assert (hM : M < nat_pow 2 q)
      by exact (lt_trans (leq_succ (leq_succ_r (leq_add_l M n))) (nat_lt_pow_two q)).
    assert (hnq : n + 1 < q)
      by exact (transport (fun t => t < q) (nat_add_comm 1 n)
                  (leq_succ (leq_succ (leq_add_r n M)))).
    assert (hb : forall x p, b x p < nat_pow 2 q)
      by exact (fun x p => nat_clip_lt _ _ (nat_pow_two_pos q)).
    refine (tr (fun p => match p with
                         | 0 => cipher r vec_pred n | 1 => cipher r vec_one n
                         | 2 => cipher r vec_one' (S n) | 3 => q | 4 => n
                         | S (S (S (S (S x)))) => cipher r (b x) n
                         end; (idpath, _))).
    refine (((hnq, (idpath, idpath)), idpath), (_, _)).
    + intros x _. exact (snd (cipher_code_iff q n _) (b x; (hb x, idpath))).
    + refine (snd (dcs_ctest_iff l q n _ _ _ _ b w (hnq, (idpath, idpath)) idpath hb
                     (fun x _ => idpath)) (_, _)).
      * exact (dcs_small_max l q w (lt_leq_lt_trans (leq_nat_max_l _ _) hM)).
      * intros [|i] hi hin; [destruct (not_lt_zero_r _ hi) |].
        refine (dcs_sem_bound l (Φ i) _ _ _ (hΦ i hin)).
        intros x hx. symmetry. apply nat_clip_eq.
        exact (lt_leq_lt_trans
                 (leq_trans (le_max_below (Φ i) K x hx)
                    (leq_trans (le_max_below (fun i => max_below (Φ i) K) n i hin)
                       (leq_nat_max_r _ _))) hM).
  - intros h i hi. apply (snd (hl i w)). strip_truncations.
    destruct h as [c [e [[ho hy] [hcode ht]]]]. destruct e.
    set (K := dcs_bound l).
    assert (hcode' : forall x, x < K -> c (5 + x)
               = nat_meet (c (5 + x)) ((nat_pow 2 (c 3) - 1) * cipher (nat_pow 2 (4 * c 3)) vec_one (c 4)))
      by (intros x h; rewrite <- (fst (snd ho)); exact (hcode x h)).
    set (b := fun x => match dec (x < K) with
                       | inl h => (fst (cipher_code_iff (c 3) (c 4) (c (5 + x))) (hcode' x h)).1
                       | inr _ => fun _ => 0
                       end).
    assert (hb : forall x p, b x p < nat_pow 2 (c 3)).
    { intros x p. unfold b. destruct (dec (x < K)) as [h | _].
      - exact (fst (fst (cipher_code_iff (c 3) (c 4) (c (5 + x))) (hcode' x h)).2 p).
      - exact (nat_pow_two_pos _). }
    assert (hC : forall x, x < K -> c (5 + x) = cipher (nat_pow 2 (4 * c 3)) (b x) (c 4)).
    { intros x hx. unfold b. destruct (dec (x < K)) as [h | h].
      - exact (snd (fst (cipher_code_iff (c 3) (c 4) (c (5 + x))) (hcode' x h)).2).
      - destruct (h hx). }
    destruct (fst (dcs_ctest_iff l (c 3) (c 4) (c 0) (c 1) (c 2) (fun x => c (5 + x)) b w ho hy
                     hb hC) ht) as [_ hp].
    exact (tr (fun x => b x (S i); hp (S i) (leq_succ (leq_zero_l _)) hi)).
Qed.

(** [T] at every [u < f ν] holds exactly when [5 + K] numbers ahead
    of [ν] satisfy [n = f ν] and [ba_sys]. *)
Lemma bounded_all_vapp_iff (l : list dcstr) {f : (nat -> nat) -> nat} (hf : Dfun f)
  (T : nat -> (nat -> nat) -> Type)
  (hl : forall i w, T i w <-> hexists (fun φ => dcs_sem l φ (vcons i w))) (ν : nat -> nat)
  : (forall u, u < f ν -> T u ν)
    <-> hexists (fun c => let μ := vapp (5 + dcs_bound l) c ν in
                         prod (μ 4 = f (fun j => μ (5 + dcs_bound l + j)))
                           (ba_sys l (fun j => μ (5 + dcs_bound l + j)) μ)).
Proof.
  set (K := dcs_bound l).
  pose proof (bounded_all_iff l T hl) as core.
  assert (hfe : forall w w', (forall j, w j = w' j) -> f w = f w').
  { intros w w' h.
    exact (drel_ext hf (vcons (f w) w) (vcons (f w) w')
             (fun i => match i with 0 => idpath | S j => h j end) idpath). }
  assert (hv : forall c p, p < 5 + K -> vapp (5 + K) c ν p = c p)
    by exact (fun c p hp => vapp_lt (5 + K) c ν p hp).
  assert (hg : forall c j, vapp (5 + K) c ν (5 + K + j) = ν j)
    by exact (fun c j => vapp_ge (5 + K) c ν j).
  assert (h4 : 4 < 5 + K) by exact (leq_add_r 5 K).
  split.
  - intro h. refine (Trunc_functor (-1) _ (fst (core (f ν) ν) h)).
    intros [c [e hba]]. refine (c; (_, _)).
    + exact (hv c 4 h4 @ e @ hfe _ _ (fun j => (hg c j)^)).
    + exact (ba_sys_ext l ν _ c (vapp (5 + K) c ν) (fun p hp => (hv c p hp)^)
               (fun j => (hg c j)^) hba).
  - intros h u hu. refine (snd (core (f ν) ν) (Trunc_functor (-1) _ h) u hu).
    intros [c [e hba]]. refine (c; (_, _)).
    + exact ((hv c 4 h4)^ @ e @ hfe _ _ (hg c)).
    + exact (ba_sys_ext l _ ν (vapp (5 + K) c ν) c (hv c) (hg c) hba).
Qed.

(** * 5. The system is Diophantine; Theorem 2.8 *)

(** The parts end in [Qed]: with [Defined], compiling [drel_ba_parts]
    took more than 4 GB, and with [Qed] the file takes 2 GB. *)
Lemma drel_ba_ones
  : Drel (fun μ => prod (cipher_ones (μ 3) (μ 4) (μ 1) (μ 2))
                     (μ 0 = cipher (nat_pow 2 (4 * μ 3)) vec_pred (μ 4))).
Proof.
  exact drel_cipher_nat.
Qed.

Lemma drel_ba_codes (K : nat)
  : Drel (fun μ => forall x, x < K
                   -> μ (5 + x) = nat_meet (μ (5 + x)) ((nat_pow 2 (μ 3) - 1) * μ 1)).
Proof.
  exact (drel_all_below K
           (T := fun x μ => μ (5 + x) = nat_meet (μ (5 + x)) ((nat_pow 2 (μ 3) - 1) * μ 1))
           (fun x => drel_ren (fun p => match p with 0 => 5 + x | 1 => 3 | _ => 1 end)
                       drel_cipher_code)).
Qed.

Lemma drel_ba_ctest (l : list dcstr) (K : nat)
  : Drel (fun μ => dcs_ctest l (fun x => μ (5 + x)) (μ 0) (μ 1) (μ 2) (μ 3)
                     (fun j => μ (5 + K + j))).
Proof.
  exact (drel_dcs_ctest l (fun x => 5 + x) 0 1 2 3 (fun j => 5 + K + j)).
Qed.

Lemma drel_ba_parts (l : list dcstr) (K : nat)
  : Drel (fun μ => prod (prod (cipher_ones (μ 3) (μ 4) (μ 1) (μ 2))
                              (μ 0 = cipher (nat_pow 2 (4 * μ 3)) vec_pred (μ 4)))
                     (prod (forall x, x < dcs_bound l
                                      -> μ (5 + x) = nat_meet (μ (5 + x)) ((nat_pow 2 (μ 3) - 1) * μ 1))
                           (dcs_ctest l (fun x => μ (5 + x)) (μ 0) (μ 1) (μ 2) (μ 3)
                              (fun j => μ (5 + K + j))))).
Proof.
  exact (drel_and drel_ba_ones (drel_and (drel_ba_codes (dcs_bound l)) (drel_ba_ctest l K))).
Qed.

(** The parameters sit from [5 + K] on. *)
Theorem drel_ba_sys (l : list dcstr) (K : nat)
  : Drel (fun μ => ba_sys l (fun j => μ (5 + K + j)) μ).
Proof.
  exact (drel_equiv (fun μ => ba_sys_iff l (fun j => μ (5 + K + j)) μ) (drel_ba_parts l K)).
Qed.

(** Theorem 2.8. *)
Theorem drel_bounded_all {f : (nat -> nat) -> nat} (hf : Dfun f)
  {T : nat -> (nat -> nat) -> Type} (hT : Drel (fun ν => T (ν 0) (fun i => ν (S i))))
  : Drel (fun ν => forall u, u < f ν -> T u ν).
Proof.
  destruct (drel_elem hT) as [l hl].
  refine (drel_equiv (bounded_all_vapp_iff l hf T (fun i w => hl (vcons i w)))
            (drel_ex_many (5 + dcs_bound l)
               (T := fun μ => prod (μ 4 = f (fun j => μ (5 + dcs_bound l + j)))
                                (ba_sys l (fun j => μ (5 + dcs_bound l + j)) μ)) _)).
  exact (drel_and (drel_ren (fun p => match p with 0 => 4 | S j => 5 + dcs_bound l + j end) hf)
           (drel_ba_sys l (dcs_bound l))).
Defined. (* data: the formula is built *)
