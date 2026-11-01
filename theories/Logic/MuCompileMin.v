(** Compiling the minimisation of µ-recursive algorithms to Minsky
    machines. Given a family that compiles [f : mualg (S k)] (Theorem
    10.4's form, [mu_compiles]), [mu_min_code] copies the arguments to
    the registers from [m], runs [f] with the search value [0] at
    [k + m] and its result into [2 + (k + m)], and then loops on that
    result ([mm_loop]): while it is not [0], add one to the search
    value and run [f] again. At the end it moves the search value into
    [r] and clears the registers it used. [mu_compiled_min] says that
    the result compiles [mu_min f]. Completeness inducts on the length
    of the halting run: each round is the start of it, so what is left
    after the round ([mm_run_rest]) is shorter.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 10.2, Definition 10.3, p. 35:26, with the
    constraints of Theorem 10.4 there; the paper defers the compiler
    to Forster and Larchey-Wendling, CPP 2019, which was not read, so
    the code and its proofs are written here.

    Contents:
    1. The rest of a halting run
    2. One round of the search
    3. Minimisation

    Layer: Logic.
    Dependencies: Hierarchy List, ListLength, Update, FinSets, FinNat,
    FinSnoc; Combinatorics GraphPaths; Logic Minsky, MinskySubcode,
    MinskyGadgets, MinskyLoop, MuRecursive, MuCompile, MuCompileComp,
    MuCompileRec; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength Update FinSets FinNat FinSnoc.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.Logic Require Import Minsky MinskySubcode MinskyGadgets MinskyLoop MuRecursive
  MuCompile MuCompileComp MuCompileRec.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The rest of a halting run *)

(** A run of length [N] to a label outside the code, and a run [q]
    from the same start: [q] is the start of the first, and the rest
    has length [N - q.1]. *)
Lemma mm_run_rest {s : nat} {P : list mm_instr} {x x' y : mm_state}
  (q : gpaths (mm_step s P) x x') (hy : mm_out s P (fst y))
  : forall N, gpaths_of_length (mm_step s P) x y N
    -> {N' : nat & prod (N' + q.1 = N) (gpaths_of_length (mm_step s P) x' y N')}.
Proof.
  destruct q as [n q]. cbn [pr1]. revert x q. induction n as [| n IH]; intros x q N p.
  - destruct q. exact (N; (nat_add_zero_r N, p)).
  - destruct q as [u [e q]]. destruct N as [| N].
    + destruct p. destruct (mm_step_out s P _ _ hy e).
    + destruct p as [u' [e' p]]. destruct (mm_step_det s P _ _ _ e' e).
      destruct (IH _ q N p) as [N' [eN p']].
      exact (N'; (nat_add_succ_r N' n @ ap S eN, p')).
Defined. (* data: the rest of the run and its length *)

Example mm_run_rest_example
  : (mm_run_rest (s := 0) (P := nil) (y := (0, fun _ => 0)) (gnil (0, fun _ => 0)) idpath 0
       idpath).1 = 0
  := idpath.

(** * 2. One round of the search *)

(** Add one to the search value at [k + m], then run [f] at [1 + S L]
    with its arguments from [m], result in [2 + (k + m)] and spare
    registers from [4 + (k + m)]. *)
Definition mu_min_body {k : nat} (Cf : nat -> nat -> nat -> nat -> list mm_instr) (L m : nat)
  : list mm_instr
  := mm_incs (k + m) 1 ++ Cf (1 + S L) m (2 + (k + m)) (4 + (k + m)).

Example mu_min_body_example
  : mu_min_body (k := 0) (fun i _ r m => mm_clear i r m) 0 1
    = mm_inc 1 :: mm_dec 3 4 :: mm_dec 5 2 :: nil
  := idpath.

(** The search value [y] at [b] and the result [w] at [2 + b]. *)
Lemma mu_rec_state_at (b : nat) (σ : nat -> nat) (j d y : nat) : mu_rec_state b σ j d y b = y.
Proof.
  unfold mu_rec_state. mu_cases. reflexivity.
Qed.

Lemma mu_min_inc `{Funext} (b : nat) (σ : nat -> nat) (y d : nat)
  : update (mu_rec_state b σ 0 d y) b (1 + mu_rec_state b σ 0 d y b) = mu_rec_state b σ 0 d (S y).
Proof.
  rewrite mu_rec_state_at. unfold mu_rec_state. mu_upd; reflexivity.
Qed.

Section Round.

  Context `{Funext} {k : nat} (f : mualg (S k))
    (Cf : nat -> nat -> nat -> nat -> list mm_instr) (hf : mu_compiles f Cf)
    (v : Fin k -> nat) (m : nat) (σ : nat -> nat)
    (hz : forall u, k + m <= u -> σ u = 0) (hv : forall q, σ (fin_to_nat q + m) = v q).

  (** [f] runs on the arguments and the search value. *)
  Lemma mu_min_f (l y w : nat)
    : (forall x, mu_rel f (fin_snoc v y) x
         -> gpaths (mm_step l (Cf l m (2 + (k + m)) (4 + (k + m))))
              (l, mu_rec_state (k + m) σ 0 w y)
              (length (Cf l m (2 + (k + m)) (4 + (k + m))) + l, mu_rec_state (k + m) σ 0 x y))
      * (mm_halts l (Cf l m (2 + (k + m)) (4 + (k + m))) (l, mu_rec_state (k + m) σ 0 w y)
         -> hexists (fun x => mu_rel f (fin_snoc v y) x)).
  Proof.
    assert (l1 : 1 + (k + m) < 3 + (k + m)) by exact (leq_succ_r (leq_refl _)).
    assert (hzΛ : forall u, 4 + (k + m) <= u -> mu_rec_state (k + m) σ 0 w y u = 0).
    { intros u hu. rewrite (mu_rec_state_out _ _ _ _ _ _ (inr (leq_trans (leq_succ_r (leq_refl _)) hu))).
      exact (hz u (leq_trans (leq_add_l _ 4) hu)). }
    assert (hvΛ : forall q, mu_rec_state (k + m) σ 0 w y (fin_to_nat q + m) = fin_snoc v y q).
    { intros [q | []]; cbn [fin_to_nat fin_snoc].
      - rewrite (mu_rec_state_out _ _ _ _ _ _
          (inl (nat_add_r_strictly_monotone m (is_bounded_fin_to_nat q)))).
        exact (hv q).
      - exact (mu_rec_state_at _ _ _ _ _). }
    pose proof (hf l m (2 + (k + m)) (4 + (k + m)) (leq_succ_r (leq_refl _))
      (fun h => lt_irrefl _ (lt_lt_leq_trans l1 (snd h))) (leq_add_l _ 3) (fin_snoc v y)
      (mu_rec_state (k + m) σ 0 w y) hzΛ hvΛ) as h.
    exact ((fun x hx => transport (fun u => gpaths _ _ (_, u)) (update_update _ _ _ _ _)
      (fst h x hx)), snd h).
  Qed.

  (** A round from the search value [y] with [f]'s result [S d] ends
      at [S y] with [f]'s result there. *)
  Lemma mu_min_round (L y d w : nat) (hw : mu_rel f (fin_snoc v (S y)) w)
    : gpaths (mm_step L (mm_loop L (2 + (k + m)) (5 + (k + m)) (mu_min_body (k := k) Cf L m)))
        (L, mu_rec_state (k + m) σ 0 (S d) y) (L, mu_rec_state (k + m) σ 0 w (S y)).
  Proof.
    refine (mm_loop_iter L (2 + (k + m)) (5 + (k + m)) _ _ _ d (update_same _ _ _ _) _ _).
    - rewrite (mu_rec_state_out _ _ _ _ _ _ (inr (leq_add_l (3 + (k + m)) 2))).
      exact (hz _ (leq_add_l _ 5)).
    - refine (transport (fun u => gpaths _ (S L, u) _) (update_update _ _ _ _ _)^ _).
      refine (mm_app_run (transport (fun u => gpaths _ _ (_, u)) (mu_min_inc _ σ y d)
        (mm_incs_run (S L) (k + m) 1 _)) (fst (mu_min_f (1 + S L) (S y) d) w hw)).
  Qed.

  (** A machine that halts from the start of a round, with the loop
      inside it, gives a value of [f] at the next search value. *)
  Lemma mu_min_round_halts (L y d t : nat) (Q : list mm_instr)
    (hQ : mm_sub L (mm_loop L (2 + (k + m)) (5 + (k + m)) (mu_min_body (k := k) Cf L m)) t Q)
    (hh : mm_halts t Q (L, mu_rec_state (k + m) σ 0 (S d) y))
    : hexists (fun x => mu_rel f (fin_snoc v (S y)) x).
  Proof.
    assert (hB : mm_sub (S L) (mu_min_body (k := k) Cf L m) t Q)
      by exact (mm_sub_trans (mm_sub_app_r _ _ _) (mm_sub_trans (mm_loop_sub _ _ _ _) hQ)).
    pose proof (mm_halts_forward t Q _ _ (mm_sub_steps hQ _ _
      (mm_loop_dec L (2 + (k + m)) (5 + (k + m)) (mu_min_body (k := k) Cf L m) _ d
        (update_same _ _ _ _))) hh) as h1.
    rewrite (update_update _ _ (2 + (k + m)) (S d) d) in h1.
    pose proof (mm_halts_forward t Q _ _ (mm_sub_steps (mm_sub_trans (mm_sub_app_r _ _ _) hB) _ _
      (mm_incs_run (S L) (k + m) 1 _)) h1) as h2.
    rewrite (mu_min_inc _ σ y d) in h2.
    refine (snd (mu_min_f (1 + S L) (S y) d) (mm_sub_halts _ _ h2)).
    exact (mm_sub_trans (mu_sub_after (S L) (mm_incs (k + m) 1) _) hB).
  Qed.

End Round.

(** * 3. Minimisation *)

Definition mu_min_code {k : nat} (Cf : nat -> nat -> nat -> nat -> list mm_instr) (i p r m : nat)
  : list mm_instr
  := let A := mu_args_code k mu_rec_prj i p m (4 + (k + m)) in
     let F := Cf (length A + i) m (2 + (k + m)) (4 + (k + m)) in
     let L := length F + (length A + i) in
     let Lp := mm_loop L (2 + (k + m)) (5 + (k + m)) (mu_min_body (k := k) Cf L m) in
     A ++ F ++ Lp ++ mu_rec_exit (length Lp + L) r m k.

Example mu_min_code_example
  : length (mu_min_code (k := 0) (fun i _ r m => mm_clear i r m) 0 0 0 1) = 16
  := idpath.

Theorem mu_compiled_min `{Funext} {k : nat} (f : mualg (S k))
  (Cf : nat -> nat -> nat -> nat -> list mm_instr) (hf : mu_compiles f Cf)
  : mu_compiles (mu_min f) (mu_min_code (k := k) Cf).
Proof.
  intros i p r m hr hn hm v ρ hz hv.
  set (b := k + m).
  set (A := mu_args_code k mu_rec_prj i p m (4 + b)).
  set (F := Cf (length A + i) m (2 + b) (4 + b)).
  set (L := length F + (length A + i)).
  set (Lp := mm_loop L (2 + b) (5 + b) (mu_min_body (k := k) Cf L m)).
  set (X := mu_rec_exit (length Lp + L) r m k).
  change (mu_min_code (k := k) Cf i p r m) with (A ++ F ++ Lp ++ X).
  assert (hmb : m <= b) by exact (leq_add_l m k).
  destruct (mu_args_run v p m (4 + b) hm ρ hz hv k (leq_add_l b 4) mu_prj mu_rec_prj
    (fun q i' p' r' m' hr' hn' hm' => mu_compiled_prj q i' p' r' m' hr' hn' hm') i v
    (fun _ => idpath)) as [σ [[runA agA] vlA]].
  assert (hzσ : forall u, b <= u -> σ u = 0).
  { intros u hu. rewrite (agA u (inr hu)). exact (hz u (leq_trans hmb hu)). }
  assert (hA : mm_sub i A i (A ++ F ++ Lp ++ X)) by exact (mm_sub_app_r _ _ _).
  assert (hF : mm_sub (length A + i) F i (A ++ F ++ Lp ++ X))
    by exact (mm_sub_trans (mm_sub_app_r _ _ _) (mu_sub_after _ _ _)).
  assert (hL : mm_sub L Lp i (A ++ F ++ Lp ++ X))
    by exact (mm_sub_trans (mm_sub_app_r _ _ _)
      (mm_sub_trans (mu_sub_after _ _ _) (mu_sub_after _ _ _))).
  assert (hX : mm_sub (length Lp + L) X i (A ++ F ++ Lp ++ X))
    by exact (mm_sub_trans (mu_sub_after _ _ _)
      (mm_sub_trans (mu_sub_after _ _ _) (mu_sub_after _ _ _))).
  (** The copies leave the search value and [f]'s result at [0]. *)
  assert (e0 : σ = mu_rec_state b σ 0 0 0).
  { unfold mu_rec_state. mu_upd; try reflexivity;
      first [exact (hzσ _ (leq_refl _)) | exact (hzσ _ (leq_add_l _ _))]. }
  assert (runA' : gpaths (mm_step i A) (i, ρ) (length A + i, mu_rec_state b σ 0 0 0))
    by exact (transport (fun u => gpaths _ _ (_, u)) e0 runA).
  assert (pre : forall w, mu_rel f (fin_snoc v 0) w
            -> gpaths (mm_step i (A ++ F ++ Lp ++ X)) (i, ρ) (L, mu_rec_state b σ 0 w 0)).
  { intros w hw. exact (gconcat (mm_sub_steps hA _ _ runA')
      (mm_sub_steps hF _ _ (fst (mu_min_f f Cf hf v m σ hzσ vlA (length A + i) 0 0) w hw))). }
  split.
  - intros x [hx hlt].
    (** Round after round, up to the least zero. *)
    assert (loop : forall y, y <= x -> forall w, mu_rel f (fin_snoc v y) w
              -> gpaths (mm_step i (A ++ F ++ Lp ++ X)) (i, ρ) (L, mu_rec_state b σ 0 w y)).
    { induction y as [| y IH]; intros hy w hw.
      - exact (pre w hw).
      - destruct (hlt y hy) as [d hd].
        refine (gconcat (IH (leq_trans (leq_succ_r (leq_refl _)) hy) (S d) hd)
          (mm_sub_steps hL _ _ (mu_min_round f Cf hf v m σ hzσ vlA L y d w hw))). }
    pose proof (gconcat (loop x (leq_refl _) 0 hx)
      (mm_sub_steps hL _ _ (mm_loop_exit _ _ _ _ _ (update_same _ _ _ _)))) as runL.
    assert (eE : length (A ++ F ++ Lp ++ X) + i = length X + (length Lp + L)).
    { rewrite (mu_app_len i A), (mu_app_len _ F), (mu_app_len _ Lp). reflexivity. }
    rewrite eE.
    exact (gconcat runL (mm_sub_steps hX _ _ (mu_rec_exit_run k m r (length Lp + L) hr ρ σ hz agA 0 x))).
  - intro hh.
    pose proof (fst (mm_sub_run_halts hA runA') hh) as h1.
    refine (Trunc_rec _ (snd (mu_min_f f Cf hf v m σ hzσ vlA (length A + i) 0 0)
      (mm_sub_halts hF _ h1))). intros [w0 hw0].
    pose proof (mm_halts_forward _ _ _ _ (pre w0 hw0) hh) as h2.
    (** By the length of the rest of the halting run. *)
    assert (search : forall N y w e, (forall y', y' < y -> {z : nat & mu_rel f (fin_snoc v y') (S z)})
              -> mu_rel f (fin_snoc v y) w
              -> gpaths_of_length (mm_step i (A ++ F ++ Lp ++ X)) (L, mu_rec_state b σ 0 w y) e N
              -> mm_out i (A ++ F ++ Lp ++ X) (fst e)
              -> hexists (fun x => mu_rel (mu_min f) v x)).
    { refine (nat_ind_strong _ _). intros N IH y w e hlt hw pN he. destruct w as [| d].
      - exact (tr (y; (hw, hlt))).
      - refine (Trunc_rec _ (mu_min_round_halts f Cf hf v m σ hzσ vlA L y d i _ hL
          (tr (e; (tr (N; pN), he))))). intros [w hw'].
        pose proof (mm_sub_steps hL _ _ (mu_min_round f Cf hf v m σ hzσ vlA L y d w hw')) as q.
        destruct (mm_run_rest q he N pN) as [N' [eN pN']].
        refine (IH N' _ (S y) w e _ hw' pN' he).
        + destruct q as [[| n] q]; cbn [pr1] in eN.
          * pose proof (ap (fun s => snd s b) q) as eb. cbn [snd] in eb.
            rewrite !mu_rec_state_at in eb. destruct (mu_ne_add 0 y eb^).
          * rewrite <- eN, nat_add_succ_r. exact (leq_succ (leq_add_r N' n)).
        + intros y' hy'. destruct (leq_dichotomy y y') as [l | l].
          * rewrite (leq_antisym (leq_pred' hy') l). exact (d; hw).
          * exact (hlt y' l). }
    refine (Trunc_rec _ h2). intros [e [hp he]].
    refine (Trunc_rec _ hp). intros [N pN].
    exact (search N 0 w0 e (fun y' hy' => Empty_rec (not_lt_zero_r y' hy')) hw0 pN he).
Qed.

(** The least [y] at which the identity on the new last argument is
    [0], compiled; it is [0]. *)
Example mu_compiled_min_prj `{Funext}
  : mu_compiles (mu_min (mu_prj (k := 1) mu_last)) (mu_min_code (k := 0) (mu_rec_prj mu_last))
  := mu_compiled_min _ _ (fun i p r m hr hn hm => mu_compiled_prj mu_last i p r m hr hn hm).
