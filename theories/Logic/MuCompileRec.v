(** Compiling primitive recursion of µ-recursive algorithms to Minsky
    machines, as a counted loop ([Logic/MinskyLoop]). Given families
    that compile [f : mualg k] and [g : mualg (2 + k)] (Theorem 10.4's
    form, [mu_compiles]), [mu_rec_code] copies the first [k] arguments
    to the registers from [m], runs [f] into [k + m], copies the
    recursion argument into the counter [2 + (k + m)], and then loops:
    each round runs [g] on the copies, the previous value at [k + m]
    and the round number at [1 + (k + m)], and moves its result into
    [k + m]. At the end it moves [k + m] into [r] and clears the
    registers it used. [mu_compiled_rec] says that the result compiles
    [mu_rec f g]; the run follows the recursion one step per round,
    and halting gives each round's value by [g]'s completeness.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 10.2, Definition 10.3, p. 35:26, with the
    constraints of Theorem 10.4 there; the paper defers the compiler
    to Forster and Larchey-Wendling, CPP 2019, which was not read, so
    the code and its proofs are written here.

    Contents:
    1. The state of the loop
    2. One round
    3. Primitive recursion

    Layer: Logic.
    Dependencies: Hierarchy List, ListLength, Update, FinSets, FinNat,
    FinSnoc; Combinatorics GraphPaths; Logic Minsky, MinskySubcode,
    MinskyGadgets, MinskyLoop, MuRecursive, MuCompile, MuCompileComp;
    HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength Update FinSets FinNat FinSnoc.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.Logic Require Import Minsky MinskySubcode MinskyGadgets MinskyLoop MuRecursive
  MuCompile MuCompileComp.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. The state of the loop *)

Lemma mu_ne_add (n b : nat) : S n + b <> b.
Proof.
  intro e. exact (mu_lt_ne (leq_succ (leq_add_l b n)) e^).
Qed.

Lemma mu_add_r_inj (x y b : nat) (e : x + b = y + b) : x = y.
Proof.
  revert e. induction b as [| b IH]; intro e.
  - rewrite !nat_add_zero_r in e. exact e.
  - apply IH. rewrite !nat_add_succ_r in e. exact (path_nat_succ _ _ e).
Qed.

(** A register below [b] is none of [c + b]. *)
Lemma mu_below {a b : nat} (c : nat) (h : a < b) : a <> c + b.
Proof.
  exact (mu_lt_ne (lt_lt_leq_trans h (leq_add_l b c))).
Qed.

(** Refute [x + b = y + b] for distinct numerals [x] and [y]. *)
Ltac mu_refute e :=
  match type of e with
  | ?x + ?b = ?y + ?b => apply mu_add_r_inj in e
  | ?b = ?y + ?b => apply (mu_add_r_inj 0 y b) in e
  | ?x + ?b = ?b => apply (mu_add_r_inj x 0 b) in e
  end;
  repeat (match type of e with S _ = S _ => apply path_nat_succ in e end);
  first [elim (neq_nat_zero_succ _ e) | elim (neq_nat_zero_succ _ e^)].

(** Split a value built from updates by the cases of each update,
    dropping a case that makes [x + b] and [y + b] equal. *)
Ltac mu_cases := rewrite ?update_const;
  repeat (match goal with |- context [dec_paths ?a ?b] =>
    let p := fresh "p" in destruct (dec_paths a b) as [p | p];
      [first [mu_refute p | destruct p | clear p] | try (elim (p idpath))] end).

Ltac mu_upd := apply path_forall; let u := fresh "u" in intro u; mu_cases.

Ltac mu_ne := let e := fresh "e" in intro e; mu_refute e.

(** The loop's registers over [σ]: the value [y] at [b], the round
    [j] at [1 + b] and the rounds left [d] at [2 + b]. *)
Definition mu_rec_state (b : nat) (σ : nat -> nat) (j d y : nat) : nat -> nat
  := update (update (update σ b y) (1 + b) j) (2 + b) d.

Example mu_rec_state_example : mu_rec_state 1 (fun _ => 0) 4 5 6 3 = 5 := idpath.

Lemma mu_rec_state_out (b : nat) (σ : nat -> nat) (j d y u : nat) (h : (u < b) + (3 + b <= u))
  : mu_rec_state b σ j d y u = σ u.
Proof.
  assert (n : forall c, c <= 2 -> c + b <> u).
  { intros c hc e. destruct e. destruct h as [l | l].
    - exact (lt_irrefl _ (lt_lt_leq_trans l (leq_add_l b c))).
    - exact (lt_irrefl _ (lt_lt_leq_trans (leq_trans (nat_add_r_monotone b (leq_succ hc)) l)
        (leq_refl _))). }
  unfold mu_rec_state.
  rewrite (update_other _ _ _ u _ (n 2 (leq_refl _))),
    (update_other _ _ _ u _ (n 1 (leq_succ_r (leq_refl _)))).
  exact (update_other _ _ _ u _ (n 0 (leq_succ_r (leq_succ_r (leq_refl _))))).
Qed.

(** * 2. One round *)

(** [g] at [S L], with its arguments from [m], result in [3 + (k + m)]
    and spare registers from [4 + (k + m)]; then [3 + (k + m)] moved
    into [k + m], and one more round counted. *)
Definition mu_rec_body {k : nat} (Cg : nat -> nat -> nat -> nat -> list mm_instr) (L m : nat)
  : list mm_instr
  := Cg (S L) m (3 + (k + m)) (4 + (k + m))
     ++ mm_clear (length (Cg (S L) m (3 + (k + m)) (4 + (k + m))) + S L) (k + m) (5 + (k + m))
     ++ mm_move (2 + (length (Cg (S L) m (3 + (k + m)) (4 + (k + m))) + S L)) (3 + (k + m)) (k + m)
          (5 + (k + m))
     ++ mm_incs (1 + (k + m)) 1.

Example mu_rec_body_example
  : mu_rec_body (k := 0) (fun i _ r m => mm_clear i r m) 0 0
    = mm_dec 3 3 :: mm_dec 4 1 :: mm_dec 0 5 :: mm_dec 5 3 :: mm_dec 3 8 :: mm_inc 0
      :: mm_dec 5 5 :: mm_inc 1 :: nil
  := idpath.

Section Round.

  Context `{Funext} {k : nat} (g : mualg (S (S k)))
    (Cg : nat -> nat -> nat -> nat -> list mm_instr) (hg : mu_compiles g Cg)
    (v : Fin k -> nat) (m : nat) (σ : nat -> nat)
    (hz : forall u, k + m <= u -> σ u = 0) (hv : forall q, σ (fin_to_nat q + m) = v q).

  (** [g] runs on the copies, the value and the round. *)
  Lemma mu_rec_g (L j d y : nat)
    : (forall x, mu_rel g (fin_snoc (fin_snoc v y) j) x
         -> gpaths (mm_step (S L) (Cg (S L) m (3 + (k + m)) (4 + (k + m))))
              (S L, mu_rec_state (k + m) σ j d y)
              (length (Cg (S L) m (3 + (k + m)) (4 + (k + m))) + S L,
               update (mu_rec_state (k + m) σ j d y) (3 + (k + m)) x))
      * (mm_halts (S L) (Cg (S L) m (3 + (k + m)) (4 + (k + m)))
           (S L, mu_rec_state (k + m) σ j d y)
         -> hexists (fun x => mu_rel g (fin_snoc (fin_snoc v y) j) x)).
  Proof.
    assert (l2 : 2 + (k + m) < 4 + (k + m)) by exact (leq_succ_r (leq_refl _)).
    refine (hg (S L) m _ _ (leq_refl _) _ (leq_trans (leq_succ_r (leq_refl _)) l2) _ _ _ _).
    - intros [_ l]. exact (lt_irrefl _ (lt_lt_leq_trans l2 l)).
    - intros u hu. rewrite (mu_rec_state_out _ _ _ _ _ _ (inr (leq_trans (leq_succ_r (leq_refl _)) hu))).
      exact (hz u (leq_trans (leq_add_l _ 4) hu)).
    - intros [[q | []] | []]; cbn [fin_to_nat fin_snoc].
      + rewrite (mu_rec_state_out _ _ _ _ _ _
          (inl (nat_add_r_strictly_monotone m (is_bounded_fin_to_nat q)))).
        exact (hv q).
      + unfold mu_rec_state. mu_cases. reflexivity.
      + unfold mu_rec_state. change (S k + m) with (1 + (k + m)). mu_cases. reflexivity.
  Qed.

  (** A round from [j] with [S d] left and value [y] ends at [S j],
      [d] and the value [y'] that [g] returns. *)
  Lemma mu_rec_round (L j d y y' : nat) (hy : mu_rel g (fin_snoc (fin_snoc v y) j) y')
    : gpaths (mm_step L (mm_loop L (2 + (k + m)) (5 + (k + m)) (mu_rec_body (k := k) Cg L m)))
        (L, mu_rec_state (k + m) σ j (S d) y) (L, mu_rec_state (k + m) σ (S j) d y').
  Proof.
    set (G := Cg (S L) m (3 + (k + m)) (4 + (k + m))).
    set (Λ := mu_rec_state (k + m) σ j d y).
    assert (hW : σ (3 + (k + m)) = 0) by exact (hz _ (leq_add_l _ 3)).
    assert (hZ : σ (5 + (k + m)) = 0) by exact (hz _ (leq_add_l _ 5)).
    set (v1 := update Λ (3 + (k + m)) y').
    assert (hz1 : v1 (5 + (k + m)) = 0).
    { unfold v1, Λ, mu_rec_state. mu_cases. exact hZ. }
    set (v2 := update v1 (k + m) 0).
    assert (hz2 : v2 (5 + (k + m)) = 0).
    { unfold v2, v1, Λ, mu_rec_state. mu_cases. exact hZ. }
    pose proof (mm_clear_run (length G + S L) (k + m) (5 + (k + m)) ltac:(mu_ne) v1 hz1) as runC.
    pose proof (mm_move_run (2 + (length G + S L)) (3 + (k + m)) (k + m) (5 + (k + m))
      ltac:(mu_ne) ltac:(mu_ne) ltac:(mu_ne) v2 hz2) as runM.
    pose proof (mm_incs_run (3 + (2 + (length G + S L))) (1 + (k + m)) 1
      (update (update v2 (3 + (k + m)) 0) (k + m) (v2 (k + m) + v2 (3 + (k + m))))) as runI.
    refine (mm_loop_iter L (2 + (k + m)) (5 + (k + m)) _ _ _ d (update_same _ _ _ _) _ _).
    - unfold mu_rec_state. mu_cases. exact hZ.
    - refine (transport (fun u => gpaths _ (S L, u) _) (update_update _ _ _ _ _)^ _).
      refine (transport (fun u => gpaths _ _ (_, u)) _
        (mm_app_run (fst (mu_rec_g L j d y) y' hy) (mm_app_run runC (mm_app_run runM runI)))).
      unfold v2, v1, Λ, mu_rec_state. mu_upd; try reflexivity. exact hW^.
  Qed.

  (** A machine that halts from the start of a round, with the loop
      inside it, gives a value of [g] for that round. *)
  Lemma mu_rec_round_halts (L j d y t : nat) (Q : list mm_instr)
    (hQ : mm_sub L (mm_loop L (2 + (k + m)) (5 + (k + m)) (mu_rec_body (k := k) Cg L m)) t Q)
    (hh : mm_halts t Q (L, mu_rec_state (k + m) σ j (S d) y))
    : hexists (fun x => mu_rel g (fin_snoc (fin_snoc v y) j) x).
  Proof.
    pose proof (mm_halts_forward t Q _ _ (mm_sub_steps hQ _ _
      (mm_loop_dec L (2 + (k + m)) (5 + (k + m)) (mu_rec_body (k := k) Cg L m) _ d
        (update_same _ _ _ _))) hh) as h1.
    rewrite (update_update _ _ (2 + (k + m)) (S d) d) in h1.
    refine (snd (mu_rec_g L j d y) (mm_sub_halts _ _ h1)).
    refine (mm_sub_trans (mm_sub_app_r _ _ _) (mm_sub_trans (mm_sub_app_r _ _ _)
      (mm_sub_trans (mm_loop_sub _ _ _ _) hQ))).
  Qed.

End Round.

(** * 3. Primitive recursion *)

(** A piece after the code before it. *)
Definition mu_sub_after (i : nat) (P Q : list mm_instr) : mm_sub (length P + i) Q i (P ++ Q)
  := transport (fun l => mm_sub l Q i (P ++ Q)) (nat_add_comm i (length P)) (mm_sub_app_l i P Q).

Lemma mu_app_len (i : nat) (P Q : list mm_instr) : length (P ++ Q) + i = length Q + (length P + i).
Proof.
  rewrite length_app, nat_add_assoc, (nat_add_comm (length Q)). reflexivity.
Qed.

(** The projections, compiled as reads. *)
Definition mu_rec_prj {k : nat} (q : Fin k) (i p r m : nat) : list mm_instr
  := mm_read i (fin_to_nat q + p) r m (S m).

Example mu_rec_prj_example : mu_rec_prj (k := 1) mu_last 0 0 1 2 = mm_read 0 0 1 2 3 := idpath.

(** At [E], move the value at [k + m] into [r], then clear [m] to
    [1 + (k + m)]. *)
Definition mu_rec_exit (E r m k : nat) : list mm_instr
  := mm_clear E r (5 + (k + m)) ++ mm_move (2 + E) (k + m) r (5 + (k + m))
     ++ mm_clears (3 + (2 + E)) m (2 + k) (5 + (k + m)).

Example mu_rec_exit_example
  : mu_rec_exit 0 0 1 0 = mm_dec 0 2 :: mm_dec 6 0 :: mm_dec 1 5 :: mm_inc 0 :: mm_dec 6 2
      :: mm_dec 2 7 :: mm_dec 6 5 :: mm_dec 1 9 :: mm_dec 6 7 :: nil
  := idpath.

(** The exit, from a state of the loop with no rounds left, ends at
    the starting registers with the value in [r]. *)
Lemma mu_rec_exit_run `{Funext} (k m r E : nat) (hr : r < m) (ρ σ : nat -> nat)
  (hz : forall u, m <= u -> ρ u = 0) (ag : forall u, (u < m) + (k + m <= u) -> σ u = ρ u)
  (j x : nat)
  : gpaths (mm_step E (mu_rec_exit E r m k)) (E, mu_rec_state (k + m) σ j 0 x)
      (length (mu_rec_exit E r m k) + E, update ρ r x).
Proof.
  set (b := k + m).
  assert (hmb : m <= b) by exact (leq_add_l m k).
  assert (hrb : r < b) by exact (lt_lt_leq_trans hr hmb).
  assert (hzσ : forall u, b <= u -> σ u = 0).
  { intros u hu. rewrite (ag u (inr hu)). exact (hz u (leq_trans hmb hu)). }
  set (Λ := mu_rec_state b σ j 0 x).
  assert (hZ : Λ (5 + b) = 0).
  { unfold Λ. rewrite (mu_rec_state_out b σ j 0 x (5 + b) (inr (leq_add_l (3 + b) 2))).
    exact (hzσ _ (leq_add_l b 5)). }
  set (w := update Λ r 0).
  assert (hZw : w (5 + b) = 0).
  { unfold w. rewrite (update_other _ _ r _ _ (mu_below 5 hrb)). exact hZ. }
  pose proof (mm_move_run (2 + E) b r (5 + b) (fun e => mu_below 0 hrb e^) ltac:(mu_ne)
    (fun e => mu_below 5 hrb e^) w hZw) as runM.
  assert (wr : w r = 0) by exact (update_same _ _ _ _).
  assert (wb : w b = x).
  { unfold w. rewrite (update_other _ _ r b _ (mu_below 0 hrb)). unfold Λ, mu_rec_state. mu_cases.
    reflexivity. }
  rewrite wr, wb in runM.
  set (w2 := update (update w b 0) r x) in runM.
  assert (hZ2 : w2 (5 + b) = 0).
  { unfold w2. rewrite (update_other _ _ r _ _ (mu_below 5 hrb)),
      (update_other _ _ b (5 + b) _ ltac:(mu_ne)). exact hZw. }
  destruct (mm_clears_run m (5 + b) (2 + k) (3 + (2 + E)) w2 (inr (leq_add_l _ 3)) hZ2)
    as [τ [[runZ agZ] zrZ]].
  pose proof (mm_app_run (mm_clear_run E r (5 + b) (fun e => mu_below 5 hrb e^) Λ hZ)
    (mm_app_run runM runZ)) as runX.
  refine (transport (fun u => gpaths (mm_step E (mu_rec_exit E r m k)) (E, Λ)
    (length (mu_rec_exit E r m k) + E, u)) _ runX).
  apply path_forall. intro u. destruct (leq_dichotomy m u) as [l1 | l1].
  + assert (nru : r <> u) by exact (mu_lt_ne (lt_lt_leq_trans hr l1)).
    rewrite (update_other _ ρ r u x nru). destruct (leq_dichotomy (2 + b) u) as [l2 | l2].
    * rewrite (agZ u (inr l2)). unfold w2, w.
      rewrite (update_other _ _ r u _ nru), (update_other _ _ b u _ (mu_lt_ne (leq_trans
        (leq_add_l (S b) 1) l2))), (update_other _ _ r u _ nru).
      destruct (leq_dichotomy (3 + b) u) as [l3 | l3].
      -- unfold Λ. rewrite (mu_rec_state_out _ _ _ _ _ _ (inr l3)). exact (ag u (inr (leq_trans
           (leq_add_l b 3) l3))).
      -- rewrite (leq_antisym (leq_pred' l3) l2). unfold Λ, mu_rec_state.
         rewrite update_same. exact (hz _ (leq_trans hmb (leq_add_l b 2)))^.
    * rewrite (zrZ u l1 l2). exact (hz u l1)^.
  + rewrite (agZ u (inl l1)). unfold w2, w. destruct (dec_paths r u) as [e | nru].
    * destruct e. rewrite !update_same. reflexivity.
    * unfold Λ. rewrite (update_other _ _ r u x nru), (update_other _ ρ r u x nru),
        (update_other _ _ b u _ (fun e => mu_lt_ne (lt_lt_leq_trans l1 hmb) e^)),
        (update_other _ _ r u _ nru), (mu_rec_state_out _ _ _ _ _ _ (inl (lt_lt_leq_trans l1 hmb))).
      exact (ag u (inl l1)).
Qed.

Definition mu_rec_code {k : nat} (Cf Cg : nat -> nat -> nat -> nat -> list mm_instr)
  (i p r m : nat) : list mm_instr
  := let A := mu_args_code k mu_rec_prj i p m (4 + (k + m)) in
     let F := Cf (length A + i) p (k + m) (4 + (k + m)) in
     let C := mm_copy (length F + (length A + i)) (k + p) (2 + (k + m)) (4 + (k + m)) (5 + (k + m)) in
     let L := length C + (length F + (length A + i)) in
     let Lp := mm_loop L (2 + (k + m)) (5 + (k + m)) (mu_rec_body (k := k) Cg L m) in
     A ++ F ++ C ++ Lp ++ mu_rec_exit (length Lp + L) r m k.

Example mu_rec_code_example
  : length (mu_rec_code (k := 0) (fun i _ r m => mm_clear i r m) (fun i _ r m => mm_clear i r m)
      0 0 1 2) = 28
  := idpath.

Theorem mu_compiled_rec `{Funext} {k : nat} (f : mualg k) (g : mualg (S (S k)))
  (Cf Cg : nat -> nat -> nat -> nat -> list mm_instr)
  (hf : mu_compiles f Cf) (hg : mu_compiles g Cg)
  : mu_compiles (mu_rec f g) (mu_rec_code (k := k) Cf Cg).
Proof.
  intros i p r m hr hn hm v ρ hz hv.
  set (b := k + m).
  set (v' := fun j => v (inl j)).
  set (n := v mu_last).
  set (A := mu_args_code k mu_rec_prj i p m (4 + b)).
  set (F := Cf (length A + i) p b (4 + b)).
  set (C := mm_copy (length F + (length A + i)) (k + p) (2 + b) (4 + b) (5 + b)).
  set (L := length C + (length F + (length A + i))).
  set (Lp := mm_loop L (2 + b) (5 + b) (mu_rec_body (k := k) Cg L m)).
  set (X := mu_rec_exit (length Lp + L) r m k).
  change (mu_rec_code (k := k) Cf Cg i p r m) with (A ++ F ++ C ++ Lp ++ X).
  assert (hkp : k + p < m) by exact hm.
  assert (hmb : m <= b) by exact (leq_add_l m k).
  destruct (mu_args_run v' p m (4 + b) (leq_trans (leq_succ_r (leq_refl _)) hm) ρ hz
    (fun q => hv (inl q)) k (leq_add_l b 4) mu_prj mu_rec_prj
    (fun q i' p' r' m' hr' hn' hm' => mu_compiled_prj q i' p' r' m' hr' hn' hm') i v'
    (fun _ => idpath)) as [σ [[runA agA] vlA]].
  assert (hzσ : forall u, b <= u -> σ u = 0).
  { intros u hu. rewrite (agA u (inr hu)). exact (hz u (leq_trans hmb hu)). }
  assert (hA : mm_sub i A i (A ++ F ++ C ++ Lp ++ X)) by exact (mm_sub_app_r _ _ _).
  assert (hF : mm_sub (length A + i) F i (A ++ F ++ C ++ Lp ++ X))
    by exact (mm_sub_trans (mm_sub_app_r _ _ _) (mu_sub_after _ _ _)).
  assert (hC : mm_sub (length F + (length A + i)) C i (A ++ F ++ C ++ Lp ++ X))
    by exact (mm_sub_trans (mm_sub_app_r _ _ _)
      (mm_sub_trans (mu_sub_after _ _ _) (mu_sub_after _ _ _))).
  assert (hL : mm_sub L Lp i (A ++ F ++ C ++ Lp ++ X))
    by exact (mm_sub_trans (mm_sub_app_r _ _ _) (mm_sub_trans (mu_sub_after _ _ _)
      (mm_sub_trans (mu_sub_after _ _ _) (mu_sub_after _ _ _)))).
  assert (hX : mm_sub (length Lp + L) X i (A ++ F ++ C ++ Lp ++ X))
    by exact (mm_sub_trans (mu_sub_after _ _ _) (mm_sub_trans (mu_sub_after _ _ _)
      (mm_sub_trans (mu_sub_after _ _ _) (mu_sub_after _ _ _)))).
  (** [f] on the first [k] arguments, from the end of the copies. *)
  assert (hfσ : (forall y, mu_rel f v' y
             -> gpaths (mm_step (length A + i) F) (length A + i, σ)
                  (length F + (length A + i), update σ b y))
          * (mm_halts (length A + i) F (length A + i, σ) -> hexists (fun y => mu_rel f v' y))).
  { refine (hf (length A + i) p b (4 + b) (leq_add_l (S b) 3) _
      (leq_trans (leq_trans (leq_succ_r (leq_refl _)) hkp) (leq_trans hmb (leq_add_l b 4))) v' σ
      (fun u hu => hzσ u (leq_trans (leq_add_l b 4) hu)) _).
    - intros [_ l]. exact (lt_irrefl _ (leq_trans l (leq_trans (leq_succ_r (leq_refl _))
        (leq_trans hkp hmb)))).
    - intro q. refine (agA _ (inl _) @ hv (inl q)).
      exact (lt_lt_leq_trans (nat_add_r_strictly_monotone p (is_bounded_fin_to_nat q))
        (leq_trans (leq_succ_r (leq_refl _)) hkp)). }
  (** From [f]'s value to the first round. *)
  assert (pre : forall y, mu_rel f v' y
            -> gpaths (mm_step i (A ++ F ++ C ++ Lp ++ X)) (i, ρ) (L, mu_rec_state b σ 0 n y)).
  { intros y hy.
    set (σ1 := update σ b y).
    assert (hkp' : k + p < b) by exact (lt_lt_leq_trans hkp hmb).
    assert (e1 : σ1 (2 + b) + σ1 (k + p) = n).
    { unfold σ1. rewrite (update_other _ _ b (k + p) _ (fun e => mu_below 0 hkp' e^)),
        (update_other _ _ b (2 + b) _ ltac:(mu_ne)), (hzσ _ (leq_add_l b 2)).
      exact (agA _ (inl hkp) @ hv mu_last). }
    pose proof (mm_copy_run (length F + (length A + i)) (k + p) (2 + b) (4 + b) (5 + b)
      (mu_below 2 hkp') (mu_below 4 hkp') ltac:(mu_ne) (fun e => mu_below 5 hkp' e^) ltac:(mu_ne)
      ltac:(mu_ne) σ1) as runC.
    rewrite e1 in runC.
    refine (gconcat (mm_sub_steps hA _ _ runA) (gconcat (mm_sub_steps hF _ _ (fst hfσ y hy))
      (transport (fun u => gpaths _ _ (L, u)) _ (mm_sub_steps hC _ _ (runC _ _))))).
    - unfold σ1, mu_rec_state. mu_upd; try reflexivity. exact (hzσ _ (leq_add_l b 1)).
    - unfold σ1. rewrite (update_other _ _ b (4 + b) _ ltac:(mu_ne)). exact (hzσ _ (leq_add_l b 4)).
    - unfold σ1. rewrite (update_other _ _ b (5 + b) _ ltac:(mu_ne)). exact (hzσ _ (leq_add_l b 5)). }
  split.
  - intros x hx.
    (** Round after round, to the end of the loop. *)
    assert (loop : forall j y, mu_rec_rel (mu_rel f) (mu_rel g) v' j y -> forall d, j + d = n
              -> gpaths (mm_step i (A ++ F ++ C ++ Lp ++ X)) (i, ρ) (L, mu_rec_state b σ j d y)).
    { induction j as [| j IH]; intros y hy d e.
      - destruct e. exact (pre y hy).
      - destruct hy as [y' [hy' hgy]].
        refine (gconcat (IH y' hy' (S d) (nat_add_succ_r j d @ e)) (mm_sub_steps hL _ _ _)).
        exact (mu_rec_round g Cg hg v' m σ hzσ vlA L j d y' y hgy). }
    pose proof (gconcat (loop n x hx 0 (nat_add_zero_r n))
      (mm_sub_steps hL _ _ (mm_loop_exit _ _ _ _ _ (update_same _ _ _ _)))) as runL.
    assert (eE : length (A ++ F ++ C ++ Lp ++ X) + i = length X + (length Lp + L)).
    { rewrite (mu_app_len i A), (mu_app_len _ F), (mu_app_len _ C), (mu_app_len _ Lp).
      reflexivity. }
    rewrite eE.
    exact (gconcat runL (mm_sub_steps hX _ _ (mu_rec_exit_run k m r (length Lp + L) hr ρ σ hz agA n x))).
  - intro hh.
    pose proof (fst (mm_sub_run_halts hA runA) hh) as h1.
    refine (Trunc_rec _ (snd hfσ (mm_sub_halts hF _ h1))). intros [y0 hy0].
    pose proof (mm_halts_forward _ _ _ _ (pre y0 hy0) hh) as h2.
    (** Round after round, from halting. *)
    assert (loop : forall d j y, mu_rec_rel (mu_rel f) (mu_rel g) v' j y
              -> mm_halts i (A ++ F ++ C ++ Lp ++ X) (L, mu_rec_state b σ j d y)
              -> hexists (fun x => mu_rec_rel (mu_rel f) (mu_rel g) v' (j + d) x)).
    { induction d as [| d IH]; intros j y hy hj.
      - refine (tr (y; _)). rewrite nat_add_zero_r. exact hy.
      - refine (Trunc_rec _ (mu_rec_round_halts g Cg hg v' m σ hzσ vlA L j d y i _ hL hj)).
        intros [y' hgy]. rewrite nat_add_succ_r.
        refine (IH (S j) y' (y; (hy, hgy)) _).
        exact (mm_halts_forward _ _ _ _ (mm_sub_steps hL _ _
          (mu_rec_round g Cg hg v' m σ hzσ vlA L j d y y' hgy)) hj). }
    exact (loop n 0 y0 hy0 h2).
Qed.

(** Addition, recursing on its last argument, compiled. *)
Example mu_compiled_add `{Funext}
  : mu_compiles mu_add
      (mu_rec_code (k := 1) (mu_rec_prj mu_last)
         (mu_comp_code (k := 1) (fun i p r m => mm_read i p r m (S m) ++ mm_incs r 1)
            (fun _ => mu_rec_prj mu_last2)))
  := mu_compiled_rec _ _ _ _
       (fun i p r m hr hn hm => mu_compiled_prj mu_last i p r m hr hn hm)
       (mu_compiled_comp _ _ _ _ (fun i p r m hr hn hm => mu_compiled_succ i p r m hr hn hm)
          (fun _ i p r m hr hn hm => mu_compiled_prj mu_last2 i p r m hr hn hm)).
