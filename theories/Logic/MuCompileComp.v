(** Compiling the composition of µ-recursive algorithms to Minsky
    machines. [mu_compiles f C] says that the code family [C] properly
    compiles [f] (Definition 10.3, [mu_compiled]) at every label and
    every choice of registers that meets the constraints of Theorem
    10.4. Given such families for [f : mualg k] and for each
    [g q : mualg n], [mu_comp_code] runs each [g q] with its result in
    the spare register [fin_to_nat q + m] and spare registers from
    [k + m], then [f] with its arguments from [m], and then clears the
    registers [m] to [k + m - 1]; [mu_compiled_comp] says that the
    result compiles [mu_comp f g]. Completeness goes piece by piece:
    from halting of the whole machine, each [g q] returns some value,
    so its code runs to its end by soundness, and halting passes to
    the next piece; then [f] returns some value.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 10.2, Definition 10.3, p. 35:26, with the
    constraints of Theorem 10.4 there; the paper defers the compiler
    to Forster and Larchey-Wendling, CPP 2019, which was not read, so
    the code and its proofs are written here.

    Contents:
    1. Compiling under the constraints of Theorem 10.4
    2. Clearing a block of registers
    3. The arguments
    4. Composition

    Layer: Logic.
    Dependencies: Hierarchy List, ListLength, Update, FinSets, FinNat,
    FinSnoc; Combinatorics GraphPaths; Logic Minsky, MinskySubcode,
    MinskyGadgets, MuRecursive, MuCompile; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import List ListLength Update FinSets FinNat FinSnoc.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.Logic Require Import Minsky MinskySubcode MinskyGadgets MuRecursive MuCompile.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Compiling under the constraints of Theorem 10.4 *)

(** [C i p r m] at label [i] properly compiles [f], with arguments
    from [p], result in [r] and spare registers from [m], whenever
    [r] lies below [m] and outside the arguments, and the arguments lie
    below [m]. *)
Definition mu_compiles {k : nat} (f : mualg k) (C : nat -> nat -> nat -> nat -> list mm_instr)
  : Type
  := forall i p r m, r < m -> ~ ((p <= r) * (r < k + p)) -> k + p <= m
     -> mu_compiled f i p r m (C i p r m).

Example mu_compiles_zero `{Funext} : mu_compiles mu_zero (fun i _ r m => mm_clear i r m)
  := fun i p r m hr _ _ => mu_compiled_zero i p r m hr.

(** * 2. Clearing a block of registers *)

(** At [i], clear the registers [a] to [k + a - 1], from the top,
    jumping through the zero register [z]. *)
Fixpoint mm_clears (i a k z : nat) : list mm_instr
  := match k with
     | 0 => nil
     | S k => mm_clear i (k + a) z ++ mm_clears (2 + i) a k z
     end.

Example mm_clears_example
  : mm_clears 0 3 2 5 = mm_dec 4 2 :: mm_dec 5 0 :: mm_dec 3 4 :: mm_dec 5 2 :: nil
  := idpath.

Lemma mm_clears_run `{Funext} (a z k : nat)
  : forall (i : nat) (σ : nat -> nat), (z < a) + (k + a <= z) -> σ z = 0 ->
    {τ : nat -> nat & (gpaths (mm_step i (mm_clears i a k z)) (i, σ)
                         ((length (mm_clears i a k z) + i)%nat, τ)
                       * (forall u, (u < a) + (k + a <= u) -> τ u = σ u)
                       * (forall u, a <= u -> u < k + a -> τ u = 0))%type}.
Proof.
  induction k as [| k IH]; intros i σ hz' hz.
  - exists σ. refine (gnil _, fun _ _ => idpath, _).
    intros u h1 h2. destruct (lt_irrefl _ (lt_lt_leq_trans h2 h1)).
  - assert (nz : z <> k + a).
    { intro e. destruct e^. destruct hz' as [l | l].
      - exact (lt_irrefl _ (lt_lt_leq_trans l (leq_add_l a k))).
      - exact (lt_irrefl _ l). }
    set (σ1 := update σ (k + a) 0).
    assert (hz1 : σ1 z = 0).
    { unfold σ1. rewrite (update_other _ σ (k + a) z 0 (fun e => nz e^)). exact hz. }
    assert (hz1' : (z < a) + (k + a <= z)).
    { destruct hz' as [l | l]; [exact (inl l) | exact (inr (leq_trans (leq_succ_r (leq_refl _)) l))]. }
    destruct (IH (2 + i) σ1 hz1' hz1) as [τ [[run ag] zr]].
    exists τ. refine (mm_app_run (mm_clear_run i (k + a) z nz σ hz) run, _, _).
    + intros u hu.
      assert (hu' : (u < a) + (k + a <= u)).
      { destruct hu as [l | l]; [exact (inl l) | exact (inr (leq_trans (leq_succ_r (leq_refl _)) l))]. }
      rewrite (ag u hu'). refine (update_other _ σ (k + a) u 0 _).
      intro e. destruct e. destruct hu as [l | l].
      * exact (lt_irrefl _ (lt_lt_leq_trans l (leq_add_l a k))).
      * exact (lt_irrefl _ l).
    + intros u h1 h2. destruct (leq_dichotomy (k + a) u) as [l | l].
      * rewrite (leq_antisym (leq_pred' h2) l).
        rewrite (ag (k + a) (inr (leq_refl _))). exact (update_same _ σ (k + a) 0).
      * exact (zr u h1 l).
Qed.

(** * 3. The arguments *)

(** At [i], run [C q] for each [q] in turn, with arguments from [p],
    result in [fin_to_nat q + m] and spare registers from [s]. *)
Fixpoint mu_args_code (k : nat)
  : (Fin k -> nat -> nat -> nat -> nat -> list mm_instr) -> nat -> nat -> nat -> nat
    -> list mm_instr
  := match k with
     | 0 => fun _ _ _ _ _ => nil
     | S k => fun C i p m s =>
         mu_args_code k (fun q => C (inl q)) i p m s
         ++ C (inr tt) (length (mu_args_code k (fun q => C (inl q)) i p m s) + i) p (k + m) s
     end.

Example mu_args_code_example
  : mu_args_code 2 (fun _ i _ r _ => mm_clear i r 9) 0 0 5 7
    = mm_dec 5 2 :: mm_dec 9 0 :: mm_dec 6 4 :: mm_dec 9 2 :: nil
  := idpath.

(** The last argument's code, run from a state that agrees with [ρ]
    below [m] and from [k + m] on. *)
Lemma mu_args_last {n : nat} (g : mualg n) (C : nat -> nat -> nat -> nat -> list mm_instr)
  (hC : mu_compiles g C) (v : Fin n -> nat) (j p m s k : nat) (hm : n + p <= m)
  (hs : S k + m <= s) (ρ σ : nat -> nat) (hz : forall u, m <= u -> ρ u = 0)
  (hv : forall q, ρ (fin_to_nat q + p) = v q)
  (ag : forall u, (u < m) + (k + m <= u) -> σ u = ρ u)
  : (forall x, mu_rel g v x
       -> gpaths (mm_step j (C j p (k + m) s)) (j, σ)
            (length (C j p (k + m) s) + j, update σ (k + m) x))
    * (mm_halts j (C j p (k + m) s) (j, σ) -> hexists (fun x => mu_rel g v x)).
Proof.
  assert (hks : k + m <= s) by exact (leq_trans (leq_succ_r (leq_refl _)) hs).
  assert (hmk : m <= k + m) by exact (leq_add_l m k).
  refine (hC j p (k + m) s hs _ (leq_trans hm (leq_trans hmk hks)) v σ _ _).
  - intros [_ l]. exact (lt_irrefl _ (lt_lt_leq_trans l (leq_trans hm hmk))).
  - intros u hu. rewrite (ag u (inr (leq_trans hks hu))).
    exact (hz u (leq_trans hmk (leq_trans hks hu))).
  - intro q. rewrite (ag _ (inl (lt_lt_leq_trans
      (nat_add_r_strictly_monotone p (is_bounded_fin_to_nat q)) hm))).
    exact (hv q).
Qed.

(** Soundness: when each [g q] returns [w q], the code runs to its
    end, with [w q] in [fin_to_nat q + m] and every register below [m]
    or from [k + m] on as it was. *)
Lemma mu_args_run `{Funext} {n : nat} (v : Fin n -> nat) (p m s : nat) (hm : n + p <= m)
  (ρ : nat -> nat) (hz : forall u, m <= u -> ρ u = 0)
  (hv : forall q, ρ (fin_to_nat q + p) = v q) (k : nat) (hs : k + m <= s)
  : forall (g : Fin k -> mualg n) (C : Fin k -> nat -> nat -> nat -> nat -> list mm_instr)
      (hC : forall q, mu_compiles (g q) (C q)) (i : nat) (w : Fin k -> nat)
      (hw : forall q, mu_rel (g q) v (w q)),
    {σ : nat -> nat & (gpaths (mm_step i (mu_args_code k C i p m s)) (i, ρ)
                         ((length (mu_args_code k C i p m s) + i)%nat, σ)
                       * (forall u, (u < m) + (k + m <= u) -> σ u = ρ u)
                       * (forall q, σ (fin_to_nat q + m)%nat = w q))%type}.
Proof.
  induction k as [| k IH]; intros g C hC i w hw.
  - exists ρ. refine (gnil _, fun _ _ => idpath, _). intros [].
  - destruct (IH (leq_trans (leq_succ_r (leq_refl _)) hs) (fun q => g (inl q))
      (fun q => C (inl q)) (fun q => hC (inl q)) i (fun q => w (inl q)) (fun q => hw (inl q)))
      as [σ [[run ag] vl]].
    exists (update σ (k + m) (w (inr tt))).
    refine (mm_app_run run (fst (mu_args_last (g (inr tt)) (C (inr tt)) (hC (inr tt)) v _ p m s k
      hm hs ρ σ hz hv ag) _ (hw (inr tt))), _, _).
    + intros u hu.
      assert (hu' : (u < m) + (k + m <= u)).
      { destruct hu as [l | l]; [exact (inl l) | exact (inr (leq_trans (leq_succ_r (leq_refl _)) l))]. }
      rewrite <- (ag u hu'). refine (update_other _ σ (k + m) u _ _).
      intro e. destruct e. destruct hu as [l | l].
      * exact (lt_irrefl _ (lt_lt_leq_trans l (leq_add_l m k))).
      * exact (lt_irrefl _ l).
    + intros [q | []].
      * cbn [fin_to_nat]. rewrite (update_other _ σ (k + m) _ _); [exact (vl q) |].
        intro e. apply (lt_irrefl (k + m)).
        refine (transport (fun t => t < k + m) e^ _).
        exact (nat_add_r_strictly_monotone m (is_bounded_fin_to_nat q)).
      * exact (update_same _ σ (k + m) _).
Qed.

(** Completeness: when a machine with the code inside it halts from
    its first label, each [g q] returns some value. *)
Lemma mu_args_halts `{Funext} {n : nat} (v : Fin n -> nat) (p m s : nat) (hm : n + p <= m)
  (ρ : nat -> nat) (hz : forall u, m <= u -> ρ u = 0)
  (hv : forall q, ρ (fin_to_nat q + p) = v q) (k : nat) (hs : k + m <= s)
  : forall (g : Fin k -> mualg n) (C : Fin k -> nat -> nat -> nat -> nat -> list mm_instr)
      (hC : forall q, mu_compiles (g q) (C q)) (i t : nat) (Q : list mm_instr)
      (hQ : mm_sub i (mu_args_code k C i p m s) t Q) (hh : mm_halts t Q (i, ρ)),
    hexists (fun w : Fin k -> nat => forall q, mu_rel (g q) v (w q)).
Proof.
  induction k as [| k IH]; intros g C hC i t Q hQ hh.
  - refine (tr (Empty_rec; _)). intros [].
  - set (A := mu_args_code k (fun q => C (inl q)) i p m s) in hQ.
    set (G := C (inr tt) (length A + i) p (k + m) s) in hQ.
    assert (hA : mm_sub i A t Q) by exact (mm_sub_trans (mm_sub_app_r i A G) hQ).
    assert (hG : mm_sub (length A + i) G t Q).
    { exact (mm_sub_trans (transport (fun l => mm_sub l G i (A ++ G)) (nat_add_comm i (length A))
        (mm_sub_app_l i A G)) hQ). }
    assert (hks : k + m <= s) by exact (leq_trans (leq_succ_r (leq_refl _)) hs).
    pose proof (IH hks (fun q => g (inl q)) (fun q => C (inl q)) (fun q => hC (inl q)) i t Q hA hh)
      as hw.
    refine (Trunc_rec _ hw). clear hw. intros [w hw].
    destruct (mu_args_run v p m s hm ρ hz hv k hks (fun q => g (inl q)) (fun q => C (inl q))
      (fun q => hC (inl q)) i w hw) as [σ [[run ag] _]].
    pose proof (snd (mu_args_last (g (inr tt)) (C (inr tt)) (hC (inr tt)) v (length A + i) p m s k
      hm hs ρ σ hz hv ag) (mm_sub_halts hG _ (fst (mm_sub_run_halts hA run) hh))) as hy.
    refine (Trunc_rec _ hy). clear hy. intros [y hy].
    refine (tr (fin_snoc w y; _)). intros [q | []]; [exact (hw q) | exact hy].
Qed.

(** * 4. Composition *)

(** At [i], the arguments' code with results from [m] and spare
    registers from [k + m], then [f]'s with arguments from [m], then
    the clearing of [m] to [k + m - 1]. *)
Definition mu_comp_code {k : nat} (Cf : nat -> nat -> nat -> nat -> list mm_instr)
  (Cg : Fin k -> nat -> nat -> nat -> nat -> list mm_instr) (i p r m : nat) : list mm_instr
  := mu_args_code k Cg i p m (k + m)
     ++ Cf (length (mu_args_code k Cg i p m (k + m)) + i) m r (k + m)
     ++ mm_clears (length (Cf (length (mu_args_code k Cg i p m (k + m)) + i) m r (k + m))
                   + (length (mu_args_code k Cg i p m (k + m)) + i)) m k (k + m).

Example mu_comp_code_example
  : mu_comp_code (k := 1) (fun i _ r m => mm_clear i r m) (fun _ i _ r m => mm_clear i r m) 0 0 1 2
    = mm_dec 2 2 :: mm_dec 3 0 :: mm_dec 1 4 :: mm_dec 3 2 :: mm_dec 2 6 :: mm_dec 3 4 :: nil
  := idpath.

Theorem mu_compiled_comp `{Funext} {k n : nat} (f : mualg k) (g : Fin k -> mualg n)
  (Cf : nat -> nat -> nat -> nat -> list mm_instr)
  (Cg : Fin k -> nat -> nat -> nat -> nat -> list mm_instr)
  (hf : mu_compiles f Cf) (hg : forall q, mu_compiles (g q) (Cg q))
  : mu_compiles (mu_comp f g) (mu_comp_code Cf Cg).
Proof.
  intros i p r m hr hn hm v ρ hz hv.
  set (A := mu_args_code k Cg i p m (k + m)).
  set (F := Cf (length A + i) m r (k + m)).
  set (Z := mm_clears (length F + (length A + i)) m k (k + m)).
  change (mu_comp_code Cf Cg i p r m) with (A ++ F ++ Z).
  assert (hmk : m <= k + m) by exact (leq_add_l m k).
  assert (hfσ : forall (w : Fin k -> nat) (σ : nat -> nat),
             (forall u, (u < m) + (k + m <= u) -> σ u = ρ u) -> (forall q, σ (fin_to_nat q + m) = w q)
             -> (forall x, mu_rel f w x
                  -> gpaths (mm_step (length A + i) F) (length A + i, σ)
                       (length F + (length A + i), update σ r x))
                * (mm_halts (length A + i) F (length A + i, σ) -> hexists (fun x => mu_rel f w x))).
  { intros w σ ag vl.
    refine (hf (length A + i) m r (k + m) (lt_lt_leq_trans hr hmk) _ (leq_refl _) w σ _ vl).
    - intros [l _]. exact (lt_irrefl _ (lt_lt_leq_trans hr l)).
    - intros u hu. rewrite (ag u (inr hu)). exact (hz u (leq_trans hmk hu)). }
  split.
  - intros x [w [hx hw]].
    destruct (mu_args_run v p m (k + m) hm ρ hz hv k (leq_refl _) g Cg hg i w hw) as [σ [[runA ag] vl]].
    assert (hz0 : update σ r x (k + m) = 0).
    { rewrite (update_other _ σ r (k + m) x (mu_lt_ne (lt_lt_leq_trans hr hmk))).
      rewrite (ag _ (inr (leq_refl _))). exact (hz _ hmk). }
    destruct (mm_clears_run m (k + m) k (length F + (length A + i)) (update σ r x)
      (inr (leq_refl _)) hz0) as [τ [[runZ agZ] zrZ]].
    refine (transport (fun u => gpaths _ (i, ρ) (_, u)) _
      (mm_app_run runA (mm_app_run (fst (hfσ w σ ag vl) x hx) runZ))).
    apply path_forall. intro u. destruct (leq_dichotomy m u) as [l1 | l1].
    + assert (nru : r <> u) by (intro e; destruct e; exact (lt_irrefl _ (lt_lt_leq_trans hr l1))).
      rewrite (update_other _ ρ r u x nru). destruct (leq_dichotomy (k + m) u) as [l2 | l2].
      * rewrite (agZ u (inr l2)), (update_other _ σ r u x nru). exact (ag u (inr l2)).
      * rewrite (zrZ u l1 l2). exact (hz u l1)^.
    + rewrite (agZ u (inl l1)). destruct (dec_paths r u) as [e | nru].
      * destruct e. rewrite !update_same. reflexivity.
      * rewrite (update_other _ σ r u x nru), (update_other _ ρ r u x nru). exact (ag u (inl l1)).
  - intro hh.
    assert (hA : mm_sub i A i (A ++ F ++ Z)) by exact (mm_sub_app_r i A (F ++ Z)).
    pose proof (mu_args_halts v p m (k + m) hm ρ hz hv k (leq_refl _) g Cg hg i i _ hA hh) as hw.
    refine (Trunc_rec _ hw). clear hw. intros [w hw].
    destruct (mu_args_run v p m (k + m) hm ρ hz hv k (leq_refl _) g Cg hg i w hw) as [σ [[runA ag] vl]].
    assert (hF : mm_sub (length A + i) F i (A ++ F ++ Z)).
    { exact (mm_sub_trans (mm_sub_app_r (length A + i) F Z)
        (transport (fun l => mm_sub l (F ++ Z) i (A ++ F ++ Z)) (nat_add_comm i (length A))
          (mm_sub_app_l i A (F ++ Z)))). }
    refine (Trunc_functor (-1) (fun xh => (xh.1; (w; (xh.2, hw)))) _).
    exact (snd (hfσ w σ ag vl) (mm_sub_halts hF _ (fst (mm_sub_run_halts hA runA) hh))).
Qed.

(** Zero after the first of one argument, compiled by composition. *)
Example mu_compiled_comp_example `{Funext}
  : mu_compiles (mu_comp mu_zero (fun _ : Fin 1 => mu_prj (k := 1) mu_last))
      (mu_comp_code (fun i _ r m => mm_clear i r m)
         (fun _ i p r m => mm_read i (fin_to_nat (mu_last (k := 0)) + p) r m (S m)))
  := mu_compiled_comp _ _ _ _ mu_compiles_zero
       (fun _ i p r m hr hn hm => mu_compiled_prj mu_last i p r m hr hn hm).
