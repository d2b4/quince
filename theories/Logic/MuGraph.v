(** The graph of a µ-recursive algorithm is Diophantine. The machine
    of [mu_recognisable] only halts or runs forever, so it recognises
    the domain of an algorithm, not its graph. [mu_graph f] is
    [µ y. |f v - x|]: the distance does not depend on [y], so the search
    stops at [y = 0] when [f v = x] and runs forever otherwise. Its
    domain is the graph of [f] ([mu_graph_halts]), which is therefore
    Diophantine ([mu_graph_diophantine]). The distance is
    [(a - b) + (b - a)], from the truncated predecessor [mu_pred] and
    subtraction [mu_sub], each with its semantics.

    Original, following Larchey-Wendling and Forster, "Hilbert's tenth
    problem in Coq (extended version)", LMCS 18:1 (2022), arXiv
    2003.04604v5, section 10.2, Theorem 10.5, p. 35:26, which states
    only halting; the graph by a search on the distance is written
    here.

    Contents:
    1. Predecessor, subtraction and distance
    2. The graph as a domain

    Layer: Logic.
    Dependencies: Hierarchy FinSets, FinSnoc; Logic MuRecursive,
    Diophantine, DioFinite, MuCompiler; HoTT Basics, Types,
    Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc.
From Quince.Logic Require Import MuRecursive Diophantine DioFinite MuCompiler.

Local Open Scope nat_scope.

(** * 1. Predecessor, subtraction and distance *)

(** The predecessor, by recursion: the step returns the counter. *)
Definition mu_pred : mualg 1 := mu_rec (mu_cst 0) (mu_prj mu_last).

Example mu_eval_pred : mu_eval 5 mu_pred (fun _ => 4) = Some 3 := idpath.

Lemma mu_pred_rel (w : Fin 1 -> nat) (z : nat) : mu_rel mu_pred w z <-> nat_pred (w mu_last) = z.
Proof.
  cbn. generalize (w mu_last). intro n. revert z. induction n as [| n IH]; intro z; cbn.
  - exact (idmap, idmap).
  - split.
    + intros [y [_ e]]. exact e.
    + intro e. exact (nat_pred n; (snd (IH _) idpath, e)).
Qed.

(** Truncated subtraction [a - n], by recursion on [n]: the step takes
    the predecessor of the previous value. *)
Definition mu_sub : mualg 2 := mu_rec (mu_prj mu_last) (mu_comp mu_pred (fun _ => mu_prj mu_last2)).

Example mu_eval_sub : mu_eval 6 mu_sub (fin_snoc (fun _ => 5) 3) = Some 2 := idpath.

Lemma mu_sub_rel (w : Fin 2 -> nat) (z : nat)
  : mu_rel mu_sub w z <-> nat_sub (w mu_last2) (w mu_last) = z.
Proof.
  cbn. generalize (w mu_last). intro n. revert z. induction n as [| n IH]; intro z; cbn.
  - rewrite nat_sub_zero_r. exact (idmap, idmap).
  - rewrite nat_sub_succ_r. split.
    + intros [y [hy [u [hu hp]]]]. refine (_ @ fst (mu_pred_rel u z) hu). apply ap.
      exact (fst (IH y) hy @ hp (inr tt)).
    + intro e. exists (nat_sub (w mu_last2) n).
      exact (snd (IH _) idpath, ((fun _ => nat_sub (w mu_last2) n); (snd (mu_pred_rel _ _) e, fun _ => idpath))).
Qed.

Lemma mu_add_rel (w : Fin 2 -> nat) (z : nat) : mu_rel mu_add w z <-> w mu_last2 + w mu_last = z.
Proof.
  cbn. generalize (w mu_last). intro n. revert z. induction n as [| n IH]; intro z; cbn.
  - rewrite nat_add_zero_r. exact (idmap, idmap).
  - rewrite nat_add_succ_r. split.
    + intros [y [hy [u [hu hp]]]]. refine (_ @ hu). apply ap. exact (fst (IH y) hy @ hp (inr tt)).
    + intro e. exists (w mu_last2 + n).
      exact (snd (IH _) idpath, ((fun _ => w mu_last2 + n); (e, fun _ => idpath))).
Qed.

(** The distance [(a - b) + (b - a)]. *)
Definition mu_dist : mualg 2
  := mu_comp mu_add
       (fin_snoc (fun _ => mu_sub) (mu_comp mu_sub (fin_snoc (fun _ => mu_prj mu_last) (mu_prj mu_last2)))).

Example mu_eval_dist : mu_eval 8 mu_dist (fin_snoc (fun _ => 3) 5) = Some 2 := idpath.

Lemma mu_dist_rel (w : Fin 2 -> nat) (z : nat)
  : mu_rel mu_dist w z
    <-> nat_sub (w mu_last2) (w mu_last) + nat_sub (w mu_last) (w mu_last2) = z.
Proof.
  split.
  - intros [d [hd hp]]. refine (_ @ fst (mu_add_rel d z) hd).
    pose proof (fst (mu_sub_rel _ _) (hp (inl (inr tt)))) as e1.
    destruct (hp (inr tt)) as [u [hu hq]].
    pose proof (fst (mu_sub_rel _ _) hu) as e2.
    rewrite <- (hq (inl (inr tt))), <- (hq (inr tt)) in e2.
    exact (ap011 nat_add e1 e2).
  - intro e.
    exists (fin_snoc (fun _ => nat_sub (w mu_last2) (w mu_last)) (nat_sub (w mu_last) (w mu_last2))).
    split.
    + exact (snd (mu_add_rel _ _) e).
    + intros [[[] | []] | []].
      * exact (snd (mu_sub_rel _ _) idpath).
      * exists (fin_snoc (fun _ => w mu_last) (w mu_last2)). split.
        -- exact (snd (mu_sub_rel _ _) idpath).
        -- intros [[[] | []] | []]; reflexivity.
Qed.

Lemma mu_add_zero_l {x y : nat} (e : x + y = 0) : x = 0.
Proof.
  destruct x as [| x]; [reflexivity | exact (Empty_rec (neq_nat_zero_succ _ e^))].
Qed.

(** Distance [0] means equal. *)
Lemma mu_dist_zero {a b : nat} (e : nat_sub a b + nat_sub b a = 0) : a = b.
Proof.
  apply leq_antisym; apply (equiv_nat_sub_leq^-1).
  - exact (mu_add_zero_l e).
  - rewrite nat_add_comm in e. exact (mu_add_zero_l e).
Qed.

(** * 2. The graph as a domain *)

(** [µ y. |f v - x|], with arguments [v] and then [x]. *)
Definition mu_graph {k : nat} (f : mualg k) : mualg (S k)
  := mu_min (mu_comp mu_dist
       (fin_snoc (fun _ => mu_comp f (fun j => mu_prj (k := S (S k)) (inl (inl j)))) (mu_prj mu_last2))).

(** [S 2 = 3], so the search stops; [S 2 <> 4], so it runs on. *)
Example mu_eval_graph
  : (mu_eval 10 (mu_graph mu_succ) (fin_snoc (fun _ => 2) 3),
     mu_eval 20 (mu_graph mu_succ) (fin_snoc (fun _ => 2) 4)) = (Some 0, None)
  := idpath.

(** [mu_graph f] returns a value exactly on the graph of [f]. *)
Theorem mu_graph_halts `{Funext} {k : nat} (f : mualg k) (w : Fin (S k) -> nat)
  : hexists (fun y => mu_rel (mu_graph f) w y) <-> merely (mu_rel f (fun j => w (inl j)) (w mu_last)).
Proof.
  split.
  - apply Trunc_functor. intros [y [[d [hd hp]] _]].
    pose proof (mu_dist_zero (fst (mu_dist_rel d 0) hd)) as e.
    destruct (hp (inl (inr tt))) as [u [hu hq]].
    refine (transport (fun u => mu_rel f u _) (path_forall _ _ (fun j => (hq j)^)) _).
    exact (transport (mu_rel f u) (e @ (hp (inr tt))^) hu).
  - apply Trunc_functor. intro h. exists 0. split.
    + exists (fun _ => w mu_last). split.
      * apply (snd (mu_dist_rel _ _)). rewrite nat_sub_cancel. reflexivity.
      * intros [[[] | []] | []].
        -- exact ((fun j => w (inl j)); (h, fun _ => idpath)).
        -- reflexivity.
    + intros y l. destruct (not_lt_zero_r y l).
Qed.

(** The graph of a µ-recursive algorithm is Diophantine. *)
Theorem mu_graph_diophantine `{Funext} {k : nat} (f : mualg k)
  : IsDiophantine (fun w : Fin (S k) -> nat => merely (mu_rel f (fun j => w (inl j)) (w mu_last))).
Proof.
  exact (isdiophantine_equiv (fun w => iff_inverse (mu_graph_halts f w))
           (mu_dom_diophantine (mu_graph f))).
Defined. (* data: the equation *)
