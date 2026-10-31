(** The step-indexed evaluator of µ-recursive algorithms agrees with
    their relational semantics ([MuRecursive]): more fuel never changes
    a result ([mu_eval_mono]), every result is related
    ([mu_eval_sound]), and every related value is reached with enough
    fuel ([mu_eval_complete]). So the relational semantics is
    functional ([mu_rel_functional]), and a unary algorithm is a
    deterministic partial function ([mu_theta], [mu_theta_det]) that
    returns exactly its related values ([mu_theta_returns]).
    [EPF_mu] is Church's thesis for these partial functions, with
    algorithms as codes.

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, Definition 31, p. 30:12, and Larchey-Wendling and
    Forster, "Hilbert's Tenth Problem in Coq (Extended Version)", arXiv
    2003.04604v5, Figure 2, p. 35:24. Kirst and Peters index their
    interpreter by numbers; here it is indexed by algorithms, and their
    enumeration is a later row.

    Contents:
    1. More fuel, the same result
    2. Soundness and completeness
    3. Unary algorithms as partial functions

    Layer: Logic.
    Dependencies: MuRecursiveSteps, MuRecursive, SyntheticComputability;
    Hierarchy FinSets, FinSnoc; HoTT Basics, Types, Truncations.Core,
    Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc.
From Quince.Logic Require Import SyntheticComputability MuRecursive MuRecursiveSteps.

Local Open Scope nat_scope.

(** * 1. More fuel, the same result *)

Section Fuel.

  Context `{Funext}.

  Lemma mu_eval_mono (c : nat)
    : forall c' (k : nat) (f : mualg k) (v : Fin k -> nat) (x : nat),
      c <= c' -> mu_eval c f v = Some x -> mu_eval c' f v = Some x.
  Proof.
    induction c as [|c IH]; intros c' k f v x l e; [destruct (none_ne_some e)|].
    destruct c' as [|c']; [destruct (not_lt_zero_r _ l)|].
    pose proof (leq_pred' l) as l'.
    revert e; destruct f as [n| | |k p|k i f g|k f g|k f]; cbn; try exact idmap.
    - recall (mu_seq (fun p => mu_eval c (g p) v)) as ov eqn:E. rewrite E.
      destruct ov as [w|]; intro e; [|destruct (none_ne_some e)].
      rewrite (mu_seq_all _ w
                 (fun p => IH c' _ (g p) v (w p) l' (mu_seq_some _ w E p))).
      exact (IH c' _ f w x l' e).
    - exact (mu_rec_eval_mono _ _ _ _ (fun v' x' => IH c' _ f v' x' l')
               (fun v' x' => IH c' _ g v' x' l') _ _ _).
    - exact (mu_search_mono _ _ (fun y z => IH c' _ f (fin_snoc v y) z l') c 0 c' x l').
  Qed.

  (** Two runs that both return agree. *)
  Lemma mu_eval_det {k : nat} (f : mualg k) (v : Fin k -> nat) (c c' x x' : nat)
    (e : mu_eval c f v = Some x) (e' : mu_eval c' f v = Some x') : x = x'.
  Proof.
    apply some_inj.
    exact ((mu_eval_mono c _ _ f v x (leq_nat_max_l c c') e)^
           @ mu_eval_mono c' _ _ f v x' (leq_nat_max_r c c') e').
  Qed.

  (** * 2. Soundness and completeness *)

  Theorem mu_eval_sound (c : nat)
    : forall (k : nat) (f : mualg k) (v : Fin k -> nat) (x : nat),
      mu_eval c f v = Some x -> mu_rel f v x.
  Proof.
    induction c as [|c IH]; intros k f v x e; [destruct (none_ne_some e)|].
    revert e; destruct f as [n| | |k p|k i f g|k f g|k f]; cbn;
      try exact some_inj.
    - recall (mu_seq (fun p => mu_eval c (g p) v)) as ov eqn:E. rewrite E.
      destruct ov as [w|]; intro e; [|destruct (none_ne_some e)].
      exact (w; (IH _ f w x e, fun p => IH _ (g p) v (w p) (mu_seq_some _ w E p))).
    - exact (mu_rec_eval_sound _ _ _ _ (IH _ f) (IH _ g) _ _ _).
    - intro e. destruct (mu_search_sound _ c 0 x e) as [[_ h0] hlt]. split.
      + exact (IH _ f _ _ h0).
      + intros y l. destruct (hlt y (leq_zero_l y) l) as [z hz].
        exact (z; IH _ f _ _ hz).
  Qed.

  Theorem mu_eval_complete (k : nat) (f : mualg k)
    : forall (v : Fin k -> nat) (x : nat), mu_rel f v x -> {c : nat & mu_eval c f v = Some x}.
  Proof.
    induction f as [n| | |k p|k i f IHf g IHg|k f IHf g IHg|k f IHf];
      intros v x r; cbn in r.
    - exact (1; ap Some r).
    - exact (1; ap Some r).
    - exact (1; ap Some r).
    - exact (1; ap Some r).
    - destruct r as [w [rf rg]]. destruct (IHf w x rf) as [cf ef].
      destruct (mu_fuel_bound (fun p => (IHg p v (w p) (rg p)).1)) as [C hC].
      exists (S (nat_max cf C)). cbn.
      rewrite (mu_seq_all _ w (fun p => mu_eval_mono _ _ _ (g p) v (w p)
                 (leq_trans (hC p) (leq_nat_max_r _ _)) (IHg p v (w p) (rg p)).2)).
      exact (mu_eval_mono _ _ _ f w x (leq_nat_max_l _ _) ef).
    - assert (hr : forall v' n x', mu_rec_rel (mu_rel f) (mu_rel g) v' n x'
                   -> {c : nat & mu_rec_eval (mu_eval c f) (mu_eval c g) v' n = Some x'}).
      { intros v' n; induction n as [|n IHn]; intros x' r'; [exact (IHf v' x' r')|].
        destruct r' as [y [ry rg]].
        destruct (IHn y ry) as [c1 e1]. destruct (IHg _ x' rg) as [c2 e2].
        exists (nat_max c1 c2). cbn.
        rewrite (mu_rec_eval_mono _ _ _ _
                   (fun v'' x'' => mu_eval_mono c1 _ _ f v'' x'' (leq_nat_max_l _ _))
                   (fun v'' x'' => mu_eval_mono c1 _ _ g v'' x'' (leq_nat_max_l _ _))
                   v' n y e1).
        exact (mu_eval_mono c2 _ _ g _ x' (leq_nat_max_r _ _) e2). }
      destruct (hr _ _ _ r) as [c e]. exact (S c; e).
    - destruct r as [r0 rlt]. destruct (IHf _ 0 r0) as [c0 e0].
      destruct (mu_fuel_below x
                  (fun y c => {z : nat & mu_eval c f (fin_snoc v y) = Some (S z)})
                  (fun y c c' l pz => (pz.1; mu_eval_mono c c' _ f _ _ l pz.2))
                  (fun y l => let (z, rz) := rlt y l in
                              let (c, e) := IHf _ _ rz in (c; (z; e))))
        as [C hC].
      pose (C' := nat_max (nat_max c0 C) (S x)).
      exists (S C'). cbn.
      refine (_ @ ap Some (nat_add_zero_r x)).
      apply mu_search_complete.
      + refine (ap (fun y => mu_eval C' f (fin_snoc v y)) (nat_add_zero_r x) @ _).
        exact (mu_eval_mono c0 C' _ f _ 0
                 (leq_trans (leq_nat_max_l _ _) (leq_nat_max_l _ _)) e0).
      + intros y l. destruct (hC y l) as [z hz]. exists z.
        refine (ap (fun y => mu_eval C' f (fin_snoc v y)) (nat_add_zero_r y) @ _).
        exact (mu_eval_mono C C' _ f _ _
                 (leq_trans (leq_nat_max_r _ _) (leq_nat_max_l _ _)) hz).
      + exact (leq_nat_max_r _ _).
  Qed.

  (** The relational semantics is functional. *)
  Theorem mu_rel_functional {k : nat} (f : mualg k) (v : Fin k -> nat) (x x' : nat)
    (r : mu_rel f v x) (r' : mu_rel f v x') : x = x'.
  Proof.
    destruct (mu_eval_complete k f v x r) as [c e].
    destruct (mu_eval_complete k f v x' r') as [c' e'].
    exact (mu_eval_det f v c c' x x' e e').
  Qed.

  (** * 3. Unary algorithms as partial functions *)

  Definition mu_theta (f : mualg 1) : pfun nat nat
    := fun x c => mu_eval c f (fun _ => x).

  Lemma mu_theta_det (f : mualg 1) : pf_deterministic (mu_theta f).
  Proof.
    intros x c c' y y'. exact (mu_eval_det f _ c c' y y').
  Qed.

  Theorem mu_theta_returns (f : mualg 1) (x y : nat)
    : pf_returns (mu_theta f) x y <-> merely (mu_rel f (fun _ => x) y).
  Proof.
    split.
    - apply Trunc_functor. intros [c e]. exact (mu_eval_sound c _ f _ y e).
    - apply Trunc_functor. exact (mu_eval_complete _ f _ y).
  Qed.

  (** Definition 31, with algorithms as codes: every deterministic
      partial function on [nat] is computed by a µ-recursive
      algorithm. A hypothesis, never an axiom. *)
  Definition EPF_mu : Type
    := forall f : pfun nat nat, pf_deterministic f ->
       hexists (fun g : mualg 1 =>
         forall x y, pf_returns (mu_theta g) x y <-> pf_returns f x y).

End Fuel.

(** Doubling, as [x + x]. *)
Definition mu_double : mualg 1 := mu_comp mu_add (fun _ => mu_prj mu_last).

Example mu_theta_double : mu_theta mu_double 3 6 = Some 6 := idpath.
