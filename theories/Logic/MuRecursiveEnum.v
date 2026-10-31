(** Enumerating µ-recursive algorithms. A code in [nat] decodes, at
    each depth and arity, to at most one algorithm, and every algorithm
    is reached at some depth by some code ([mudec_hits]); pairing the
    depth with the code gives one enumeration [muenum] of the
    algorithms of each arity ([muenum_hits]). The decoder reads codes
    as [FormEnum]'s decoders of formulas do.

    So the interpreter [mu_Theta] of Definition 31 is indexed by
    numbers: code [c] runs the unary algorithm it decodes to, and
    returns nothing when it decodes to none. It is deterministic, and
    Definition 31 as stated ([EPF_mu_nat]) is equivalent to [EPF_mu],
    with algorithms as codes ([EPF_mu_nat_iff]). Either gives the
    hypothesis [EPF] of [Undecidability] ([epf_of_epf_mu]).

    Original, following Kirst and Peters, "Gödel's theorem without
    tears: essential incompleteness in synthetic computability", CSL
    2023, LIPIcs 252, Definition 31, p. 30:12, which takes a
    step-indexed interpreter [Θµ : ℕ → (ℕ ⇀ ℕ)] and leaves its encoding
    of algorithms to Larchey-Wendling and Forster. The encoding here is
    written fresh.

    Contents:
    1. Decoding algorithms
    2. Every algorithm is reached
    3. The interpreter indexed by numbers

    Layer: Logic.
    Dependencies: Logic MuRecursiveEval, MuRecursive, FormEnum,
    Undecidability, SyntheticComputability; Combinatorics Maybe,
    NatDouble; Hierarchy FinSets, FinSnoc, DiagonalSum; HoTT Basics,
    Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets FinSnoc DiagonalSum.
From Quince.Combinatorics Require Import Maybe NatDouble.
From Quince.Logic Require Import SyntheticComputability Undecidability FormEnum
  MuRecursive MuRecursiveEval.

Local Open Scope nat_scope.

(** * 1. Decoding algorithms *)

(** A node with tag [a] and arguments [b] at arity [k], its children
    decoded by [e]: [0] a constant, [1] zero, [2] the successor, [3] a
    projection, [4] a composition (the inner arity, then the outer
    algorithm and the vector of inner ones), [5] primitive recursion,
    [6] minimisation. A tag at the wrong arity decodes to nothing. *)
Definition mudec_node (e : forall k, nat -> maybe (mualg k)) (k a b : nat)
  : maybe (mualg k)
  := match a with
     | 0 => match k return maybe (mualg k) with
            | O => just (mu_cst b)
            | S _ => nothing
            end
     | 1 => match k return maybe (mualg k) with
            | 1 => just mu_zero
            | _ => nothing
            end
     | 2 => match k return maybe (mualg k) with
            | 1 => just mu_succ
            | _ => nothing
            end
     | 3 => flatmap (fun p => just (mu_prj p)) (fin_dec k b)
     | 4 =>
         let j := fst (diag_pair b) in
         let b := snd (diag_pair b) in
         flatmap (fun f => flatmap (fun g => just (mu_comp f g))
                                   (vec_dec (e k) j (snd (diag_pair b))))
                 (e j (fst (diag_pair b)))
     | 5 => match k return maybe (mualg k) with
            | O => nothing
            | S k =>
                flatmap (fun f => flatmap (fun g => just (mu_rec f g))
                                          (e (S (S k)) (snd (diag_pair b))))
                        (e k (fst (diag_pair b)))
            end
     | 6 => flatmap (fun f => just (mu_min f)) (e (S k) b)
     | _ => nothing
     end.

(** At depth [S d], an even code is a code of depth [d]; an odd code
    is a node, its children read at depth [d]. *)
Fixpoint mudec (d : nat) (k : nat) (c : nat) : maybe (mualg k)
  := match d with
     | O => nothing
     | S d =>
         match nat_split c with
         | inl c => mudec d k c
         | inr c => mudec_node (mudec d) k (fst (diag_pair c)) (snd (diag_pair c))
         end
     end.

Definition muenum (k : nat) (c : nat) : maybe (mualg k)
  := mudec (fst (diag_pair c)) k (snd (diag_pair c)).

(** The successor is node [2] with no arguments, the code
    [node_code 2 0 = 11] at depth 1. *)
Example mudec_succ : mudec 1 1 11 = just mu_succ := idpath.

Example muenum_succ : muenum 1 (pair_code 1 11) = just mu_succ := idpath.

(** * 2. Every algorithm is reached *)

Lemma mudec_at_node (d k a b : nat)
  : mudec (S d) k (node_code a b) = mudec_node (mudec d) k a b.
Proof.
  unfold node_code. cbn [mudec]. rewrite (snd (nat_split_double _)).
  unfold pair_code. rewrite (diag_pair_surjective a b). reflexivity.
Qed.

Lemma mudec_lift (e : nat) {d k : nat} {f : mualg k} (h : {c : nat & mudec d k c = just f})
  : {c : nat & mudec (e + d) k c = just f}.
Proof.
  induction e as [|e IH].
  - exact h.
  - destruct IH as [c p]. exists (nat_double c).
    change (mudec (S (e + d)) k (nat_double c) = just f). cbn [mudec].
    rewrite (fst (nat_split_double c)). exact p.
Defined. (* data: the code is the result *)

(** Two algorithms reached at some depths are reached at a common one. *)
Lemma mudec_common {k k' : nat} {f : mualg k} {g : mualg k'}
  (h1 : merely {d : nat & {c : nat & mudec d k c = just f}})
  (h2 : merely {d : nat & {c : nat & mudec d k' c = just g}})
  : merely {d : nat & ({c : nat & mudec d k c = just f}
                       * {c : nat & mudec d k' c = just g})%type}.
Proof.
  strip_truncations. destruct h1 as [d1 p1], h2 as [d2 p2]. apply tr.
  exists (d2 + d1). split.
  - exact (mudec_lift d2 p1).
  - exact (transport (fun d => {c : nat & mudec d k' c = just g}) (nat_add_comm _ _)
             (mudec_lift d1 p2)).
Qed.

Section Hits.

  Context `{Funext}.

  Lemma mudec_hits {k : nat} (f : mualg k)
    : merely {d : nat & {c : nat & mudec d k c = just f}}.
  Proof.
    induction f as [n | | | k p | k i f IHf g IHg | k f IHf g IHg | k f IH].
    - exact (tr (1; (node_code 0 n; mudec_at_node 0 0 0 n))).
    - exact (tr (1; (node_code 1 0; mudec_at_node 0 1 1 0))).
    - exact (tr (1; (node_code 2 0; mudec_at_node 0 1 2 0))).
    - destruct (fin_dec_hits k p) as [c pc]. apply tr.
      exists 1, (node_code 3 c). rewrite mudec_at_node. cbn. rewrite pc. reflexivity.
    - pose proof (fin_common_depth k (fun d p => {c : nat & mudec d i c = just (g p)})
                    (fun d e p => mudec_lift e) IHg) as hg.
      strip_truncations. destruct hg as [dg hg], IHf as [df hf].
      pose proof (vec_dec_hits (fun c => mudec (df + dg) i c) k g
                    (fun p => tr (mudec_lift df (hg p)))) as hv.
      strip_truncations. destruct hv as [cg pg].
      destruct (transport (fun d => {c : nat & mudec d k c = just f}) (nat_add_comm dg df)
                  (mudec_lift dg hf)) as [cf pf].
      apply tr. exists (S (df + dg)), (node_code 4 (pair_code k (pair_code cf cg))).
      rewrite mudec_at_node. cbn [mudec_node]. unfold pair_code.
      rewrite (diag_pair_surjective k (cf + tri (cf + cg))). cbn.
      rewrite (diag_pair_surjective cf cg). cbn. rewrite pf. cbn. rewrite pg. reflexivity.
    - pose proof (mudec_common IHf IHg) as h. strip_truncations.
      destruct h as [d [[cf pf] [cg pg]]].
      apply tr. exists (S d), (node_code 5 (pair_code cf cg)).
      rewrite mudec_at_node. cbn [mudec_node]. unfold pair_code.
      rewrite (diag_pair_surjective cf cg). cbn. rewrite pf. cbn. rewrite pg. reflexivity.
    - strip_truncations. destruct IH as [d [c p]]. apply tr.
      exists (S d), (node_code 6 c). rewrite mudec_at_node. cbn. rewrite p. reflexivity.
  Qed.

  Theorem muenum_hits {k : nat} (f : mualg k) : Hits (muenum k) f.
  Proof.
    pose proof (mudec_hits f) as h. strip_truncations. destruct h as [d [c p]].
    apply tr. exists (pair_code d c). unfold muenum, pair_code.
    rewrite (diag_pair_surjective d c). exact p.
  Qed.

End Hits.

(** * 3. The interpreter indexed by numbers *)

(** [Θµ c]: the unary algorithm that [c] decodes to, or nothing. *)
Definition mu_Theta (c : nat) : pfun nat nat
  := match muenum 1 c with
     | inl f => mu_theta f
     | inr _ => fun _ _ => None
     end.

Example mu_Theta_succ : mu_Theta (pair_code 1 11) 3 1 = Some 4 := idpath.

(** A unary algorithm that returns nothing: the least [y] with
    [S y = 0]. *)
Definition mu_loop : mualg 1 := mu_min (mu_comp mu_succ (fun _ => mu_prj mu_last)).

Example mu_loop_none : mu_eval 5 mu_loop (fun _ => 0) = None := idpath.

Section Theta.

  Context `{Funext}.

  Lemma mu_Theta_det (c : nat) : pf_deterministic (mu_Theta c).
  Proof.
    unfold mu_Theta. destruct (muenum 1 c) as [f | _].
    - exact (mu_theta_det f).
    - intros x n n' y y' e. destruct (none_ne_some e).
  Qed.

  Lemma mu_loop_returns (x y : nat) : pf_returns (mu_theta mu_loop) x y -> Empty.
  Proof.
    intro r. pose proof (fst (mu_theta_returns mu_loop x y) r) as h. strip_truncations.
    destruct h as [[w [e _]] _]. exact (neq_nat_zero_succ _ e^).
  Qed.

  (** Definition 31 as stated, with numbers as codes. A hypothesis,
      never an axiom. *)
  Definition EPF_mu_nat : Type
    := forall f : pfun nat nat, pf_deterministic f ->
       hexists (fun c : nat =>
         forall x y, pf_returns (mu_Theta c) x y <-> pf_returns f x y).

  Theorem EPF_mu_nat_iff : EPF_mu_nat <-> EPF_mu.
  Proof.
    split.
    - intros h f hf. pose proof (h f hf) as hc. strip_truncations. destruct hc as [c hc].
      unfold mu_Theta in hc. destruct (muenum 1 c) as [g | _].
      + exact (tr (g; hc)).
      + apply tr. exists mu_loop. intros x y. split.
        * intro r. destruct (mu_loop_returns x y r).
        * intro r. pose proof (snd (hc x y) r) as r'. strip_truncations.
          destruct r' as [n e]. destruct (none_ne_some e).
    - intros h f hf. pose proof (h f hf) as hg. strip_truncations. destruct hg as [g hg].
      pose proof (muenum_hits g) as hc. strip_truncations. destruct hc as [c pc].
      apply tr. exists c. unfold mu_Theta. rewrite pc. exact hg.
  Qed.

  (** [EPF] from [EPF_mu], with [mu_Theta] as its enumeration. *)
  Definition epf_of_epf_mu (h : EPF_mu) : EPF
    := Build_EPF mu_Theta mu_Theta_det (snd EPF_mu_nat_iff h).

End Theta.
