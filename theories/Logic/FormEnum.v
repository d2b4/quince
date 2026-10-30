(** Enumerating terms and formulas. From codes for the function and
    predicate symbols, a code in [nat] decodes, at each depth, to at most
    one term or formula, and every term and formula is reached at some
    depth by some code: [tdec] and [fdec] read a code by [nat_split]
    (one more depth, or a new node) and the Cantor pairing [diag_pair]
    (the node's tag and its arguments). Pairing the depth with the code
    gives one enumeration [fenum] of the formulas at each scope, so
    formulas over a countable signature are countable.

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, p. 6, where formulas over
    an enumerable signature are enumerable and the proof of Lemma 11
    (p. 8) fixes an enumeration of them.

    Contents:
    1. Codes for finite indices and vectors
    2. Terms
    3. Formulas
    4. Countable formulas

    Layer: Logic.
    Dependencies: Logic Syntax; TypeTheory Binding; Combinatorics Maybe,
    NatDouble, Countable; Hierarchy FinSets, DiagonalSum; HoTT Basics,
    Types, Truncations.Core, Truncations.Connectedness, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Truncations.Connectedness
  Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets DiagonalSum.
From Quince.Combinatorics Require Import Maybe NatDouble Countable.
From Quince.TypeTheory Require Import Binding.
From Quince.Logic Require Import Syntax.

Local Open Scope nat_scope.

(** * 1. Codes for finite indices and vectors *)

(** Some code decodes to [x]. *)
Definition Hits {X : Type} (e : nat -> maybe X) (x : X) : Type
  := merely {c : nat & e c = just x}.

(** The code of a pair, decoded by [diag_pair]. *)
Definition pair_code (a b : nat) : nat := a + tri (a + b).

Example pair_code_example : pair_code 1 1 = 4 := idpath.

(** [0] is the last index of [Fin (S k)], [S c] the index [c] of the
    rest. *)
Fixpoint fin_dec (k : nat) (c : nat) : maybe (Fin k)
  := match k with
     | O => nothing
     | S k => match c with
              | O => just (inr tt)
              | S c => flatmap (fun i => just (inl i)) (fin_dec k c)
              end
     end.

Example fin_dec_example : fin_dec 2 1 = just (inl (inr tt)) := idpath.

Lemma fin_dec_hits (k : nat) (i : Fin k) : {c : nat & fin_dec k c = just i}.
Proof.
  induction k as [|k IH].
  - exact (Empty_rec i).
  - destruct i as [i | []].
    + destruct (IH i) as [c p]. exists (S c). cbn. rewrite p. reflexivity.
    + exact (O; idpath).
Defined. (* data: the code is the result *)

(** A vector extended by one last entry. *)
Definition args_snoc {X : Type} {k : nat} (v : Fin k -> X) (x : X) : Fin (S k) -> X
  := fun i => match i with inl i => v i | inr _ => x end.

(** A vector of [k] entries, each decoded by [e]. *)
Fixpoint vec_dec {X : Type} (e : nat -> maybe X) (k : nat) (c : nat) : maybe (Fin k -> X)
  := match k with
     | O => just (fun i => Empty_rec i)
     | S k => flatmap (fun v => flatmap (fun x => just (args_snoc v x)) (e (snd (diag_pair c))))
                      (vec_dec e k (fst (diag_pair c)))
     end.

Example vec_dec_zero {X : Type} (e : nat -> maybe X) (c : nat)
  : vec_dec e 0 c = just (fun i => Empty_rec i)
  := idpath.

Section Vectors.

  Context `{Funext}.

  Lemma vec_dec_hits {X : Type} (e : nat -> maybe X) (k : nat) (v : Fin k -> X)
    (h : forall i, Hits e (v i)) : Hits (vec_dec e k) v.
  Proof.
    induction k as [|k IH].
    - apply tr. exists O. apply (ap just), path_forall. intros [].
    - pose proof (IH (fun i => v (inl i)) (fun i => h (inl i))) as ha.
      pose proof (h (inr tt)) as hb. strip_truncations.
      destruct ha as [a pa], hb as [b pb]. apply tr. exists (pair_code a b).
      cbn. unfold pair_code. rewrite (diag_pair_surjective a b). cbn.
      rewrite pa. cbn. rewrite pb. cbn. apply (ap just), path_forall.
      intros [i | []]; reflexivity.
  Qed.

  (** Witnesses that persist at greater depths have a common depth for
      finitely many indices. *)
  Lemma fin_common_depth (k : nat) (P : nat -> Fin k -> Type)
    (up : forall d e i, P d i -> P (e + d) i) (h : forall i, merely {d : nat & P d i})
    : merely {d : nat & forall i, P d i}.
  Proof.
    induction k as [|k IH].
    - exact (tr (O; fun i => Empty_rec i)).
    - pose proof (IH (fun d i => P d (inl i)) (fun d e i => up d e (inl i))
                    (fun i => h (inl i))) as h1.
      pose proof (h (inr tt)) as h2. strip_truncations.
      destruct h1 as [d1 p1], h2 as [d2 p2]. apply tr. exists (d2 + d1).
      intros [i | []].
      + exact (up _ _ _ (p1 i)).
      + exact (transport (fun d => P d (inr tt)) (nat_add_comm _ _) (up _ _ _ p2)).
  Qed.

End Vectors.

(** * 2. Terms *)

Section Enumerate.

  Context {Sg : FolSig} (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg)).

  (** At depth [S d], an even code is a code of depth [d]; an odd code
      is a variable or a function symbol with its arguments. *)
  Fixpoint tdec (d : nat) {m : nat} (c : nat) : maybe (term Sg m)
    := match d with
       | O => nothing
       | S d =>
           match nat_split c with
           | inl c => tdec d c
           | inr c =>
               match nat_split c with
               | inl x => flatmap (fun i => just (tvar i)) (fin_dec m x)
               | inr c =>
                   flatmap (fun f => flatmap (fun ts => just (top (Sg := term_sig Sg) f ts))
                                       (vec_dec (fun c => tdec d c) (fol_func_arity f)
                                          (snd (diag_pair c))))
                           (fe (fst (diag_pair c)))
               end
           end
       end.

  Example tdec_zero {m : nat} (c : nat) : tdec 0 (m := m) c = nothing := idpath.

  Definition tenum {m : nat} (c : nat) : maybe (term Sg m)
    := tdec (fst (diag_pair c)) (snd (diag_pair c)).

  Example tenum_zero {m : nat} : tenum (m := m) 0 = nothing := idpath.

  Context `{Funext} (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P).

  Lemma tdec_up {d m : nat} {t : term Sg m} (h : {c : nat & tdec d c = just t})
    : {c : nat & tdec (S d) c = just t}.
  Proof.
    destruct h as [c p]. exists (nat_double c). cbn [tdec].
    rewrite (fst (nat_split_double c)). exact p.
  Defined. (* data: the code is the result *)

  Lemma tdec_lift (e : nat) {d m : nat} {t : term Sg m} (h : {c : nat & tdec d c = just t})
    : {c : nat & tdec (e + d) c = just t}.
  Proof.
    induction e as [|e IH].
    - exact h.
    - exact (tdec_up IH).
  Defined. (* data: the code is the result *)

  Lemma tdec_hits {m : nat} (t : term Sg m) : merely {d : nat & {c : nat & tdec d c = just t}}.
  Proof.
    induction t as [m x | m f ts IH].
    - apply tr. destruct (fin_dec_hits m x) as [c p].
      exists 1, (S (nat_double (nat_double c))). cbn [tdec].
      rewrite (snd (nat_split_double _)), (fst (nat_split_double c)), p. reflexivity.
    - pose proof (fin_common_depth _ (fun d i => {c : nat & tdec d c = just (ts i)})
                    (fun d e i => tdec_lift e) IH) as hd.
      pose proof (hfe f) as ha. strip_truncations. destruct hd as [d hd], ha as [a pa].
      pose proof (vec_dec_hits (fun c => tdec d (m := m) c) _ ts (fun i => tr (hd i))) as hb.
      strip_truncations. destruct hb as [b pb]. apply tr.
      exists (S d), (S (nat_double (S (nat_double (pair_code a b))))). cbn [tdec].
      rewrite (snd (nat_split_double _)), (snd (nat_split_double _)).
      unfold pair_code. rewrite (diag_pair_surjective a b). cbn.
      rewrite pa. cbn. rewrite pb. reflexivity.
  Qed.

  Lemma tenum_hits {m : nat} (t : term Sg m) : Hits (tenum (m := m)) t.
  Proof.
    pose proof (tdec_hits t) as h. strip_truncations. destruct h as [d [c p]].
    apply tr. exists (pair_code d c). unfold tenum, pair_code.
    rewrite (diag_pair_surjective d c). exact p.
  Qed.

  (** * 3. Formulas *)

  (** An odd code at depth [S d] is a tag paired with the arguments:
      [0] for [⊥], [1] an atom, [2] to [4] the binary connectives, [5]
      and [6] the quantifiers. *)
  Definition fbin {m : nat} (op : form Sg m -> form Sg m -> form Sg m)
    (e : nat -> maybe (form Sg m)) (c : nat) : maybe (form Sg m)
    := flatmap (fun φ => flatmap (fun ψ => just (op φ ψ)) (e (snd (diag_pair c))))
               (e (fst (diag_pair c))).

  Fixpoint fdec (d : nat) : forall {m : nat}, nat -> maybe (form Sg m)
    := match d with
       | O => fun m c => nothing
       | S d => fun m c =>
           match nat_split c with
           | inl c => fdec d c
           | inr c =>
               match fst (diag_pair c) with
               | 0 => just fbot
               | 1 => flatmap (fun P => flatmap (fun ts => just (fatom P ts))
                                          (vec_dec (tenum (m := m)) (fol_pred_arity P)
                                             (snd (diag_pair (snd (diag_pair c))))))
                              (pe (fst (diag_pair (snd (diag_pair c)))))
               | 2 => fbin fimp (fun c => fdec d c) (snd (diag_pair c))
               | 3 => fbin fand (fun c => fdec d c) (snd (diag_pair c))
               | 4 => fbin forr (fun c => fdec d c) (snd (diag_pair c))
               | 5 => flatmap (fun φ => just (fall φ)) (fdec d (m := S m) (snd (diag_pair c)))
               | 6 => flatmap (fun φ => just (fex φ)) (fdec d (m := S m) (snd (diag_pair c)))
               | _ => nothing
               end
           end
       end.

  Definition fenum {m : nat} (c : nat) : maybe (form Sg m)
    := fdec (fst (diag_pair c)) (snd (diag_pair c)).

  Example fenum_zero {m : nat} : fenum (m := m) 0 = nothing := idpath.

  Lemma fdec_lift (e : nat) {d m : nat} {φ : form Sg m} (h : {c : nat & fdec d c = just φ})
    : {c : nat & fdec (e + d) c = just φ}.
  Proof.
    induction e as [|e IH].
    - exact h.
    - destruct IH as [c p]. exists (nat_double c).
      change (fdec (S (e + d)) (m := m) (nat_double c) = just φ). cbn [fdec].
      rewrite (fst (nat_split_double c)). exact p.
  Defined. (* data: the code is the result *)

  (** The code of a node with tag [a] and arguments [b], at depth [S d]. *)
  Definition node_code (a b : nat) : nat := S (nat_double (pair_code a b)).

  Lemma fdec_node (d : nat) {m : nat} (a b : nat)
    : fdec (S d) (m := m) (node_code a b)
      = match a with
        | 0 => just fbot
        | 1 => flatmap (fun P => flatmap (fun ts => just (fatom P ts))
                                   (vec_dec (tenum (m := m)) (fol_pred_arity P)
                                      (snd (diag_pair b))))
                       (pe (fst (diag_pair b)))
        | 2 => fbin fimp (fun c => fdec d c) b
        | 3 => fbin fand (fun c => fdec d c) b
        | 4 => fbin forr (fun c => fdec d c) b
        | 5 => flatmap (fun φ => just (fall φ)) (fdec d (m := S m) b)
        | 6 => flatmap (fun φ => just (fex φ)) (fdec d (m := S m) b)
        | _ => nothing
        end.
  Proof.
    unfold node_code. cbn [fdec]. rewrite (snd (nat_split_double _)).
    unfold pair_code. rewrite (diag_pair_surjective a b). reflexivity.
  Qed.

  (** Two formulas reached at some depths are reached at a common one. *)
  Lemma fdec_common {m : nat} {φ ψ : form Sg m}
    (h1 : merely {d : nat & {c : nat & fdec d c = just φ}})
    (h2 : merely {d : nat & {c : nat & fdec d c = just ψ}})
    : merely {d : nat & ({c : nat & fdec d c = just φ} * {c : nat & fdec d c = just ψ})%type}.
  Proof.
    strip_truncations. destruct h1 as [d1 p1], h2 as [d2 p2]. apply tr.
    exists (d2 + d1). split.
    - exact (fdec_lift d2 p1).
    - exact (transport (fun d => {c : nat & fdec d c = just ψ}) (nat_add_comm _ _)
               (fdec_lift d1 p2)).
  Qed.

  Lemma fdec_bin {m : nat} (op : form Sg m -> form Sg m -> form Sg m) (a : nat)
    (hop : forall d b, fdec (S d) (node_code a b) = fbin op (fun c => fdec d c) b)
    {φ ψ : form Sg m}
    (h1 : merely {d : nat & {c : nat & fdec d c = just φ}})
    (h2 : merely {d : nat & {c : nat & fdec d c = just ψ}})
    : merely {d : nat & {c : nat & fdec d c = just (op φ ψ)}}.
  Proof.
    pose proof (fdec_common h1 h2) as h. strip_truncations.
    destruct h as [d [[c1 p1] [c2 p2]]]. apply tr.
    exists (S d), (node_code a (pair_code c1 c2)). rewrite hop.
    unfold fbin, pair_code. rewrite (diag_pair_surjective c1 c2). cbn.
    rewrite p1. cbn. rewrite p2. reflexivity.
  Qed.

  Lemma fdec_hits {m : nat} (φ : form Sg m) : merely {d : nat & {c : nat & fdec d c = just φ}}.
  Proof.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH].
    - exact (tr (1; (node_code 0 0; fdec_node 0 0 0))).
    - pose proof (hpe P) as ha.
      pose proof (vec_dec_hits (tenum (m := m)) _ ts (fun i => tenum_hits (ts i))) as hb.
      strip_truncations. destruct ha as [a pa], hb as [b pb]. apply tr.
      exists 1, (node_code 1 (pair_code a b)). rewrite fdec_node.
      unfold pair_code. rewrite (diag_pair_surjective a b). cbn.
      rewrite pa. cbn. rewrite pb. reflexivity.
    - exact (fdec_bin fimp 2 (fun d b => fdec_node d 2 b) IHφ IHψ).
    - exact (fdec_bin fand 3 (fun d b => fdec_node d 3 b) IHφ IHψ).
    - exact (fdec_bin forr 4 (fun d b => fdec_node d 4 b) IHφ IHψ).
    - strip_truncations. destruct IH as [d [c p]]. apply tr.
      exists (S d), (node_code 5 c). rewrite fdec_node. cbn. rewrite p. reflexivity.
    - strip_truncations. destruct IH as [d [c p]]. apply tr.
      exists (S d), (node_code 6 c). rewrite fdec_node. cbn. rewrite p. reflexivity.
  Qed.

  Theorem fenum_hits {m : nat} (φ : form Sg m) : Hits (fenum (m := m)) φ.
  Proof.
    pose proof (fdec_hits φ) as h. strip_truncations. destruct h as [d [c p]].
    apply tr. exists (pair_code d c). unfold fenum, pair_code.
    rewrite (diag_pair_surjective d c). exact p.
  Qed.

End Enumerate.

(** * 4. Countable formulas *)

Theorem countable_form `{Funext} {Sg : FolSig} (cf : IsCountable (fol_func Sg))
  (cp : IsCountable (fol_pred Sg)) (m : nat) : IsCountable (form Sg m).
Proof.
  strip_truncations. destruct cf as [fe sf], cp as [pe sp].
  refine (@countable_maybe_surjection _ (fenum fe pe (m := m)) _).
  apply BuildIsSurjection. intros [φ | []].
  - exact (fenum_hits fe pe (fun f => center _) (fun P => center _) φ).
  - exact (tr (O; idpath)).
Qed.
