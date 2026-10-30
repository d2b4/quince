(** An enumeration of the formulas with one free variable over the
    signature with Henkin constants, in which the [n]-th formula has only
    constants below [n]. The constant [c n] is then fresh for the first
    [n + 1] formulas, as the Henkin step needs. [fcmax φ] is one above
    the largest constant of [φ]; [henum n] is the formula that the code
    [fst (diag_pair n)] gives when its constants lie below [n], and [⊥]
    otherwise, so a formula listed at [k] appears again at
    [pair_code k j] for every [j], and some [j] makes room for its
    constants. [cenum] enumerates the closed formulas, for the maximal
    step of [Logic/HenkinExtension].

    Original, following Forster, Kirst and Wehr, "Completeness theorems
    for first-order logic analysed in constructive type theory
    (extended version)", arXiv 2006.04399v2, the proof of Lemma 11 (p.
    8): "an enumeration [φₙ] of [F*] such that [x] is fresh for [φₙ] if
    [x ≥ n]". There the fresh objects are variables; here they are the
    constants of [Logic/HenkinSig].

    Contents:
    1. The largest constant
    2. Codes for the extended signature
    3. The enumeration with fresh constants

    Layer: Logic.
    Dependencies: Logic Syntax, HenkinSig, FormEnum; TypeTheory
    Binding; Combinatorics Maybe, NatDouble; Hierarchy FinSets,
    DiagonalSum; HoTT Basics, Types, Truncations.Core, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets DiagonalSum.
From Quince.Combinatorics Require Import Maybe NatDouble.
From Quince.TypeTheory Require Import Binding.
From Quince.Logic Require Import Syntax HenkinSig FormEnum.

Local Open Scope nat_scope.

(** * 1. The largest constant *)

Fixpoint fin_max (k : nat) : (Fin k -> nat) -> nat
  := match k with
     | O => fun _ => O
     | S k => fun g => nat_max (fin_max k (fun i => g (inl i))) (g (inr tt))
     end.

Example fin_max_example : fin_max 3 (fun i => match i with inl (inl _) => 4 | _ => 2 end) = 4
  := idpath.

Lemma fin_max_ge (k : nat) (g : Fin k -> nat) (i : Fin k) : g i <= fin_max k g.
Proof.
  induction k as [|k IH].
  - exact (Empty_rec i).
  - destruct i as [i | []]; cbn.
    + exact (leq_trans (IH _ i) (leq_nat_max_l _ _)).
    + exact (leq_nat_max_r _ _).
Defined. (* data: an inequality of naturals *)

Section Largest.

  Context {Sg : FolSig}.

  (** One above the largest constant, [0] when there is none. *)
  Fixpoint tcmax {m : nat} (t : term (hsig Sg) m) : nat
    := match t with
       | @tvar _ _ _ => O
       | @top _ _ c ts =>
           match c return (forall i : Fin (@fol_func_arity (hsig Sg) c), term (hsig Sg) _)
                          -> nat with
           | inl f => fun ts => fin_max _ (fun i => tcmax (ts i))
           | inr k => fun _ => S k
           end ts
       end.

  Fixpoint fcmax {m : nat} (φ : form (hsig Sg) m) : nat
    := match φ with
       | @fbot _ _ => O
       | @fatom _ _ P ts => fin_max _ (fun i => tcmax (ts i))
       | @fimp _ _ φ ψ => nat_max (fcmax φ) (fcmax ψ)
       | @fand _ _ φ ψ => nat_max (fcmax φ) (fcmax ψ)
       | @forr _ _ φ ψ => nat_max (fcmax φ) (fcmax ψ)
       | @fall _ _ φ => fcmax φ
       | @fex _ _ φ => fcmax φ
       end.

  Example fcmax_example : fcmax (m := 0) (fimp fbot (fall (Sg := hsig Sg) fbot)) = 0 := idpath.

  Lemma tbound_tcmax {N m : nat} (t : term (hsig Sg) m) (h : tcmax t <= N) : tbound N t.
  Proof.
    induction t as [m x | m [f | k] ts IH]; cbn in *.
    - exact tt.
    - intro i. exact (IH i (leq_trans (fin_max_ge _ _ i) h)).
    - exact h.
  Defined. (* data: the bound *)

  Lemma fbound_fcmax {N m : nat} (φ : form (hsig Sg) m) (h : fcmax φ <= N) : fbound N φ.
  Proof.
    induction φ as [m | m P ts | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ | m φ IHφ ψ IHψ
                   | m φ IH | m φ IH]; cbn in *.
    - exact tt.
    - intro i. exact (tbound_tcmax _ (leq_trans (fin_max_ge _ _ i) h)).
    - exact (IHφ (leq_trans (leq_nat_max_l _ _) h), IHψ (leq_trans (leq_nat_max_r _ _) h)).
    - exact (IHφ (leq_trans (leq_nat_max_l _ _) h), IHψ (leq_trans (leq_nat_max_r _ _) h)).
    - exact (IHφ (leq_trans (leq_nat_max_l _ _) h), IHψ (leq_trans (leq_nat_max_r _ _) h)).
    - exact (IH h).
    - exact (IH h).
  Defined. (* data: the bound *)

End Largest.

(** * 2. Codes for the extended signature *)

(** Even codes are the symbols of [Sg], odd ones the constants. *)
Definition hsig_fdec {Sg : FolSig} (fe : nat -> maybe (fol_func Sg)) (c : nat)
  : maybe (fol_func (hsig Sg))
  := match nat_split c with
     | inl a => flatmap (fun f => just (inl f)) (fe a)
     | inr k => just (inr k)
     end.

Example hsig_fdec_odd {Sg : FolSig} (fe : nat -> maybe (fol_func Sg))
  : hsig_fdec fe 5 = just (inr 2)
  := idpath.

Lemma hsig_fdec_hits {Sg : FolSig} (fe : nat -> maybe (fol_func Sg))
  (hfe : forall f, Hits fe f) (f : fol_func (hsig Sg)) : Hits (hsig_fdec fe) f.
Proof.
  destruct f as [f | k].
  - pose proof (hfe f) as h. strip_truncations. destruct h as [a p]. apply tr.
    exists (nat_double a). unfold hsig_fdec. rewrite (fst (nat_split_double a)), p.
    reflexivity.
  - apply tr. exists (S (nat_double k)). unfold hsig_fdec.
    rewrite (snd (nat_split_double k)). reflexivity.
Qed.

(** * 3. The enumeration with fresh constants *)

Lemma tri_ge (d : nat) : d <= tri d.
Proof.
  induction d as [|d IH].
  - exact (leq_refl 0).
  - exact (leq_add_r _ _).
Defined. (* data: an inequality of naturals *)

Section Fresh.

  Context {Sg : FolSig} (fe : nat -> maybe (fol_func Sg)) (pe : nat -> maybe (fol_pred Sg)).

  (** The [n]-th formula: the one coded by [fst (diag_pair n)] if its
      constants are below [n], else [⊥]. *)
  Definition henum (n : nat) : form (hsig Sg) 1
    := match fenum (hsig_fdec fe) pe (m := 1) (fst (diag_pair n)) with
       | inl φ => match decidable_leq (fcmax φ) n with inl _ => φ | inr _ => fbot end
       | inr _ => fbot
       end.

  Example henum_zero : henum 0 = fbot := idpath.

  Lemma henum_bound (n : nat) : fbound n (henum n).
  Proof.
    unfold henum. destruct (fenum (hsig_fdec fe) pe (fst (diag_pair n))) as [φ | []].
    - destruct (decidable_leq (fcmax φ) n) as [l | _].
      + exact (fbound_fcmax φ l).
      + exact tt.
    - exact tt.
  Defined. (* data: the bound *)

  (** The [k]-th closed formula of the extended signature. *)
  Definition cenum (k : nat) : form (hsig Sg) 0
    := match fenum (hsig_fdec fe) pe (m := 0) k with
       | inl φ => φ
       | inr _ => fbot
       end.

  Example cenum_zero : cenum 0 = fbot := idpath.

  Context `{Funext} (hfe : forall f, Hits fe f) (hpe : forall P, Hits pe P).

  (** Every formula with one free variable is some [henum n]. *)
  Theorem henum_hits (φ : form (hsig Sg) 1) : merely {n : nat & henum n = φ}.
  Proof.
    pose proof (fenum_hits (hsig_fdec fe) pe (hsig_fdec_hits fe hfe) hpe φ) as h.
    strip_truncations. destruct h as [k p]. apply tr.
    exists (pair_code k (fcmax φ)). unfold henum, pair_code.
    rewrite (diag_pair_surjective k (fcmax φ)). cbn [fst]. rewrite p. cbn [flatmap just].
    destruct (decidable_leq (fcmax φ) (k + tri (k + fcmax φ))) as [_ | nl].
    - reflexivity.
    - apply Empty_rec, nl.
      exact (leq_trans (leq_add_l _ k) (leq_trans (tri_ge _) (leq_add_l _ k))).
  Qed.

  Lemma cenum_hits (φ : form (hsig Sg) 0) : merely {k : nat & cenum k = φ}.
  Proof.
    pose proof (fenum_hits (hsig_fdec fe) pe (hsig_fdec_hits fe hfe) hpe φ) as h.
    strip_truncations. destruct h as [k p]. apply tr.
    exists k. unfold cenum. rewrite p. reflexivity.
  Qed.

End Fresh.
